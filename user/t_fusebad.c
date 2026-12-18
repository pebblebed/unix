/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of a FUSE daemon that is not to be trusted (PLAN.md,
 * u1e; files/fuse_reply.lean; doc/fuse-survey.md, section 2). This
 * program is both sides: for each case it mounts a fresh /dev/fuse
 * connection on /mnt/a, forks a daemon that serves a small tree (a
 * file "f", a directory "d", a link "l", names "n0".."n99") and
 * answers one opcode with one malformed reply, and prints what the
 * caller of that operation got. The caller gets an error (EIO for a
 * reply the kernel read and refused, ENOTCONN when the daemon left
 * without an answer the kernel could take), never a wrong answer;
 * the kernel does not panic (test/diff reads its log); and after
 * the unmounts the kernel's free frames are what they were.
 *
 * In test/diff's list: on the reference kernel it loads /lib/fuse.ko
 * first, and the lines that begin "t: " are the same on both
 * kernels. What differs by design is on lines that begin "d: ",
 * which test/diff does not compare: the directory stream's records
 * that the reference kernel passes over in silence and this one
 * refuses (a record cut short, bytes left over), a fatal signal's
 * reader (unkillable there once the daemon has read its request),
 * the FORGETs a full node table sends, and DESTROY (u1e2): this
 * kernel sends it at an unmount and the reference kernel, for a fuse
 * mount, does not, so what a daemon saw of it is a "d:" line, and
 * an unmounter killed while DESTROY waits has finished there before
 * the signal. What is compared of DESTROY is what follows it: the
 * unmount done, the daemon's exit, the mount point free, and (here)
 * the frames. */
#include <dirent.h>
#include <pthread.h>
#include <setjmp.h>
#include <sys/mman.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* Linux's include/uapi/linux/fuse.h, the part used. */
struct in_header { uint32_t len, opcode; uint64_t unique, nodeid; uint32_t uid, gid, pid, pad; };
struct out_header { uint32_t len; int32_t error; uint64_t unique; };
struct attr {
    uint64_t ino, size, blocks, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, nlink, uid, gid, rdev, blksize, flags;
};
struct entry_out { uint64_t nodeid, generation, entry_valid, attr_valid; uint32_t evn, avn; struct attr attr; };
struct attr_out { uint64_t attr_valid; uint32_t avn, dummy; struct attr attr; };
struct open_out { uint64_t fh; uint32_t open_flags, pad; };
struct read_in { uint64_t fh, offset; uint32_t size, read_flags; uint64_t lock_owner; uint32_t flags, pad; };
struct init_out {
    uint32_t major, minor, max_readahead, flags;
    uint16_t max_background, congestion_threshold;
    uint32_t max_write, time_gran;
    uint16_t max_pages, map_alignment;
    uint32_t flags2, unused[7];
};
struct forget_in { uint64_t nlookup; };
struct kstatfs { uint64_t blocks, bfree, bavail, files, ffree; uint32_t bsize, namelen, frsize, pad, spare[6]; };
enum { LOOKUP = 1, FORGET = 2, GETATTR = 3, READLINK = 5, OPEN = 14, READ = 15, WRITE = 16, STATFS = 17, RELEASE = 18,
       INIT = 26, OPENDIR = 27, READDIR = 28, RELEASEDIR = 29, DESTROY = 38 };

/* What a daemon does wrong. */
enum {
    GOOD,
    INIT_SHORT, INIT_MAJOR, INIT_MINOR, INIT_SILENT, INIT_ERROR,
    L_SHORT, L_LONG, L_ROOT, L_ZERO, L_TYPE, L_SIZE, L_SIGN, L_BIGERR, L_UNIQUE, L_ERRBODY, L_SILENT, L_EIO,
    G_SHORT, G_LONG, G_TYPE, G_SILENT,
    O_SHORT, O_LONG,
    R_MORE, R_SLEEP, R_PROTECT, R_UNMAP, R_REPLACE, R_OTHER, R_RIVAL, R_ABORT, R_STALE, R_RETRY, R_EXHAUST,
    D_NAMELEN, D_ZERO, D_SLASH, D_NUL, D_CUT, D_TAIL, D_HUGE, D_MORE, D_LONGNAME,
    K_EMPTY, K_NUL,
    S_SHORT, S_LONG, S_EMPTY, S_EIO, S_ENOSYS, S_SILENT, S_FRSIZE,
    X_LEAVE, X_NEVER, X_ERROR, X_BODY, X_LATE,
};

static int dev = -1;
static int bad;
static int arrived[2], resume[2];
static char in[16384];
static unsigned long given[128], taken[128];    /* lookups answered and forgotten, by node */
static int forget_wrong;
static int seen[2] = { -1, -1 };        /* the daemon's report of a DESTROY: one byte each */

/* One whole reply: the header says `len`, `n` bytes of body go. */
static long put(uint64_t unique, int error, const void *body, size_t n)
{
    static char out[8192];
    struct out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    memcpy(out, &h, sizeof h);
    if (n != 0)
        memcpy(out + sizeof h, body, n);
    return write(dev, out, sizeof h + n);
}

static void node_attr(uint64_t node, struct attr *a)
{
    memset(a, 0, sizeof *a);
    a->ino = node;
    a->nlink = 1;
    a->blksize = 4096;
    if (node == 1 || node == 3)
        a->mode = S_IFDIR | 0755;
    else if (node == 4)
        a->mode = S_IFLNK | 0777, a->size = 1;
    else
        a->mode = S_IFREG | 0644, a->size = 5;
}

/* The node a name of the root is, or 0. */
static uint64_t node_of(const char *name)
{
    if (!strcmp(name, "f")) return 2;
    if (!strcmp(name, "d")) return 3;
    if (!strcmp(name, "l")) return 4;
    if (name[0] == 'n' && name[1] >= '0' && name[1] <= '9') {
        int k = atoi(name + 1);
        if (k >= 0 && k < 100) return 10 + (uint64_t)k;
    }
    return 0;
}

static size_t dirent_put(char *p, uint64_t ino, uint64_t off, uint32_t namelen, uint32_t type, const char *name,
                         size_t copy)
{
    memcpy(p, &ino, 8);
    memcpy(p + 8, &off, 8);
    memcpy(p + 16, &namelen, 4);
    memcpy(p + 20, &type, 4);
    memset(p + 24, 0, (copy + 7) & ~(size_t)7);
    memcpy(p + 24, name, copy);
    return 24 + ((copy + 7) & ~(size_t)7);
}

static void leave(void)
{
    close(dev);
    _exit(0);
}

static void serve(void)
{
    uint64_t held = 0;
    for (;;) {
        long n = read(dev, in, sizeof in);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0)
            _exit(errno == ENODEV ? (forget_wrong ? 9 : 0) : 3);
        struct in_header *h = (struct in_header *)in;
        char *arg = in + sizeof *h;
        switch (h->opcode) {
        case INIT: {
            struct init_out o = { .major = 7, .minor = 31, .max_readahead = 4096, .max_write = 4096, .time_gran = 1 };
            if (bad == INIT_SILENT) leave();
            if (bad == INIT_ERROR) { put(h->unique, -EIO, 0, 0); break; }
            if (bad == INIT_MAJOR) o.major = 8;
            if (bad == INIT_MINOR) o.minor = 11;
            put(h->unique, 0, &o, bad == INIT_SHORT ? 24 : sizeof o);
            break;
        }
        case LOOKUP: {
            struct entry_out e;
            uint64_t node = h->nodeid == 1 ? node_of(arg) : 0;
            memset(&e, 0, sizeof e);
            if (node == 0) {
                put(h->unique, -ENOENT, 0, 0);
                break;
            }
            e.nodeid = node;
            node_attr(node, &e.attr);
            if (node != 2) {            /* only "f" is answered wrongly */
                given[node]++;
                put(h->unique, 0, &e, sizeof e);
                break;
            }
            switch (bad) {
            case L_SHORT: put(h->unique, 0, &e, sizeof e - 1); break;
            case L_LONG: { char big[sizeof e + 8] = { 0 }; memcpy(big, &e, sizeof e); put(h->unique, 0, big, sizeof big); break; }
            case L_ROOT: e.nodeid = 1; put(h->unique, 0, &e, sizeof e); break;
            case L_ZERO: e.nodeid = 0; put(h->unique, 0, &e, sizeof e); break;
            case L_TYPE: e.attr.mode = 0644; put(h->unique, 0, &e, sizeof e); break;
            case L_SIZE: e.attr.size = UINT64_MAX; put(h->unique, 0, &e, sizeof e); break;
            case L_SIGN: put(h->unique, EIO, 0, 0); leave(); break;
            case L_BIGERR: put(h->unique, -100000, 0, 0); leave(); break;
            case L_UNIQUE: put(h->unique + 2048, 0, &e, sizeof e); leave(); break;
            case L_ERRBODY: put(h->unique, -ENOENT, &e, sizeof e); break;
            case L_SILENT: leave(); break;
            case L_EIO: put(h->unique, -EIO, 0, 0); break;
            default: given[node]++; put(h->unique, 0, &e, sizeof e);
            }
            break;
        }
        case FORGET: {
            struct forget_in *f = (struct forget_in *)arg;
            if (h->nodeid < 128) {
                taken[h->nodeid] += f->nlookup;
                if (taken[h->nodeid] > given[h->nodeid])
                    forget_wrong = 1;
            }
            break;                      /* no reply */
        }
        case GETATTR: {
            struct attr_out a;
            memset(&a, 0, sizeof a);
            node_attr(h->nodeid, &a.attr);
            if (h->nodeid != 2) {
                put(h->unique, 0, &a, sizeof a);
                break;
            }
            switch (bad) {
            case G_SHORT: put(h->unique, 0, &a, sizeof a - 8); break;
            case G_LONG: { char big[sizeof a + 8] = { 0 }; memcpy(big, &a, sizeof a); put(h->unique, 0, big, sizeof big); break; }
            case G_TYPE: a.attr.mode = S_IFDIR | 0755; put(h->unique, 0, &a, sizeof a); break;
            case G_SILENT: leave(); break;
            default: put(h->unique, 0, &a, sizeof a);
            }
            break;
        }
        case READLINK:
            if (bad == K_EMPTY) put(h->unique, 0, "", 0);
            else if (bad == K_NUL) put(h->unique, 0, "\0f", 2);
            else put(h->unique, 0, "f", 1);
            break;
        case OPEN:
        case OPENDIR: {
            struct open_out o = { .fh = 7 };
            /* Copy retries need a daemon barrier on every attempt. */
            if (bad == R_RETRY || bad == R_EXHAUST) o.open_flags = 1;
            if (h->opcode == OPEN && bad == O_SHORT) put(h->unique, 0, &o, 8);
            else if (h->opcode == OPEN && bad == O_LONG) { char big[24] = { 0 }; put(h->unique, 0, big, sizeof big); }
            else put(h->unique, 0, &o, sizeof o);
            break;
        }
        case READ: {
            struct read_in *r = (struct read_in *)arg;
            static char more[8192];
            if (bad == R_STALE) {
                if (!held) {
                    held = h->unique;
                    write(arrived[1], "!", 1);
                } else {
                    put(h->unique, 0, "world", 5);
                }
                break;
            }
            if (bad == R_RETRY || bad == R_EXHAUST) {
                static unsigned count;
                if (count++ < (bad == R_RETRY ? 1u : 3u)) {
                    char go;
                    write(arrived[1], "!", 1);
                    read(resume[0], &go, 1);
                }
                put(h->unique, 0, "hello", 5);
                break;
            }
            if (bad >= R_PROTECT && bad <= R_ABORT) {
                if (r->fh != 7 || r->offset || r->size != 4096)
                    leave();
                if (!held) {
                    held = h->unique;
                    write(arrived[1], "!", 1);
                    if (bad == R_RIVAL)
                        break;  /* let a second fault win */
                    char go;
                    read(resume[0], &go, 1);
                    if (bad == R_ABORT)
                        leave();
                    if (bad == R_OTHER)
                        put(held, 0, "hello", 5);
                    else
                        put(held, -EIO, NULL, 0);
                } else if (bad == R_RIVAL) {
                    put(h->unique, 0, "world", 5);
                    put(held, -EIO, NULL, 0);
                } else {
                    put(h->unique, -EIO, NULL, 0); /* detect an extra fetch */
                }
                break;
            }
            if (bad == R_SLEEP)
                break;                  /* never answered */
            if (bad == R_MORE) {
                put(h->unique, 0, more, r->size + 1);
                break;
            }
            size_t off = r->offset < 5 ? r->offset : 5, len = 5 - off;
            put(h->unique, 0, &"hello"[off], len < r->size ? len : r->size);
            break;
        }
        case WRITE: {
            if (bad != R_STALE) {
                put(h->unique, -ENOSYS, 0, 0);
                break;
            }
            uint32_t out[2] = { 5, 0 };
            put(h->unique, 0, out, sizeof out);
            /* Return the old data only after pwrite has completed. */
            char go;
            read(resume[0], &go, 1);
            put(held, 0, "hello", 5);
            break;
        }
        case READDIR: {
            struct read_in *r = (struct read_in *)arg;
            static char buf[8192];
            size_t k = 0;
            if (r->offset != 0) {       /* everything came in the first reply */
                put(h->unique, 0, 0, 0);
                break;
            }
            k += dirent_put(buf + k, 1, 1, 1, DT_DIR, ".", 1);
            k += dirent_put(buf + k, 1, 2, 2, DT_DIR, "..", 2);
            switch (bad) {
            case D_NAMELEN: k += dirent_put(buf + k, 2, 3, 200, DT_REG, "f", 1); break;
            case D_ZERO: k += dirent_put(buf + k, 2, 3, 0, DT_REG, "", 0); break;
            case D_SLASH: k += dirent_put(buf + k, 2, 3, 3, DT_REG, "a/b", 3); break;
            case D_NUL: k += dirent_put(buf + k, 2, 3, 3, DT_REG, "a\0b", 3); break;
            case D_CUT: k += dirent_put(buf + k, 2, 3, 1, DT_REG, "f", 1) - 4; break;
            case D_TAIL: k += dirent_put(buf + k, 2, 3, 1, DT_REG, "f", 1) + 8; break;
            case D_HUGE: k += dirent_put(buf + k, 2, 3, 0x7fffffff, DT_REG, "f", 1); break;
            case D_LONGNAME: {
                static char nm[300];
                memset(nm, 'x', sizeof nm);
                k += dirent_put(buf + k, 2, 3, sizeof nm, DT_REG, nm, sizeof nm);
                break;
            }
            case D_MORE: k = r->size + 8; break;
            default:
                k += dirent_put(buf + k, 2, 3, 1, DT_REG, "f", 1);
                k += dirent_put(buf + k, 3, 4, 1, DT_DIR, "d", 1);
            }
            put(h->unique, 0, buf, k);
            break;
        }
        case RELEASE:
        case RELEASEDIR:
            put(h->unique, 0, 0, 0);
            break;
        case STATFS: {
            struct kstatfs k = { 100, 50, 40, 30, 20, 512, 1000, 0, 0x77, { 1, 2, 3, 4, 5, 6 } };
            char big[sizeof k + 8] = { 0 };
            switch (bad) {
            case S_SHORT: put(h->unique, 0, &k, sizeof k - 1); break;
            case S_LONG: memcpy(big, &k, sizeof k); put(h->unique, 0, big, sizeof big); break;
            case S_EMPTY: put(h->unique, 0, 0, 0); break;
            case S_EIO: put(h->unique, -EIO, 0, 0); break;
            case S_ENOSYS: put(h->unique, -ENOSYS, 0, 0); break;
            case S_SILENT: leave(); break;
            case S_FRSIZE: k.bsize = 0; k.frsize = 2048; put(h->unique, 0, &k, sizeof k); break;
            default: put(h->unique, 0, &k, sizeof k);
            }
            break;
        }
        case DESTROY: {
            struct timespec ts = { 0, 300000000L };
            char b[8] = { 0 };
            long w;
            (void)!write(seen[1], "D", 1);
            switch (bad) {
            case X_LEAVE: nanosleep(&ts, 0); leave(); break;
            case X_NEVER: break;        /* and read on */
            case X_ERROR: put(h->unique, -EIO, 0, 0); break;
            case X_BODY: put(h->unique, 0, b, sizeof b); break;
            case X_LATE:                /* after the unmounter is killed and the abort */
                ts.tv_nsec = 600000000L;
                nanosleep(&ts, 0);
                w = put(h->unique, 0, 0, 0);
                (void)!write(seen[1], w < 0 && errno == ENOENT ? "e" : w < 0 ? "x" : "w", 1);
                break;
            default: put(h->unique, -ENOSYS, 0, 0);
            }
            break;
        }
        default:
            put(h->unique, -ENOSYS, 0, 0);
        }
    }
}

static pid_t child;

/* A fresh connection mounted on /mnt/a with a daemon of kind `b`. */
static int start(int b)
{
    char opts[96];
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    if (dev < 0)
        return -1;
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    if (mount("bad", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV, opts) != 0) {
        close(dev);
        return -1;
    }
    bad = b;
    fflush(stdout);
    child = fork();
    if (child == 0) {
        serve();
        _exit(0);
    }
    close(dev);                         /* the daemon's is the last */
    return child < 0 ? -1 : 0;
}

static int stop(void)
{
    int status = 0;
    int r = umount2("/mnt/a", 0);
    if (r != 0)
        kill(child, SIGKILL);
    waitpid(child, &status, 0);
    return r != 0 ? -1 : WIFEXITED(status) ? WEXITSTATUS(status) : 100 + WTERMSIG(status);
}

static const char *res(long r)
{
    static char b[4][64];
    static int k;
    char *s = b[k++ & 3];
    /* An INIT the daemon read and never answered (INIT_SILENT): the
     * reference kernel's close of the daemon's device ends the INIT
     * it read, failed, before it marks the connection gone
     * (fuse_dev_release's end_requests, then fuse_abort_conn), and a
     * call woken between the two finds a connection up whose INIT
     * failed, ECONNREFUSED, where one after finds it gone, ENOTCONN.
     * Which of the two is a race of the reference kernel's CPUs, not
     * a fact of the call (PLAN.md, x-gate-chance-failures): both are
     * a daemon gone without an INIT, and so this line's "no daemon"
     * takes either. Every other line keeps ECONNREFUSED its own. */
    if (r < 0 && (errno == ENOTCONN || errno == ECONNABORTED ||
                  (bad == INIT_SILENT && errno == ECONNREFUSED)))
        snprintf(s, 64, "-1 no daemon");    /* ENOTCONN here; there ECONNABORTED for a request the
                                               daemon had read, ENOTCONN for one made after */
    else if (r < 0)
        snprintf(s, 64, "-1 %s", strerror(errno));
    else
        snprintf(s, 64, "%ld", r);
    return s;
}

static long do_stat(const char *p)
{
    struct stat st;
    return stat(p, &st);
}

static long do_read(const char *p)
{
    char b[512];
    int fd = open(p, O_RDONLY);
    if (fd < 0)
        return -1;
    long r = read(fd, b, sizeof b);
    int e = errno;
    close(fd);
    errno = e;
    return r;
}

/* The names a getdents64 of the root gives, counted; -1 and errno. */
static long do_ls(void)
{
    char b[1024];
    int fd = open("/mnt/a", O_RDONLY | O_DIRECTORY);
    if (fd < 0)
        return -1;
    long n = 0, r;
    while ((r = syscall(SYS_getdents64, fd, b, sizeof b)) > 0)
        for (long o = 0; o < r; o += *(unsigned short *)(b + o + 16))
            n++;
    int e = errno;
    close(fd);
    errno = e;
    return r < 0 ? -1 : n;
}

/* `next`: the line the next name's answer goes on ("d" where the
 * reference kernel marks the whole mount bad and this one does not). */
static void lookup_case2(const char *what, int b, const char *line, const char *next);

static void lookup_case(const char *what, int b, const char *line)
{
    lookup_case2(what, b, line, line);
}

static void lookup_case2(const char *what, int b, const char *line, const char *next)
{
    if (start(b) != 0) {
        printf("t: %s: no mount\n", what);
        return;
    }
    long r = do_stat("/mnt/a/f");
    int e = errno;
    long d = do_stat("/mnt/a/d");       /* the next name: served, or the daemon is gone */
    errno = e;
    printf("%s: %s: stat %s", line, what, res(r));
    printf(", daemon %d\n", stop());
    printf("%s: %s: then another name %s\n", next, what, d == 0 ? "0" : "-1");
}

static void op_case(const char *what, int b, long (*op)(const char *), const char *path, const char *line)
{
    if (start(b) != 0) {
        printf("t: %s: no mount\n", what);
        return;
    }
    long r = op(path);
    printf("%s: %s: %s", line, what, res(r));
    printf(", daemon %d\n", stop());
}

static void ls_case(const char *what, int b, const char *line)
{
    if (start(b) != 0) {
        printf("t: %s: no mount\n", what);
        return;
    }
    long r = do_ls();
    printf("%s: %s: %s", line, what, res(r));
    printf(", daemon %d\n", stop());
}

/* The DESTROYs the daemon reported since the last call, and the
 * late reply's fate ("e" ENOENT, "x" another error, "w" taken). */
static const char *seen_since(void)
{
    static char b[16];
    long n = read(seen[0], b, sizeof b - 1);
    b[n > 0 ? n : 0] = 0;
    return b[0] ? b : "none";
}

static void show_statfs(const char *line, const char *what, long r, const struct statfs *f)
{
    if (r < 0) {
        printf("%s: %s: %s\n", line, what, res(r));
        return;
    }
    printf("%s: %s: type %#lx bsize %ld blocks %lu bfree %lu bavail %lu files %lu ffree %lu fsid %d,%d "
           "namelen %ld frsize %ld flags %#lx\n", line, what, (long)f->f_type, (long)f->f_bsize,
           (unsigned long)f->f_blocks, (unsigned long)f->f_bfree, (unsigned long)f->f_bavail,
           (unsigned long)f->f_files, (unsigned long)f->f_ffree, f->f_fsid.__val[0], f->f_fsid.__val[1],
           (long)f->f_namelen, (long)f->f_frsize, (long)f->f_flags);
}

static void statfs_case(const char *what, int b)
{
    struct statfs f;
    if (start(b) != 0) {
        printf("t: %s: no mount\n", what);
        return;
    }
    long r = statfs("/mnt/a", &f);
    show_statfs("t", what, r, &f);
    printf("t: %s: daemon %d\n", what, stop());
    (void)seen_since();
}

/* An unmount whose DESTROY the daemon answers as `b` says: the
 * unmounter is a child, killed after `kill_ms` (0: never); then the
 * daemon's exit, the mount point and a mount there again, on "t:"
 * lines but where `all` is "d" (a round this kernel alone runs). */
static void destroy_case2(const char *what, int b, long kill_ms, const char *line, const char *all)
{
    if (start(b) != 0) {
        printf("t: %s: no mount\n", what);
        return;
    }
    long st = do_stat("/mnt/a/f");      /* INIT answered and a vnode made */
    fflush(stdout);
    pid_t u = fork();
    if (u == 0)
        _exit(umount2("/mnt/a", 0) == 0 ? 0 : 1);
    int status = 0;
    if (kill_ms != 0) {
        struct timespec ts = { 0, kill_ms * 1000000L };
        nanosleep(&ts, 0);
        kill(u, SIGKILL);
    }
    waitpid(u, &status, 0);
    char um[32];
    if (WIFEXITED(status))
        snprintf(um, sizeof um, "exit %d", WEXITSTATUS(status));
    else
        snprintf(um, sizeof um, "signal %d", WTERMSIG(status));
    int ds = 0;
    waitpid(child, &ds, 0);
    printf("%s: %s: unmounter %s\n", kill_ms ? "d" : all, what, um);
    printf("%s: %s: stat %s, daemon %d, then the mount point %s\n", all, what, res(st),
           WIFEXITED(ds) ? WEXITSTATUS(ds) : 100 + WTERMSIG(ds), res(do_stat("/mnt/a/f")));
    printf("%s: %s: the daemon saw DESTROY: %s\n", line, what, seen_since());
    if (start(GOOD) == 0) {
        printf("%s: %s: a mount again: stat %s, daemon %d\n", all, what, res(do_stat("/mnt/a/f")), stop());
        (void)seen_since();
    } else {
        printf("t: %s: a mount again: no mount\n", what);
    }
}

static void destroy_case(const char *what, int b, long kill_ms, const char *line)
{
    destroy_case2(what, b, kill_ms, line, "t");
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of free frames */
static int frames_fd = -1;

static long free_frames(void)
{
    unsigned long a[19], b[19];
    struct timespec ts = { 0, 20000000L };
    a[0] = 0;
    ioctl(frames_fd, MEM_GETFRAMES, a);
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, 0);
        b[0] = 0;
        ioctl(frames_fd, MEM_GETFRAMES, b);
        if (b[0] == a[0])
            break;
        a[0] = b[0];
    }
    return (long)b[0];
}

/* A hundred names looked up, twice each, in a table that holds
 * fewer: every stat answers, and what the daemon is told to forget
 * is never more than it gave. The daemon's own report is its exit
 * status. */
static int many_daemon;

static int many(void)
{
    char p[32];
    int okc = 0;
    if (start(GOOD) != 0)
        return -1;
    for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < 100; i++) {
            snprintf(p, sizeof p, "/mnt/a/n%d", i);
            okc += do_stat(p) == 0;
        }
    many_daemon = stop();
    return okc;
}

/* Barrier tests for this kernel's file fault protocol. Linux
 * may hold mmap_lock over a fetch or serialize faults in the page
 * cache, so these particular interleavings are kernel-specific. */
static sigjmp_buf escape;
static int outcome;

static void trapped(int sig)
{
    siglongjmp(escape, sig);
}

static void *touch(void *arg)
{
    int sig = sigsetjmp(escape, 1);
    outcome = sig ? -sig : *(volatile char *)arg;
    return NULL;
}

/* A FUSE read drops the position lock while waiting. Replace its
 * already prepared destination with a missing private file page
 * on each request. A failed copy must restore position before the
 * next request. Repeated replacement must hit the retry limit. */
static int source;

static void *transfer(void *arg)
{
    ssize_t n = read(source, arg, 5);
    outcome = n < 0 ? -errno : (int)n;
    return NULL;
}

static int retry_case(int op)
{
    if (pipe(arrived) || pipe(resume) || start(op))
        return 0;
    source = open("/mnt/a/f", O_RDONLY);
    int backing = open("/tmp/target", O_CREAT | O_RDWR, 0600);
    ftruncate(backing, 4096);
    char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE, backing, 0);
    pthread_t th;
    if (source < 0 || p == MAP_FAILED || pthread_create(&th, NULL, transfer, p))
        return 0;
    for (int i = 0; i < (op == R_RETRY ? 1 : 3); i++) {
        char c;
        read(arrived[0], &c, 1);
        mmap(p, 4096, PROT_READ | PROT_WRITE, MAP_FIXED | MAP_PRIVATE, backing, 0);
        write(resume[1], "!", 1);
    }
    pthread_join(th, NULL);
    long pos = lseek(source, 0, SEEK_CUR);
    int ok = op == R_RETRY ? outcome == 5 && pos == 5 && !memcmp(p, "hello", 5) :
                             outcome == -EFAULT && pos == 0;
    munmap(p, 4096);
    close(source);
    close(backing);
    unlink("/tmp/target");
    for (int i = 0; i < 2; i++) {
        close(arrived[i]);
        close(resume[i]);
    }
    printf("d: copy retry %d returned %d position %ld\n", op, outcome, pos);
    return !stop() && ok;
}

static int pager_case(int op)
{
    if (pipe(arrived) || pipe(resume) || start(op))
        return 0;
    int fd = open("/mnt/a/f", op == R_STALE ? O_RDWR : O_RDONLY);
    char *p = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, fd, 0);
    if (op != R_STALE) close(fd);
    char *other = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (p == MAP_FAILED || other == MAP_FAILED)
        return 0;
    *other = 1;
    pthread_t th;
    if (pthread_create(&th, NULL, touch, p))
        return 0;
    char c;
    read(arrived[0], &c, 1);
    int expect = -SIGSEGV;
    switch (op) {
    case R_PROTECT: mprotect(p, 4096, PROT_NONE); break;
    case R_UNMAP: munmap(p, 4096); break;
    case R_REPLACE:
        mmap(p, 4096, PROT_READ, MAP_FIXED | MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
        expect = 0;
        break;
    case R_OTHER: madvise(other, 4096, MADV_DONTNEED); expect = 'h'; break;
    case R_RIVAL: expect = *(volatile char *)p == 'w' ? 'w' : -1; break;
    case R_STALE: expect = pwrite(fd, "world", 5, 0) == 5 ? 'w' : -1; break;
    case R_ABORT: expect = -SIGBUS; break;
    }
    write(resume[1], "!", 1);
    pthread_join(th, NULL);
    if (op == R_STALE) {
        char b[5];
        if (pread(fd, b, sizeof b, 0) != 5 || memcmp(b, "world", 5))
            expect = -1;
        close(fd);
    }
    munmap(p, 4096);
    munmap(other, 4096);
    int daemon = stop();
    for (int i = 0; i < 2; i++) {
        close(arrived[i]);
        close(resume[i]);
    }
    printf("d: pager case %d got %d expected %d daemon %d\n", op, outcome, expect, daemon);
    return outcome == expect && !daemon;
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    long km = ko < 0 ? -1 : syscall(SYS_finit_module, ko, "", 0);
    int ours = km < 0 && errno == ENOSYS;
    if (ko >= 0)
        close(ko);
    setvbuf(stdout, NULL, _IOLBF, 0);
    frames_fd = open("/dev/null", O_RDWR);
    if (pipe2(seen, O_NONBLOCK | O_CLOEXEC) != 0)
        printf("t: no pipe\n");

    /* A daemon that answers well, first: the tree as the cases see it. */
    if (start(GOOD) != 0) {
        printf("t: no mount: %s\nt: done\n", strerror(errno));
        return 1;
    }
    printf("t: good: stat f %s, d %s, missing %s\n", res(do_stat("/mnt/a/f")), res(do_stat("/mnt/a/d")),
           res(do_stat("/mnt/a/none")));
    printf("t: good: read f %s, ls %s, read through the link %s\n", res(do_read("/mnt/a/f")), res(do_ls()),
           res(do_read("/mnt/a/l")));
    {
        struct statfs f;
        long r = statfs("/mnt/a", &f);
        show_statfs("t", "good: statfs", r, &f);
        int fd = open("/mnt/a/f", O_RDONLY);
        r = fstatfs(fd, &f);
        show_statfs("t", "good: fstatfs of f", r, &f);
        close(fd);
    }
    printf("t: good: daemon %d\n", stop());
    printf("d: good: the daemon saw DESTROY: %s\n", seen_since());
    int checks = 1;
    if (ours) {
        signal(SIGBUS, trapped);
        signal(SIGSEGV, trapped);
        for (int op = R_PROTECT; op <= R_STALE; op++)
            checks &= pager_case(op);
        signal(SIGBUS, SIG_DFL);
        signal(SIGSEGV, SIG_DFL);
        checks &= retry_case(R_RETRY);
        checks &= retry_case(R_EXHAUST);
        seen_since();
    }
    printf("t: private fetch barriers %d\n", checks);
    long f0 = ours ? free_frames() : 0;

    /* INIT. */
    op_case("INIT of 24 bytes", INIT_SHORT, do_stat, "/mnt/a", "d");
    op_case("INIT of major 8", INIT_MAJOR, do_stat, "/mnt/a", "t");
    op_case("INIT of minor 11", INIT_MINOR, do_stat, "/mnt/a", "d");
    op_case("INIT answered with an error", INIT_ERROR, do_stat, "/mnt/a", "t");
    op_case("INIT never answered", INIT_SILENT, do_stat, "/mnt/a", "t");

    /* LOOKUP. */
    lookup_case("an entry a byte short", L_SHORT, "t");
    lookup_case("an entry 8 bytes long", L_LONG, "t");
    lookup_case2("the root's node for a child", L_ROOT, "t", "d");
    lookup_case("node 0", L_ZERO, "t");
    lookup_case("a mode with no type", L_TYPE, "t");
    lookup_case("a size past INT64_MAX", L_SIZE, "t");
    lookup_case("an error of the wrong sign", L_SIGN, "t");
    lookup_case("an error of -100000", L_BIGERR, "t");
    lookup_case("another request's unique", L_UNIQUE, "t");
    lookup_case("an error with a body", L_ERRBODY, "t");
    lookup_case("no answer", L_SILENT, "t");
    lookup_case("the daemon's own EIO", L_EIO, "t");

    /* GETATTR. */
    op_case("attributes 8 bytes short", G_SHORT, do_stat, "/mnt/a/f", "t");
    op_case("attributes 8 bytes long", G_LONG, do_stat, "/mnt/a/f", "t");
    op_case("a file become a directory", G_TYPE, do_stat, "/mnt/a/f", "t");
    op_case("GETATTR never answered", G_SILENT, do_stat, "/mnt/a/f", "t");

    /* OPEN, READ. */
    op_case("an open reply of 8 bytes", O_SHORT, do_read, "/mnt/a/f", "t");
    op_case("an open reply of 24 bytes", O_LONG, do_read, "/mnt/a/f", "t");
    op_case("a read of more than asked", R_MORE, do_read, "/mnt/a/f", "t");

    /* READLINK. */
    op_case("an empty link", K_EMPTY, do_read, "/mnt/a/l", "d");
    op_case("a link that begins with a NUL", K_NUL, do_read, "/mnt/a/l", "d");

    /* READDIR. */
    ls_case("a name length of 0", D_ZERO, "t");
    ls_case("a name with a slash", D_SLASH, "t");
    ls_case("a reply longer than asked", D_MORE, "t");
    ls_case("a name with a NUL", D_NUL, "d");
    ls_case("a name length past the reply", D_NAMELEN, "d");
    ls_case("a name length of 2^31", D_HUGE, "d");
    ls_case("a record cut short", D_CUT, "d");
    ls_case("bytes after the last record", D_TAIL, "d");
    ls_case("a name of 300 bytes", D_LONGNAME, "d");

    /* STATFS (u1e2). */
    statfs_case("a statfs reply a byte short", S_SHORT);
    statfs_case("a statfs reply 8 bytes long", S_LONG);
    statfs_case("an empty statfs reply", S_EMPTY);
    statfs_case("statfs answered EIO", S_EIO);
    statfs_case("statfs answered ENOSYS", S_ENOSYS);
    statfs_case("statfs never answered", S_SILENT);
    statfs_case("a statfs reply with frsize and no bsize", S_FRSIZE);

    /* DESTROY (u1e2): the unmount waits for it until the daemon
     * answers, leaves, or the unmounter is killed. */
    destroy_case("DESTROY answered ENOSYS", GOOD, 0, "d");
    destroy_case("DESTROY answered EIO", X_ERROR, 0, "d");
    destroy_case("DESTROY answered with a body", X_BODY, 0, "d");
    destroy_case("DESTROY never answered, the daemon leaving", X_LEAVE, 0, "d");
    destroy_case("DESTROY never answered, the unmounter killed", X_NEVER, 300, "d");
    destroy_case("DESTROY answered after the abort", X_LATE, 300, "d");

    /* A reader killed while the daemon sleeps on its READ. */
    if (start(R_SLEEP) == 0) {
        fflush(stdout);
        pid_t reader = fork();
        if (reader == 0) {
            (void)do_read("/mnt/a/f");
            _exit(0);
        }
        struct timespec ts = { 0, 100000000L };
        nanosleep(&ts, 0);              /* the reader is in its read */
        kill(reader, SIGKILL);
        int status = 0, early = 0;
        ts.tv_nsec = 50000000L;
        for (int i = 0; i < 6 && !early; i++) {
            early = waitpid(reader, &status, WNOHANG) == reader;
            if (!early)
                nanosleep(&ts, 0);
        }
        printf("d: a reader killed in its read: reaped before the daemon left: %s\n", early ? "yes" : "no");
        kill(child, SIGKILL);           /* the daemon's end ends the connection */
        if (!early)
            waitpid(reader, &status, 0);
        printf("t: a reader killed in its read: signal %d\n", WIFSIGNALED(status) ? WTERMSIG(status) : 0);
        printf("t: a reader killed in its read: stat after %s, umount2 %s\n", res(do_stat("/mnt/a/f")),
               res(umount2("/mnt/a", 0)));
        waitpid(child, &status, 0);
    }

    /* More names than the node table holds. */
    printf("t: two hundred lookups of a hundred names: %d answered", many());
    printf(", daemon %d\n", many_daemon);

    /* And nothing kept: the rounds again, and the frames as before. */
    if (ours) {
        for (int i = 0; i < 10; i++)
            (void)many();
        lookup_case("an entry a byte short, again", L_SHORT, "d");
        ls_case("a name with a slash, again", D_SLASH, "d");
        destroy_case2("DESTROY never answered, again", X_NEVER, 300, "d", "d");
        long f1 = free_frames();
        for (int i = 0; i < 10; i++)
            (void)many();
        lookup_case("an entry a byte short, again", L_SHORT, "d");
        ls_case("a name with a slash, again", D_SLASH, "d");
        destroy_case2("DESTROY never answered, again", X_NEVER, 300, "d", "d");
        long f2 = free_frames();
        printf("d: free frames: %ld at the start, %ld after ten rounds, %ld after twenty\n", f0, f1, f2);
        /* A cache's frame or two may come or go (a slab's, a stack's);
         * one vnode kept for each lookup would be a hundred frames. */
        printf("t: frames after the rounds: %s\n", f2 + 4 >= f1 ? "as before" : "fewer");
    } else {
        printf("t: frames after the rounds: as before\n");
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
