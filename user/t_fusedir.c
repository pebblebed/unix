/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Directory changes over FUSE. The child is the daemon. It refuses
 * CREATE so Linux too uses MKNOD followed by OPEN. Nodes outlive
 * their names, so an open file can be read after its last unlink. */
#include <dirent.h>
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
enum { LOOKUP = 1, FORGET, GETATTR, READLINK = 5, SYMLINK, MKNOD = 8, MKDIR, UNLINK, RMDIR,
       RENAME, LINK, OPEN, READ, RELEASE = 18, INIT = 26, OPENDIR, READDIR, RELEASEDIR, CREATE = 35,
       DESTROY = 38, RENAME2 = 45 };
struct rename_in { uint64_t newdir; uint32_t flags, padding; };

#define M "/mnt/a"
#define MAX 64
static struct node {
    struct attr attr;
    char target[256];
    uint64_t owed, rejected;
} nodes[MAX];
static struct name {
    uint64_t parent, id;
    char text[256];
} names[MAX];
static unsigned last = 1, used;
static int dev, ours, wrong;
static pid_t child;
static const char data[] = "hello";

static struct name *find(uint64_t parent, const char *name)
{
    for (unsigned i = 0; i < used; i++)
        if (names[i].parent == parent && !strcmp(names[i].text, name))
            return &names[i];
    return NULL;
}

static uint64_t add(uint64_t parent, const char *name, uint32_t mode, uint64_t id)
{
    if (used == MAX || last + 1 == MAX || id > last)
        _exit(4);
    if (!id) {
        id = ++last;
        nodes[id].attr = (struct attr){ .ino = id, .mode = mode, .size = S_ISREG(mode) ? sizeof data - 1 : 0 };
    }
    nodes[id].attr.nlink++;
    names[used] = (struct name){ .parent = parent, .id = id };
    strcpy(names[used++].text, name);
    return id;
}

static void answer(struct in_header *h, int error, const void *body, size_t n)
{
    char out[8192];
    struct out_header o = { .len = sizeof o + n, .error = -error, .unique = h->unique };
    memcpy(out, &o, sizeof o);
    if (n)
        memcpy(out + sizeof o, body, n);
    /* A malformed length can give EINVAL here and EIO to the client. */
    if (write(dev, out, o.len) < 0 && errno != EINVAL && errno != ENOENT)
        _exit(5);
}

static void entry(struct in_header *h, uint64_t id, const char *fault)
{
    struct entry_out e = { .nodeid = id, .attr = nodes[id].attr };
    size_t n = sizeof e;
    if (!strcmp(fault, "short"))
        n--;
    if (!strcmp(fault, "zero"))
        e.nodeid = 0;
    if (!strcmp(fault, "wrong"))
        e.attr.mode = S_IFIFO | 0600;
    if (!strcmp(fault, "size"))
        e.attr.size = UINT64_MAX;
    if (n == sizeof e && e.nodeid)
        nodes[id].owed++;
    if (ours && n == sizeof e && e.nodeid && *fault)
        nodes[id].rejected++;
    answer(h, 0, &e, n);
}

static void make_name(struct in_header *h, char *arg)
{
    uint32_t mode = 0;
    uint64_t old = 0;
    if (h->opcode == LINK) {
        memcpy(&old, arg, sizeof old);
        arg += 8;
    } else if (h->opcode == SYMLINK) {
        mode = S_IFLNK | 0777;
    } else {
        memcpy(&mode, arg, sizeof mode);
        if (h->opcode == MKDIR)
            mode |= S_IFDIR;
        arg += h->opcode == MKDIR ? 8 : 16;
    }
    if (find(h->nodeid, arg))
        return answer(h, EEXIST, NULL, 0);
    /* Simulate a competing creator between LOOKUP and MKNOD. */
    if (!strcmp(arg, "race") || !strcmp(arg, "retry")) {
        add(h->nodeid, arg, mode, 0);
        return answer(h, EEXIST, NULL, 0);
    }
    /* A valid directory reply using the id of a known regular
     * file. It passes the wire checks and fails at node_for. */
    if (!strcmp(arg, "bad-reuse")) {
        uint64_t id = find(1, "seed")->id;
        uint32_t saved = nodes[id].attr.mode;
        nodes[id].attr.mode = mode;
        entry(h, id, "reuse");
        nodes[id].attr.mode = saved;
        return;
    }
    /* Faults have no side effects on the namespace. */
    if (!strncmp(arg, "bad-", 4)) {
        /* Reuse one id per operation. No rejected reply installs
         * a vnode, and the daemon never publishes these names. */
        static uint64_t bad[LINK + 1];
        if (!old && !bad[h->opcode])
            bad[h->opcode] = ++last;
        uint64_t id = old ? old : bad[h->opcode];
        if (!old)
            nodes[id].attr = (struct attr){ .ino = id, .mode = mode, .nlink = 1 };
        return entry(h, id, arg + 4);
    }
    uint64_t id = add(h->nodeid, arg, mode, old);
    if (h->opcode == SYMLINK) {
        strcpy(nodes[id].target, arg + strlen(arg) + 1);
        nodes[id].attr.size = strlen(nodes[id].target);
    }
    entry(h, id, "");
}

static void remove_name(struct in_header *h, char *arg)
{
    struct name *p = find(h->nodeid, arg);
    if (!p)
        return answer(h, ENOENT, NULL, 0);
    if (!strncmp(arg, "body", 4))
        return answer(h, 0, "!", 1);
    for (unsigned i = 0; i < used; i++)
        if (names[i].parent == p->id)
            return answer(h, ENOTEMPTY, NULL, 0);
    nodes[p->id].attr.nlink--;
    p->parent = 0;
    answer(h, 0, NULL, 0);
}

static void rename_name(struct in_header *h, char *arg)
{
    struct rename_in in = { 0 };
    size_t len = h->opcode == RENAME ? sizeof in.newdir : sizeof in;
    if (h->len < sizeof *h + len + 4)
        _exit(10);
    memcpy(&in, arg, len);
    char *old = arg + len, *end = (char *)h + h->len;
    char *sep = memchr(old, 0, end - old);
    if (!sep || sep == old || sep + 1 >= end - 1 || memchr(sep + 1, 0, end - sep - 1) != end - 1 ||
        end - sep - 1 > 256 || in.newdir > last || !S_ISDIR(nodes[in.newdir].attr.mode) ||
        in.padding || in.flags > 1 || (ours && (h->opcode == RENAME2) != (in.flags != 0)))
        _exit(11);
    char *dest = sep + 1;
    /* Let another creator win after the destination LOOKUP. */
    if (!strcmp(dest, "raced") && !find(in.newdir, dest))
        add(in.newdir, dest, S_IFREG | 0600, 0);
    if (h->opcode == RENAME2 && !strcmp(dest, "legacy"))
        return answer(h, ENOSYS, NULL, 0);
    struct name *src = find(h->nodeid, old), *dst = find(in.newdir, dest);
    if (!src)
        return answer(h, ENOENT, NULL, 0);
    if (!strcmp(dest, "bad-body"))
        return answer(h, 0, "!", 1);
    if (dst) {
        if (in.flags)
            return answer(h, EEXIST, NULL, 0);
        if (src->id == dst->id)
            return answer(h, 0, NULL, 0);
        int dir = S_ISDIR(nodes[src->id].attr.mode);
        if (dir != S_ISDIR(nodes[dst->id].attr.mode))
            return answer(h, dir ? ENOTDIR : EISDIR, NULL, 0);
        for (unsigned i = 0; i < used; i++)
            if (names[i].parent == dst->id)
                return answer(h, ENOTEMPTY, NULL, 0);
        nodes[dst->id].attr.nlink--;
        dst->parent = 0;
    }
    src->parent = in.newdir;
    strcpy(src->text, dest);
    answer(h, 0, NULL, 0);
}

static void listing(struct in_header *h, struct read_in *r)
{
    char buf[4096] = { 0 };
    size_t n = 0;
    for (uint64_t i = r->offset; i < used; i++) {
        struct name *p = &names[i];
        if (p->parent != h->nodeid)
            continue;
        struct { uint64_t ino, off; uint32_t len, type; } d =
            { p->id, i + 1, strlen(p->text), (nodes[p->id].attr.mode & S_IFMT) >> 12 };
        size_t size = sizeof d + ((d.len + 7) & ~7u);
        if (n + size > sizeof buf || n + size > r->size)
            break;
        memcpy(buf + n, &d, sizeof d);
        memcpy(buf + n + sizeof d, p->text, d.len);
        n += size;
    }
    answer(h, 0, buf, n);
}

static void serve(void)
{
    nodes[1].attr = (struct attr){ .ino = 1, .mode = S_IFDIR | 0755, .nlink = 2 };
    add(1, "seed", S_IFREG | 0644, 0);
    add(1, "empty", S_IFDIR | 0755, 0);
    add(1, "bodyfile", S_IFREG | 0644, 0);
    add(1, "bodydir", S_IFDIR | 0755, 0);
    for (;;) {
        static _Alignas(8) char buf[16384];
        long n = read(dev, buf, sizeof buf);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0)
            _exit(errno == ENODEV ? wrong : 3);
        struct in_header *h = (void *)buf;
        char *arg = buf + sizeof *h;
        if (h->nodeid > last)
            _exit(6);
        struct node *v = &nodes[h->nodeid];
        switch (h->opcode) {
        case INIT: {
            struct init_out o = { .major = 7, .minor = 31, .max_write = 4096, .time_gran = 1 };
            answer(h, 0, &o, sizeof o);
            break;
        }
        case LOOKUP: {
            struct name *p = find(h->nodeid, arg);
            if (p)
                entry(h, p->id, "");
            else
                answer(h, ENOENT, NULL, 0);
            break;
        }
        case GETATTR: {
            struct attr_out a = { .attr = v->attr };
            answer(h, 0, &a, sizeof a);
            break;
        }
        case MKNOD: case MKDIR: case SYMLINK: case LINK:
            make_name(h, arg);
            break;
        case UNLINK: case RMDIR:
            remove_name(h, arg);
            break;
        case RENAME: case RENAME2:
            rename_name(h, arg);
            break;
        case READLINK:
            answer(h, 0, v->target, strlen(v->target));
            break;
        case OPEN: case OPENDIR: {
            struct open_out o = { .fh = h->nodeid };
            answer(h, 0, &o, sizeof o);
            break;
        }
        case READ: {
            struct read_in *r = (void *)arg;
            size_t off = r->offset < sizeof data - 1 ? r->offset : sizeof data - 1;
            size_t len = sizeof data - 1 - off;
            answer(h, 0, data + off, len < r->size ? len : r->size);
            break;
        }
        case READDIR:
            listing(h, (void *)arg);
            break;
        case FORGET: {
            uint64_t count = ((struct forget_in *)arg)->nlookup;
            if (count > v->owed)
                wrong = 7;
            v->owed -= count;
            if (ours) {
                /* This tree fits in the node table. Only a refused
                 * entry should be forgotten before unmount. */
                if (count != 1 || !v->rejected)
                    wrong = 8;
                else
                    v->rejected--;
            }
            break;
        }
        case DESTROY:
            for (unsigned i = 1; i <= last; i++)
                if (nodes[i].rejected)
                    wrong = 9;
            answer(h, 0, NULL, 0);
            break;
        case RELEASE: case RELEASEDIR:
            answer(h, 0, NULL, 0);
            break;
        case CREATE: default:
            answer(h, ENOSYS, NULL, 0);
        }
    }
}

static void start(unsigned long flags)
{
    char opts[96];
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40755,user_id=0,group_id=0", dev);
    if (dev < 0 || mount("dir", M, "fuse", MS_NOSUID | MS_NODEV | flags, opts) || (child = fork()) < 0) {
        printf("t: setup failed %d\nt: done\n", errno);
        exit(1);
    }
    if (!child)
        serve();
    close(dev);
}

static void stop(void)
{
    int status = 0;
    if (umount2(M, 0)) {
        printf("t: unmount failed %d\n", errno);
        kill(child, SIGKILL);
    }
    if (waitpid(child, &status, 0) != child || status)
        printf("t: daemon failed %d\n", status);
}

#define RESULT(label, expr) do { int rc = (expr); printf("t: %s %d\n", label, rc < 0 ? -errno : 0); } while (0)

static void contents(const char *what, int fd)
{
    char buf[16] = { 0 };
    long n = read(fd, buf, sizeof buf - 1);
    printf("t: %s %ld %s\n", what, n, buf);
    close(fd);
}

#define RENAME_AT(a, b, flags) syscall(SYS_renameat2, (long)AT_FDCWD, a, (long)AT_FDCWD, b, (long)(flags))

static void renames(void)
{
    struct stat st = { 0 }, other = { 0 };
    int f = open(M "/seed", O_RDONLY);
    int victim = open(M "/bodyfile", O_RDONLY);
    int d = open(M "/empty", O_DIRECTORY | O_RDONLY);
    RESULT("rename missing", rename(M "/missing", M "/new"));
    RESULT("rename self", rename(M "/seed", M "/seed"));
    RESULT("rename alias link", link(M "/seed", M "/alias"));
    RESULT("rename alias", rename(M "/seed", M "/alias"));
    RESULT("alias still there", unlink(M "/alias"));
    RESULT("rename cross mount", rename(M "/seed", "/tmp/new"));
    RESULT("rename invalid flags", RENAME_AT(M "/seed", M "/new", 8));
    RESULT("rename file slash", rename(M "/seed", M "/new/"));
    RESULT("rename file over dir", rename(M "/seed", M "/empty"));
    RESULT("rename dir over file", rename(M "/empty", M "/seed"));
    RESULT("rename file", rename(M "/seed", M "/first"));
    RESULT("rename old gone", stat(M "/seed", &st));
    RESULT("renameat across", renameat(AT_FDCWD, M "/first", d, "second"));
    RESULT("noreplace exists", RENAME_AT(M "/empty/second", M "/bodyfile", 1));
    RESULT("noreplace raced", RENAME_AT(M "/empty/second", M "/raced", 1));
    RESULT("noreplace new", RENAME_AT(M "/empty/second", M "/third", 1));
    RESULT("rename overwrite", rename(M "/third", M "/bodyfile"));
    printf("t: replacement identity %d\n", !stat(M "/bodyfile", &st) && !fstat(f, &other) &&
           st.st_ino == other.st_ino && !fstat(victim, &other) && st.st_ino != other.st_ino);
    contents("open moved", f);
    contents("open replaced", victim);

    char a[256], b[256];
    memset(a, 'a', 255);
    memset(b, 'b', 255);
    a[255] = b[255] = 0;
    RESULT("long destination", renameat(AT_FDCWD, M "/bodyfile", d, a));
    RESULT("long names", syscall(SYS_renameat2, (long)d, a, (long)d, b, 1L));
    RESULT("long source", renameat(d, b, AT_FDCWD, M "/bodyfile"));
    RESULT("noreplace unsupported", RENAME_AT(M "/bodyfile", M "/legacy", 1));
    RESULT("legacy rename", rename(M "/bodyfile", M "/legacy"));

    RESULT("cwd enter", chdir(M "/empty"));
    RESULT("rename dir", rename(M "/empty", M "/same"));
    RESULT("rename dir across", rename(M "/same", M "/bodydir/moved"));
    char buf[256];
    printf("t: moved cwd %s\n", getcwd(buf, sizeof buf) ? buf : "failed");
    printf("t: moved fd parent %d\n", !fstatat(d, "..", &st, 0) && !stat(M "/bodydir", &other) &&
           st.st_ino == other.st_ino);
    RESULT("cwd up", chdir(".."));
    printf("t: parent cwd %s\n", getcwd(buf, sizeof buf) ? buf : "failed");
    RESULT("cwd leave", chdir("/"));
    RESULT("rename ancestor", rename(M "/bodydir", M "/bodydir/moved/loop"));
    RESULT("target mkdir", mkdir(M "/target", 0755));
    RESULT("rename nonempty", rename(M "/target", M "/bodydir"));
    RESULT("rename empty", rename(M "/bodydir/moved", M "/target"));
    printf("t: replaced dir identity %d\n", !stat(M "/target", &st) && !fstat(d, &other) &&
           st.st_ino == other.st_ino);
    close(d);
}

static void changes(void)
{
    start(0);
    umask(027);
    int f = open(M "/f", O_CREAT | O_RDONLY, 0666);
    printf("t: create %d\n", f < 0 ? -errno : 0);
    /* Check Punix's one retry for a losing nonexclusive MKNOD. */
    if (ours) {
        int retry = open(M "/retry", O_CREAT | O_RDONLY, 0600);
        if (retry < 0)
            printf("t: retry failed %d\n", errno);
        else
            close(retry);
    }
    RESULT("exclusive race", open(M "/race", O_CREAT | O_EXCL | O_RDONLY, 0600));
    RESULT("exclusive", open(M "/f", O_CREAT | O_EXCL | O_RDONLY, 0600));
    struct stat st = { 0 };
    RESULT("stat", stat(M "/f", &st));
    printf("t: file %o %lu %ld\n", st.st_mode, st.st_nlink, st.st_size);
    RESULT("mkdir", mkdir(M "/d", 0777));
    RESULT("exists", mkdir(M "/d", 0777));
    RESULT("missing parent", mkdir(M "/missing/d", 0777));
    RESULT("file parent", mkdir(M "/f/d", 0777));
    DIR *dir = opendir(M "/d");
    int d = dir ? dirfd(dir) : -1;
    RESULT("fstat", fstat(d, &st));
    printf("t: dir %o\n", st.st_mode);
    RESULT("nested", mkdirat(d, "sub", 0700));
    struct dirent *de = dir ? readdir(dir) : NULL;
    printf("t: readdir %s\n", de ? de->d_name : "missing");
    RESULT("unlink dir", unlink(M "/d"));
    RESULT("nonempty", rmdir(M "/d"));
    RESULT("not dir", rmdir(M "/f"));
    RESULT("absent", rmdir(M "/missing"));
    RESULT("remove nested", unlinkat(d, "sub", AT_REMOVEDIR));
    RESULT("link", link(M "/f", M "/g"));
    RESULT("link exists", link(M "/f", M "/g"));
    RESULT("link dir", link(M "/d", M "/other"));
    RESULT("cross mount", link(M "/f", "/tmp/other"));
    RESULT("linkat", linkat(AT_FDCWD, M "/f", d, "h", 0));
    RESULT("linked stat", stat(M "/g", &st));
    printf("t: links %lu\n", st.st_nlink);
    contents("hard link", open(M "/d/h", O_RDONLY));
    RESULT("symlink", symlink("f", M "/s"));
    RESULT("symlink exists", symlink("g", M "/s"));
    RESULT("symlinkat", symlinkat("../f", d, "s"));
    char text[32] = { 0 };
    long len = readlink(M "/d/s", text, sizeof text - 1);
    printf("t: target %ld %s\n", len, text);
    contents("follow", open(M "/s", O_RDONLY));
    RESULT("unlink symlink", unlink(M "/s"));
    RESULT("unlinkat", unlinkat(d, "s", 0));
    RESULT("drop link", unlinkat(d, "h", 0));
    RESULT("unlink", unlink(M "/g"));
    RESULT("repeat", unlink(M "/g"));
    RESULT("last name", unlink(M "/f"));
    RESULT("gone", stat(M "/f", &st));
    contents("open unlinked", f);
    if (dir)
        closedir(dir);
    RESULT("rmdir", rmdir(M "/d"));
    renames();
    stop();

    start(MS_RDONLY);
    RESULT("ro rename", rename(M "/seed", M "/new"));
    RESULT("ro create", open(M "/new", O_RDONLY | O_CREAT, 0644));
    RESULT("ro mkdir", mkdir(M "/new", 0755));
    RESULT("ro unlink", unlink(M "/seed"));
    RESULT("ro rmdir", rmdir(M "/empty"));
    RESULT("ro link", link(M "/seed", M "/new"));
    RESULT("ro symlink", symlink("seed", M "/new"));
    stop();
}

/* Compare one round against Linux. In the repeated frame checks,
 * report only deviations from the expected EIO. */
static int repeat;

static void refused(const char *op, int r)
{
    int result = r < 0 ? -errno : 0;
    if (!repeat || result != -EIO)
        printf("t: %s %d\n", op, result);
}

static void malformed(void)
{
    const char *faults[] = { "short", "zero", "wrong", "size" };
    for (unsigned i = 0; i < sizeof faults / sizeof faults[0]; i++) {
        char path[64];
        snprintf(path, sizeof path, M "/bad-%s", faults[i]);
        if (!repeat)
            printf("t: malformed %s\n", faults[i]);
        refused("mknod", open(path, O_CREAT | O_RDONLY, 0644));
        refused("mkdir", mkdir(path, 0755));
        refused("link", link(M "/seed", path));
        refused("symlink", symlink("seed", path));
    }
    /* The failed LINKs above have looked up seed in this mount.
     * Punix keeps its type until the table evicts it. */
    if (ours && (mkdir(M "/bad-reuse", 0755) != -1 || errno != EIO))
        printf("t: reused id accepted\n");
    refused("rename body", rename(M "/seed", M "/bad-body"));
    if (rename(M "/empty", M "/bodydir/moved") || RENAME_AT(M "/bodydir/moved", M "/empty", 1))
        printf("t: directory round trip failed %d\n", errno);
    refused("unlink body", unlink(M "/bodyfile"));
    refused("rmdir body", rmdir(M "/bodydir"));
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of free frames */
static int frames_fd = -1;

/* Like t_frames, count the boot exercise's transient test frames
 * as free. Wait for two successive measurements to agree. */
static long free_frames(void)
{
    long prev = -1;
    for (int i = 0; i < 100; i++) {
        unsigned long counts[19];
        if (ioctl(frames_fd, MEM_GETFRAMES, counts) < 0) {
            printf("t: frame count unavailable\n");
            return -1;
        }
        long now = (long)(counts[0] + counts[3]);
        if (prev == now)
            return now;
        prev = now;
        nanosleep(&(struct timespec){ 0, 20000000L }, NULL);
    }
    return prev;
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    ours = syscall(SYS_finit_module, ko, "", 0) < 0 && errno == ENOSYS;
    close(ko);
    frames_fd = open("/dev/null", O_RDWR);
    changes();
    start(0);
    malformed();
    /* Keep the same daemon for both batches. Forking a new one
     * per round can grow the kernel thread and stack caches. */
    long before = 0, after = 0;
    if (ours) {
        /* Let the boot exercise run a full batch with this
         * daemon live before measuring. Its 300 ms cycle can
         * grow the thread and stack caches (see t_storm). */
        nanosleep(&(struct timespec){ 0, 700000000L }, NULL);
        repeat = 1;
        for (int i = 0; i < 10; i++)
            malformed();
        before = free_frames();
        for (int i = 0; i < 10; i++)
            malformed();
        after = free_frames();
        printf("d: free frames after ten rounds %ld, after twenty %ld\n", before, after);
    }
    stop();
    /* Allow the same four cache frames as t_fusebad. */
    printf("t: frames %s\n", after + 4 >= before ? "ok" : "fewer");
    printf("t: done\n");
    fflush(stdout);
    pause();
    return 0;
}
