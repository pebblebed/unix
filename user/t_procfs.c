/* Copyright 2026 Pebblebed Management Company, LLC. */
/* As init on both kernels. Linux's initramfs starts without proc. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>
#include <sys/sysinfo.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

#define PROC_MAGIC 0x9fa0
#define EXE "/bin/t_procfs"
#define FILEPATH "/tmp/proc-test"

static int link_is(const char *path, const char *want)
{
    char buf[256];
    ssize_t n = readlink(path, buf, sizeof buf);
    return n == (ssize_t)strlen(want) && !memcmp(buf, want, n);
}

static int listed(const char *dir, const char *name)
{
    int fd = open(dir, O_DIRECTORY);
    char buf[256] __attribute__((aligned(8)));
    int found = 0;
    long n;
    while ((n = syscall(SYS_getdents64, fd, buf, sizeof buf)) > 0) {
        for (long i = 0; i < n;) {
            struct dirent *d = (void *)(buf + i);
            if (!d->d_reclen || i + d->d_reclen > n) {
                close(fd);
                return 0;
            }
            if (!strcmp(d->d_name, name))
                found = 1;
            i += d->d_reclen;
        }
    }
    close(fd);
    return found && n == 0;
}

static char data[16384];

static int contents(const char *path)
{
    struct stat st;
    int fd = open(path, O_RDONLY);
    int ok = !fstat(fd, &st) && S_ISREG(st.st_mode) && !st.st_size;
    size_t used = 0;
    ssize_t n = -1;
    while (used + 37 < sizeof data && (n = read(fd, data + used, 37)) > 0)
        used += n;
    data[used] = 0;
    char head[8];
    ok = ok && used > 16 && n == 0 && lseek(fd, 0, SEEK_SET) == 0 &&
         read(fd, head, 8) == 8 && !memcmp(head, data, 8) &&
         pread(fd, head, 8, 2) == 8 && !memcmp(head, data + 2, 8) &&
         lseek(fd, 0, SEEK_CUR) == 8;
    close(fd);
    return ok;
}

/* musl adds 256 reserved bytes. Linux writes only the UAPI size. */
enum { SYSINFO_BYTES = 112 };
_Static_assert(SYS_sysinfo == 99 && sizeof(struct sysinfo) >= SYSINFO_BYTES &&
               offsetof(struct sysinfo, uptime) == 0 &&
               offsetof(struct sysinfo, loads) == 8 &&
               offsetof(struct sysinfo, totalram) == 32 &&
               offsetof(struct sysinfo, freeram) == 40 &&
               offsetof(struct sysinfo, sharedram) == 48 &&
               offsetof(struct sysinfo, bufferram) == 56 &&
               offsetof(struct sysinfo, totalswap) == 64 &&
               offsetof(struct sysinfo, freeswap) == 72 &&
               offsetof(struct sysinfo, procs) == 80 &&
               offsetof(struct sysinfo, totalhigh) == 88 &&
               offsetof(struct sysinfo, freehigh) == 96 &&
               offsetof(struct sysinfo, mem_unit) == 104, "sysinfo ABI");

struct sysinfo_wait {
    int ready[2];
    int release[2];
};

static void *sysinfo_worker(void *arg)
{
    struct sysinfo_wait *w = arg;
    char c = 'x';
    if (write(w->ready[1], &c, 1) == 1)
        (void)read(w->release[0], &c, 1);
    return NULL;
}

static int system_info(void)
{
    struct sysinfo info;
    memset(&info, 0xa5, sizeof info);
    if (syscall(SYS_sysinfo, &info) || info.mem_unit != 1 ||
        info.totalram < (16UL << 20) || info.totalram > (64UL << 30) ||
        !info.freeram || info.freeram > info.totalram || !info.procs)
        return 0;
    unsigned char *bytes = (void *)&info;
    for (size_t i = SYSINFO_BYTES; i < sizeof info; i++)
        if (bytes[i] != 0xa5)
            return 0;

    enum { NTHREADS = 5 };
    struct sysinfo_wait w;
    if (pipe(w.ready) || pipe(w.release))
        return 0;
    pthread_t th[NTHREADS];
    int made = 0;
    for (; made < NTHREADS; made++)
        if (pthread_create(&th[made], NULL, sysinfo_worker, &w))
            break;
    int ok = made == NTHREADS;
    for (int i = 0; i < made; i++) {
        char c;
        if (read(w.ready[0], &c, 1) != 1)
            ok = 0;
    }
    struct sysinfo with_threads;
    if (ok && (syscall(SYS_sysinfo, &with_threads) ||
               with_threads.mem_unit != 1 ||
               with_threads.procs < info.procs + NTHREADS))
        ok = 0;
    close(w.release[1]);
    for (int i = 0; i < made; i++)
        pthread_join(th[i], NULL);
    close(w.release[0]);
    close(w.ready[0]);
    close(w.ready[1]);
    if (!ok)
        return 0;

    char *a = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (a == MAP_FAILED)
        return 0;
    char *end = a + 4096;
    ok = !mprotect(end, 4096, PROT_NONE) &&
         !syscall(SYS_sysinfo, end - SYSINFO_BYTES) &&
         syscall(SYS_sysinfo, end - SYSINFO_BYTES + 1) == -1 && errno == EFAULT &&
         syscall(SYS_sysinfo, -1L) == -1 && errno == EFAULT;
    munmap(a, 8192);
    return ok;
}

static int cmdline(const char *path)
{
    char buf[128];
    int fd = open(path, O_RDONLY);
    ssize_t n = read(fd, buf, sizeof buf);
    close(fd);
    return n > 0 && buf[n - 1] == 0 && (!strcmp(buf, EXE) || !strcmp(buf, "t_procfs"));
}

static int process_stat(const char *path, int pid, int parent)
{
    if (!contents(path) || atoi(data) != pid)
        return 0;
    char *comm = strchr(data, ' '), *end = strrchr(data, ')');
    if (!comm || !end || strncmp(comm, " (t_procfs) ", 12) ||
        (end[2] != 'R' && !(pid != getpid() && end[2] == 'S')) || end[3] != ' ')
        return 0;
    char *p = end + 4;
    unsigned long long fields[53];
    for (int i = 4; i <= 52; i++) {
        fields[i] = strtoull(p, &end, 10);
        if (end == p || *end != (i == 52 ? '\n' : ' '))
            return 0;
        p = end + 1;
    }
    return !*p && (int)fields[4] == parent && (int)fields[5] == getpgrp() &&
           (int)fields[6] == getsid(0) && fields[20] == 1 && fields[23] &&
           fields[24] <= fields[23] / 4096;
}

static int maps(const char *path, void *addr)
{
    if (!contents(path) || !strstr(data, EXE) || !strstr(data, "[stack]"))
        return 0;
    unsigned long last = 0;
    int found = 0;
    for (char *s = strtok(data, "\n"); s; s = strtok(NULL, "\n")) {
        unsigned long a, b, off, ino;
        unsigned major, minor;
        char perms[5];
        if (sscanf(s, "%lx-%lx %4s %lx %x:%x %lu", &a, &b, perms, &off,
                   &major, &minor, &ino) != 7 || a < last || b <= a)
            return 0;
        last = b;
        if (a == (unsigned long)addr && !strcmp(perms, "r--p") && !off &&
            ino && strstr(s, FILEPATH))
            found = 1;
    }
    return found;
}

static int field(const char *key, int want)
{
    char *p = strstr(data, key);
    return p && atoi(p + strlen(key)) == want;
}

/* pthread_join returns when the exiting thread clears its tid word,
 * on both kernels before the group's count of threads drops. Wait
 * for the count, which must come down to this thread alone. */
static int alone(void)
{
    for (int i = 0; i < 100; i++) {
        if (contents("/proc/self/status") && field("Threads:", 1))
            return 1;
        usleep(10000);
    }
    return 0;
}

static int anon_link(int fd, const char *want)
{
    char path[64];
    snprintf(path, sizeof path, "/proc/self/fd/%d", fd);
    int ok = fd >= 0 && link_is(path, want);
    close(fd);
    return ok;
}

static int pseudo_links(void)
{
    int p[2], pair[2];
    if (pipe(p) || socketpair(AF_UNIX, SOCK_STREAM, 0, pair))
        return 0;
    char path[64], text[64];
    snprintf(path, sizeof path, "/proc/self/fd/%d", p[0]);
    ssize_t n = readlink(path, text, sizeof text - 1);
    int ok = n > 7 && !memcmp(text, "pipe:[", 6) && text[n - 1] == ']';
    if (ok) {
        text[n] = 0;
        snprintf(path, sizeof path, "/proc/self/fd/%d", p[1]);
        ok = link_is(path, text);
    }
    snprintf(path, sizeof path, "/proc/self/fd/%d", pair[0]);
    n = readlink(path, text, sizeof text);
    ok &= n > 9 && !memcmp(text, "socket:[", 8) && text[n - 1] == ']';
    close(p[0]);
    close(p[1]);
    close(pair[0]);
    close(pair[1]);
    return ok;
}

/* More than one slab object of maps text, with reads across the join. */
static int long_maps(void)
{
    char *a = mmap(NULL, 64 * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (a == MAP_FAILED)
        return 0;
    int ok = 1;
    for (int i = 0; i < 64; i += 2)
        ok &= !mprotect(a + 4096 * i, 4096, PROT_READ);
    ok &= contents("/proc/self/maps") && strlen(data) > 2048;
    munmap(a, 64 * 4096);
    return ok;
}

static int rounds(void)
{
    char buf[64];
    for (int i = 0; i < 128; i++) {
        if (!contents("/proc/self/stat") || !cmdline("/proc/self/cmdline"))
            return 0;
        int fd = open("/proc/self/maps", O_RDONLY);
        if (read(fd, buf, sizeof buf) <= 0 || close(fd) || !listed("/proc", "self"))
            return 0;
    }
    return 1;
}

int main(void)
{
    setbuf(stdout, NULL);
    struct statfs fs;
    struct stat st, image;
    int boot_proc = !statfs("/proc", &fs) && fs.f_type == PROC_MAGIC;
    if (!boot_proc)
        mount("proc", "/proc", "proc", MS_RDONLY, NULL);
    printf("t: proc %d self %d\n", !statfs("/proc", &fs) && fs.f_type == PROC_MAGIC,
           !lstat("/proc/self", &st) && S_ISLNK(st.st_mode));
    char pid[24], path[64], num[24], buf[64];
    snprintf(pid, sizeof pid, "%d", getpid());
    snprintf(path, sizeof path, "/proc/%s/exe", pid);
    printf("t: dir %d entries %d\n", !stat("/proc", &st) && (st.st_mode & 077777) == 040555,
           listed("/proc/self", "exe") && listed("/proc/self", "fd") &&
           listed("/proc/self", "maps") && listed("/proc/self", "status"));
    printf("t: pid %d root %d\n", link_is("/proc/self", pid),
           listed("/proc", pid) && listed("/proc", "cpuinfo") && listed("/proc", "meminfo"));
    printf("t: sysinfo %d\n", system_info() && alone());
    printf("t: stat %d cmdline %d\n", listed("/proc/self", "stat") &&
           process_stat("/proc/self/stat", getpid(), getppid()),
           listed("/proc/self", "cmdline") && cmdline("/proc/self/cmdline"));
    int exe = open("/proc/self/exe", O_RDONLY);
    printf("t: exe %d stat %d open %d\n", link_is(path, EXE) && link_is("/proc/self/exe", EXE),
           !stat(EXE, &image) && !stat(path, &st) && st.st_ino == image.st_ino && st.st_dev == image.st_dev,
           read(exe, buf, 4) == 4 && !memcmp(buf, "\177ELF", 4));
    close(exe);

    int fd = open(FILEPATH, O_RDWR | O_CREAT | O_TRUNC, 0600);
    write(fd, "hello", 5);
    snprintf(num, sizeof num, "%d", fd);
    snprintf(path, sizeof path, "/proc/self/fd/%s", num);
    int copy = open(path, O_RDONLY);
    printf("t: fd %d listed %d reopen %d\n", link_is(path, FILEPATH),
           listed("/proc/self/fd", num), read(copy, buf, 5) == 5 && !memcmp(buf, "hello", 5));
    close(copy);
    void *addr = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    char numeric[64];
    snprintf(numeric, sizeof numeric, "/proc/%s/maps", pid);
    printf("t: closed %d maps %d\n", lstat(path, &st) < 0 && errno == ENOENT,
           maps("/proc/self/maps", addr) && maps(numeric, addr));
    munmap(addr, 4096);
    unlink(FILEPATH);
    printf("t: long maps %d pipes and sockets %d\n", long_maps(), pseudo_links());
    printf("t: anon %d %d\n", anon_link(eventfd(0, 0), "anon_inode:[eventfd]"),
           anon_link(epoll_create1(0), "anon_inode:[eventpoll]"));
    printf("t: status %d\n", contents("/proc/self/status") && strstr(data, "Name:") &&
           strstr(data, "State:") && strstr(data, "Uid:") && strstr(data, "Gid:") &&
           field("\nPid:", getpid()) && field("Tgid:", getpid()) &&
           field("PPid:", getppid()) && field("Threads:", 1));
    printf("t: cpu %d\n", contents("/proc/cpuinfo") && strstr(data, "processor"));
    struct sysinfo info;
    unsigned long total, free_kb;
    printf("t: mem %d\n", contents("/proc/meminfo") &&
           sscanf(data, "MemTotal: %lu kB MemFree: %lu kB", &total, &free_kb) == 2 &&
           free_kb <= total && strstr(data, "MemAvailable:") &&
           !sysinfo(&info) && info.totalram * info.mem_unit == total * 1024);
    printf("t: missing %d\n", stat("/proc/999999", &st) < 0 && errno == ENOENT);
    int w = open("/proc/meminfo", O_WRONLY) < 0 ? errno : 0;
    int c = open("/proc/new", O_CREAT | O_WRONLY, 0600) < 0 ? errno : 0;
    int u = unlink("/proc/meminfo") < 0 ? errno : 0;
    /* Linux proc rejects a missing name before the readonly check. */
    printf("t: readonly %d %d %d\n", w, c == (boot_proc ? EROFS : ENOENT), u);
    int p[2];
    pipe(p);
    pid_t child = fork();
    if (!child) {
        close(p[1]);
        read(p[0], buf, 1);
        _exit(0);
    }
    close(p[0]);
    snprintf(path, sizeof path, "/proc/%d", child);
    int live = child > 0 && !stat(path, &st) && S_ISDIR(st.st_mode);
    snprintf(path, sizeof path, "/proc/%d/stat", child);
    live &= process_stat(path, child, getpid());
    snprintf(path, sizeof path, "/proc/%d/cmdline", child);
    live &= cmdline(path);
    snprintf(path, sizeof path, "/proc/%d/status", child);
    live &= contents(path) && field("\nPid:", child) && field("PPid:", getpid());
    snprintf(path, sizeof path, "/proc/%d/exe", child);
    live &= link_is(path, EXE);
    snprintf(path, sizeof path, "/proc/%d/stat", child);
    close(p[1]);
    waitpid(child, NULL, 0);
    printf("t: child %d gone %d\n", live, stat(path, &st) < 0 && errno == ENOENT);
    int mounted = !mount("proc", "/mnt/a", "proc", 0, NULL);
    int linked = mounted && link_is("/mnt/a/self", pid);
    int held = open("/mnt/a/self/status", O_RDONLY);
    int busy = held >= 0 && umount("/mnt/a") < 0 && errno == EBUSY;
    close(held);
    printf("t: mount %d busy %d unmount %d\n", linked, busy, !umount("/mnt/a"));

    int null = open("/dev/null", O_RDONLY);
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    int ok = rounds();
    int census = frame_words(null, before) == 0;
    ok &= census == boot_proc;
    /* The slab's frames are the whole kernel's: rounds in which the
     * kernel made a thread unit are taken again (frame_words.h). */
    int steady = !census;
    for (int pass = 0; pass < FRAME_TRIES; pass++) {
        ok &= rounds();
        if (steady)
            break;
        ok &= !frame_words(null, after);
        steady = !units_born(before, after);
        if (steady) {
            ok &= after[2] <= before[2];
            break;
        }
        printf("d: rounds taken again: a thread unit was born\n");
        memcpy(before, after, sizeof before);
    }
    ok &= steady;
    printf("t: repeat %d\n", ok);
    close(null);
    printf("t: done\n");
    for (;;)
        pause();
}
