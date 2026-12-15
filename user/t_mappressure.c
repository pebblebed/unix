/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Keep a second mm alive across eviction. The archive alias and its
 * private copy cover exactly the same file offset in both spaces. */
#include <fcntl.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#define P 4096UL
#define LEN (512 * P)
#define LIMIT (128 * 1024 * 1024UL)
#define RW (PROT_READ | PROT_WRITE)
#define MEM_GETFRAMES 0x89f8

static int nullfd;
static volatile unsigned char *image;
static size_t image_len;

/* The test's own demand-loaded text is evictable too. Bring every
 * archive page of this executable back before comparing counts. */
static void warm_image(void)
{
    for (size_t i = 0; i < image_len; i += P)
        (void)image[i];
}
static unsigned char *archive, *copy, *dirty, *anon;

static unsigned long census(unsigned long *users)
{
    unsigned long w[19];
    if (ioctl(nullfd, MEM_GETFRAMES, w))
        return 0;
    *users = w[6];
    return w[0];
}

static uint64_t digest(void)
{
    uint64_t h = 0;
    for (size_t i = 0; i < LEN; i++)
        h = h * 31 + archive[i];
    return h;
}

static int intact(void)
{
    return copy[0] == (unsigned char)(archive[0] ^ 255) &&
           dirty[37] == 93 && anon[71] == 182;
}

int main(void)
{
    struct utsname u;
    uname(&u);
    int here = !strcmp(u.sysname, "Punix");
    nullfd = open("/dev/null", O_RDONLY);
    int exe = open("/bin/t_mappressure", O_RDONLY);
    off_t size = lseek(exe, 0, SEEK_END);
    if (size <= 0)
        goto fail;
    image_len = size;
    image = mmap(NULL, image_len, PROT_READ, MAP_SHARED, exe, 0);
    close(exe);
    if (image == MAP_FAILED)
        goto fail;
    warm_image();
    int fd = open("/bin/t_gohello", O_RDONLY);
    if (mount("tmpfs", "/mnt/a", "tmpfs", 0, "size=64k"))
        goto fail;
    int tmp = open("/mnt/a/data", O_RDWR | O_CREAT, 0600);
    if (fd < 0 || tmp < 0 || ftruncate(tmp, P))
        goto fail;
    archive = mmap(NULL, LEN, PROT_READ, MAP_SHARED, fd, 0);
    copy = mmap(NULL, P, RW, MAP_PRIVATE, fd, 0);
    dirty = mmap(NULL, P, RW, MAP_SHARED, tmp, 0);
    anon = mmap(NULL, P, RW, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (archive == MAP_FAILED || copy == MAP_FAILED || dirty == MAP_FAILED || anon == MAP_FAILED)
        goto fail;
    close(fd);
    close(tmp);
    uint64_t original = digest();
    copy[0] = archive[0] ^ 255;
    dirty[37] = 93;
    anon[71] = 182;
    int gate[2];
    if (pipe(gate))
        goto fail;
    pid_t pid = fork();
    if (!pid) {
        char c;
        close(gate[1]);
        _exit(read(gate[0], &c, 1) != 1 || digest() != original || !intact());
    }
    if (pid < 0)
        goto fail;
    close(gate[0]);
    int clean = 1, saved = 1, recovered = 1;
    unsigned long baseline = 0;
    /* Warm the reporting path before comparing repeated frame counts. */
    if (here)
        printf("note: pressure across %lu archive pages\n", LEN / P);
    for (int round = 0; round < 3; round++) {
        unsigned char *mem = mmap(NULL, LIMIT, RW, MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
        if (mem == MAP_FAILED)
            goto fail;
        unsigned long before = 0, after = 0, cold = 0;
        unsigned long free = census(&before);
        /* Exceed even the entire free count. Linux has no census, so
         * exercise the same stores at a fixed size on the reference. */
        size_t pages = here ? free + 128 : 8192;
        if (!round)
            printf("d: touching %zu anonymous pages\n", pages);
        if ((here && !free) || pages > LIMIT / P)
            goto fail;
        for (size_t i = 0; i < pages; i++)
            mem[i * P] = (unsigned char)(i + 1);
        for (size_t i = 0; i < pages; i++)
            saved &= mem[i * P] == (unsigned char)(i + 1);
        if (munmap(mem, LIMIT))
            goto fail;
        census(&cold);
        clean &= digest() == original;
        saved &= intact();
        warm_image();
        census(&after);
        if (here) {
            printf("note: round %d user frames %lu cold %lu warm %lu\n", round, before, cold, after);
            if (!round)
                baseline = before;
            recovered &= cold + 128 <= after && after == baseline;
        }
    }
    if (write(gate[1], "x", 1) != 1)
        goto fail;
    int status;
    int child = waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status);
    printf("t: immutable refault %d\n", clean);
    printf("t: tmpfs cow anonymous %d\n", saved);
    printf("t: fork aliases %d\n", child);
    printf("t: pressure recovery %d\n", recovered);
    puts("t: done");
    for (;;) pause();
fail:
    puts("t: pressure setup failed");
    for (;;) pause();
}
