/* Copyright 2026 Pebblebed Management Company, LLC. */
/* One static judge, three hosted executables and their shared library. */
#ifdef answer
int shared_answer(void)
{
    return 42;
}
#else
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

#if defined(dynprobe) || defined(staticprobe)
extern int shared_answer(void);
extern char _start[], __ehdr_start[];

int main(int argc, char **argv)
{
    const Elf64_Ehdr *eh = (void *)__ehdr_start;
    unsigned long bias = eh->e_type == ET_DYN ? (unsigned long)eh : 0;
    unsigned long base = getauxval(AT_BASE);
    if (argc != 2 || strcmp(argv[0], "probe") ||
        strcmp((char *)getauxval(AT_EXECFN), argv[1]) ||
        getauxval(AT_PHDR) != (unsigned long)eh + eh->e_phoff ||
        getauxval(AT_PHNUM) != eh->e_phnum ||
        getauxval(AT_PHENT) != sizeof(Elf64_Phdr) ||
        getauxval(AT_ENTRY) != bias + eh->e_entry ||
        getauxval(AT_ENTRY) != (unsigned long)_start ||
        getauxval(AT_PAGESZ) != 4096 || !getauxval(AT_RANDOM))
        return 1;
    errno = 0;
    if (getauxval(AT_UID) || getauxval(AT_EUID) || getauxval(AT_GID) ||
        getauxval(AT_EGID) || getauxval(AT_SECURE) || errno)
        return 2;
#ifdef dynprobe
    if (!base || (base & 4095) || memcmp((void *)base, ELFMAG, SELFMAG) ||
        shared_answer() != 42)
        return 3;
    char maps[4096];
    int fd = open("/proc/self/maps", O_RDONLY);
    ssize_t n = read(fd, maps, sizeof maps - 1);
    close(fd);
    if (n <= 0)
        return 5;
    maps[n] = 0;
    if (!strstr(maps, argv[1]) || !strstr(maps, "/lib/ld-musl-x86_64.so.1"))
        return 6;
#else
    if (base || eh->e_type != ET_DYN)
        return 4;
#endif
    return 7;
}
#else
#define APP "/tmp/app"
#define LD "/tmp/ld"
static struct {
    Elf64_Ehdr eh;
    Elf64_Phdr ph[3];
    char name[64];
    unsigned char code[12];
} image = {
    .eh = {
        .e_ident = {127, 'E', 'L', 'F', ELFCLASS64, ELFDATA2LSB, EV_CURRENT},
        .e_type = ET_DYN, .e_machine = EM_X86_64, .e_version = EV_CURRENT,
        .e_phoff = sizeof(Elf64_Ehdr), .e_phnum = 2,
        .e_phentsize = sizeof(Elf64_Phdr), .e_ehsize = sizeof(Elf64_Ehdr)
    },
    .ph = {
        { .p_type = PT_LOAD, .p_flags = PF_R | PF_X, .p_align = 4096 },
        { .p_type = PT_INTERP }
    },
    /* exit(7), also when Linux starts this as an interpreter. */
    .code = {0xbf,7,0,0,0, 0xb8,60,0,0,0, 0x0f,0x05}
};

static void save(const char *path, const void *data, size_t n, int mode)
{
    int fd = open(path, O_WRONLY | O_TRUNC | O_CREAT, mode);
    if (fd < 0 || write(fd, data, n) != (ssize_t)n || close(fd))
        printf("t: setup failed %s %d\n", path, errno);
}

static int run(const char *path)
{
    pid_t p = fork();
    if (!p) {
        execl(path, "probe", path, (char *)NULL);
        _exit(100 + errno);
    }
    int st;
    if (p < 0 || waitpid(p, &st, 0) != p)
        return -1;
    return WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st);
}

static int probe(const char *interp, int size)
{
    strcpy(image.name, interp);
    image.ph[1].p_filesz = size < 0 ? strlen(interp) + 1 : (size_t)size;
    save(APP, &image, sizeof image, 0755);
    return run(APP);
}

/* Both images have private VMAs before the nested name fails. */
static int rollback(void)
{
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    int ok = 0;
    /* The exec frames are one per thread unit of the whole kernel: a
     * pass in which the kernel made a unit is taken again
     * (frame_words.h). */
    for (int pass = 0; pass < FRAME_TRIES; pass++) {
        for (int i = 0; i <= 64; i++) {
            execl(APP, APP, (char *)NULL);
            if (errno != ENOEXEC || (!i && frame_words(fd, before)))
                return 0;
        }
        if (frame_words(fd, after))
            return 0;
        if (units_born(before, after)) {
            printf("d: rollback taken again: a thread unit was born\n");
            continue;
        }
        ok = before[4] == after[4] && before[6] == after[6] && before[7] == after[7];
        break;
    }
    close(fd);
    return ok && !truncate(APP, 0) && !truncate(LD, 0);
}

int main(void)
{
    struct utsname u;
    uname(&u);
    int punix = !strcmp(u.sysname, "Punix");
    if (!punix)
        mount("proc", "/proc", "proc", MS_RDONLY, NULL);
    setbuf(stdout, NULL);
    printf("t: static pie %d\n", run("/bin/staticpie"));
    printf("t: dynamic pie %d\n", run("/bin/dynpie"));
    printf("t: dynamic exec %d\n", run("/bin/dynfixed"));
    image.eh.e_entry = (char *)image.code - (char *)&image;
    image.ph[0].p_filesz = image.ph[0].p_memsz = sizeof image;
    image.ph[1].p_offset = image.name - (char *)&image;
    printf("t: missing %d\n", probe(LD, -1));
    printf("t: directory %d\n", probe("/tmp", -1));
    save(LD, image.name, sizeof image.name, 0644);
    printf("t: no execute %d\n", probe(LD, -1));
    unlink(LD);
    save(LD, image.name, sizeof image.name, 0755);
    printf("t: bad magic %d\n", probe(LD, -1));
    save(LD, image.name, 3, 0755);
    printf("t: short %d\n", probe(LD, -1));
    int fd = open(LD, O_WRONLY);
    printf("t: writer %d\n", probe(LD, -1));
    close(fd);
    printf("t: empty %d\n", probe(LD, 0));
    printf("t: too long %d\n", probe(LD, 4097));
    printf("t: no nul %d\n", probe(LD, strlen(LD)));
    printf("t: past eof %d\n", probe(LD, 4096));
    /* Linux uses the first name only and ignores nested names.
     * Punix deliberately rejects both before publishing the mm. */
    image.ph[1].p_filesz = sizeof LD;
    save(LD, &image, sizeof image, 0755);
    save(APP, &image, sizeof image, 0755);
    int nested = run(APP);
    printf("t: nested policy %d\n", nested == (punix ? 100 + ENOEXEC : 7));
    printf("t: rollback %d\n", !punix || rollback());
    image.eh.e_phnum = 3;
    image.ph[2] = image.ph[1];
    unlink(LD);
    int duplicate = probe(LD, -1);
    printf("t: duplicate policy %d\n", duplicate == 100 + (punix ? ENOEXEC : ENOENT));
    puts("t: done");
    for (;;)
        pause();
}
#endif
#endif
