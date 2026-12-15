/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Static x86-64 images small enough to inspect byte for byte. */
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#define P 4096
#define BASE 0x400000
#define PATH "/tmp/demand"
#define RX (PF_R | PF_X)
#define RW (PF_R | PF_W)
static unsigned char image[5 * P] __attribute__((aligned(P)));
static Elf64_Ehdr *const eh = (void *)image;
static Elf64_Phdr *const ph = (void *)(image + sizeof(Elf64_Ehdr));

/* All internal branches are relative. Exit with 7 for success. */
extern const char sparse[], overlap[], tail[], bus[], hold[], finish[];
__asm__(
    ".pushsection .text.probes,\"ax\"\n.balign 4096\n"
    "sparse: cmpb $0,0x2bfffff\n"    /* last byte of 40 MiB */
    "jne fail_probe\n"
    "cmpb $0,0x3000000\n"           /* unaligned pure bss prefix */
    "jne fail_probe\n"
    "cmpb $0,0x14ffffff\n"
    "jne fail_probe\n"
    "movb $1,0x14ffffff\n"
    "jmp pass_probe\n"
    "overlap: cmpb $41,0x401000\n"   /* before second p_vaddr */
    "jne fail_probe\n"
    "cmpb $42,0x401123\n"
    "jne fail_probe\n"
    "cmpb $43,0x401124\n"            /* equal sizes, no clip */
    "jne fail_probe\n"
    "cmpb $44,0x402000\n"            /* surviving right slice */
    "jne fail_probe\n"
    "movb $0,0x401123\n"            /* later permission */
    "lea 32(%rsp),%rsi\n"           /* argc, argv[0], NULL, empty env */
    "1: lodsq\n"
    "mov %rax,%rcx\n"
    "lodsq\n"
    "test %rcx,%rcx\n"
    "jz fail_probe\n"
    "cmp $3,%rcx\n"
    "jne 1b\n"
    "cmp $0x400040,%rax\n"
    "jne fail_probe\n"
    "cmpl $1,(%rax)\n"
    "jne fail_probe\n"
    "jmp pass_probe\n"
    "tail: cmpb $42,0x401123\n"
    "jne fail_probe\n"
    "cmpb $0,0x401124\n"
    "jne fail_probe\n"
    "cmpb $0,0x401fff\n"
    "jne fail_probe\n"
    "jmp pass_probe\n"
    "bus: mov 0x401000,%eax\n"
    "jmp fail_probe\n"
    "hold: mov $1,%eax\n"           /* ready on stdout, wait on stdin */
    "mov %eax,%edi\n"
    "mov %eax,%edx\n"
    "mov %rsp,%rsi\n"
    "syscall\n"
    "xor %eax,%eax\n"
    "xor %edi,%edi\n"
    "syscall\n"
    "pass_probe: mov $7,%edi\n"
    "jmp 2f\n"
    "fail_probe: mov $1,%edi\n"
    "2: mov $60,%eax\n"
    "syscall\n"
    "finish: .balign 4096\n.popsection\n");

static void segment(int flags, long off, long va, long file, long mem)
{
    ph[eh->e_phnum++] = (Elf64_Phdr){
        .p_type = PT_LOAD, .p_flags = flags, .p_offset = off,
        .p_vaddr = va, .p_filesz = file, .p_memsz = mem, .p_align = P
    };
}

static void start(const char *entry, long size)
{
    memset(image, 0, sizeof image);
    *eh = (Elf64_Ehdr){
        .e_ident = { 127, 'E', 'L', 'F', ELFCLASS64, ELFDATA2LSB, EV_CURRENT },
        .e_type = ET_EXEC, .e_machine = EM_X86_64, .e_version = EV_CURRENT,
        .e_ehsize = sizeof *eh, .e_phoff = sizeof *eh, .e_phentsize = sizeof *ph,
        .e_entry = BASE + 1024 + ((uintptr_t)entry - (uintptr_t)sparse)
    };
    memcpy(image + 1024, sparse, (uintptr_t)finish - (uintptr_t)sparse);
    segment(RX, 0, BASE, size, size);
}

static void save(long len)
{
    int fd = open(PATH, O_CREAT | O_TRUNC | O_WRONLY, 0755);
    long n = len < (long)sizeof image ? len : (long)sizeof image;
    if (fd < 0 || write(fd, image, n) != n || ftruncate(fd, len) || close(fd))
        printf("t: image setup failed %d\n", errno);
}

static int result(pid_t pid)
{
    int s;
    if (pid <= 0 || waitpid(pid, &s, 0) != pid)
        return -100;
    return WIFEXITED(s) ? WEXITSTATUS(s) : -WTERMSIG(s);
}

static int run(void)
{
    pid_t p = fork();
    if (!p) {
        execle(PATH, PATH, (char *)NULL, (char *[]){ NULL });
        _exit(100 + errno);
    }
    return result(p);
}

static void lifetime(void)
{
    int ready[2], go[2];
    pipe(ready);
    pipe(go);
    start(hold, P);
    save(P);
    pid_t p = fork();
    if (!p) {
        dup2(ready[1], 1);
        dup2(go[0], 0);
        execl(PATH, PATH, (char *)NULL);
        _exit(100 + errno);
    }
    close(ready[1]);
    char c = 0;
    int live = read(ready[0], &c, 1) == 1;
    int busy = open(PATH, O_WRONLY) < 0 && errno == ETXTBSY;
    int denied = truncate(PATH, 0) < 0 && errno == ETXTBSY;
    write(go[1], &c, 1);
    int status = result(p);
    int fd = open(PATH, O_WRONLY);
    printf("t: lifetime %d %d %d %d %d\n", live, busy, denied, status,
           fd >= 0 && !close(fd) && !truncate(PATH, 0));
    close(go[0]);
    close(go[1]);
    close(ready[0]);

    /* Fail after a successful first splice, then try again. */
    start(hold, P);
    segment(RW, P, BASE + P, P, 1);
    save(P);
    int i = 0;
    while (i < 16 && run() == -SIGSEGV)
        i++;
    printf("t: rollback %d %d\n", i, !truncate(PATH, 0));
}

/* Punix rejects W+X before committing. Compare frame owners across
 * repeated failures in this same process, after warming the path.
 * The counts are the whole system's, and the kernel's spawner makes
 * eight threads a round beside this loop, each with an exec buffer
 * (owner 7). A round in which the thread words (16 to 18: cached
 * stacks, cached units, live threads) moved is taken again; a leak
 * stays in every round. On failure a "d: " line, not compared, names
 * the words that moved. */
static int rollback_frames(void)
{
    start(hold, P);
    segment(RX | PF_W, P, BASE + P, P, P);
    save(2 * P);
    int fd = open("/dev/null", O_RDONLY);
    unsigned long before[19], after[19];
    int ok = 0;
    for (int round = 0; round < 8; round++) {
        for (int i = 0; i <= 64; i++) {
            execl(PATH, PATH, (char *)NULL);
            if (errno != ENOEXEC)
                return 0;
            if (!i && ioctl(fd, 0x89f8, before))
                return 0;
        }
        if (ioctl(fd, 0x89f8, after))
            return 0;
        if (before[16] != after[16] || before[17] != after[17] || before[18] != after[18])
            continue;
        ok = before[4] == after[4] && before[6] == after[6] && before[7] == after[7];
        break;
    }
    if (!ok) {
        printf("d: rollback frames moved:");
        for (int k = 0; k < 19; k++)
            if (before[k] != after[k])
                printf(" %d:%ld", k, (long)after[k] - (long)before[k]);
        printf("\n");
    }
    close(fd);
    return ok && !truncate(PATH, 0);
}

static volatile int data = 37;
static volatile int bss[4096];
static void cow(void)
{
    volatile unsigned char *text = (void *)sparse;
    unsigned char old = *text;
    bss[4095] = 17;
    pid_t p = fork();
    if (!p) {
        data++;
        bss[4095]++;
        /* Use a separate text page so execution stays RX. */
        if (mprotect((void *)text, P, PROT_READ | PROT_WRITE))
            _exit(2);
        *text = old ^ 1;
        _exit(data == 38 && bss[4095] == 18 && *text == (old ^ 1));
    }
    int status = result(p);
    printf("t: cow %d %d %d %d\n", status, *text == old, data, bss[4095]);
}

int main(void)
{
    setbuf(stdout, NULL);
    start(sparse, 40L << 20);
    /* Linux checks overcommit separately for each vm_brk_flags.
     * Six 48 MiB runs exceed the old aggregate zero-page cap. */
    for (int i = 0; i < 6; i++)
        segment(RW, 17, 0x3000011 + i * (48L << 20), 0, (48L << 20) - 17);
    save(40L << 20);
    printf("t: sparse %d\n", run());

    start(overlap, 3 * P);
    segment(RW, 4 * P + 0x123, BASE + P + 0x123, 1, 1);
    image[4 * P] = 41;
    image[4 * P + 0x123] = 42;
    image[4 * P + 0x124] = 43;
    image[2 * P] = 44;
    save(sizeof image);
    printf("t: overlap phdr %d\n", run());
    /* The byte ranges are disjoint but both include page 1. */
    ph[0].p_memsz = ph[0].p_filesz = P + 0x100;
    segment(PF_R, 2 * P, BASE + 2 * P, P, P);
    save(sizeof image);
    printf("t: shared boundary %d\n", run());

    eh->e_entry = BASE + 1024 + ((uintptr_t)tail - (uintptr_t)sparse);
    ph[1].p_memsz = P;
    image[5 * P - 1] = 45;
    save(sizeof image);
    printf("t: clipped %d\n", run());
    ph[1].p_flags = PF_R;
    save(sizeof image);
    struct utsname u;
    uname(&u);
    /* Linux ignores failed padzero on a read-only segment. */
    printf("t: readonly policy %d\n", run() == (!strcmp(u.sysname, "Punix") ? 7 : 1));

    /* No bss. EOF itself cuts the last file page short. */
    start(tail, 2 * P);
    image[P + 0x123] = 42;
    save(P + 0x124);
    printf("t: partial EOF %d\n", run());

    start(bus, 2 * P);
    save(P);
    printf("t: EOF data %d\n", run());
    eh->e_entry = BASE + P;
    save(P);
    printf("t: EOF fetch %d\n", run());
    lifetime();
    cow();
    printf("t: rollback frames %d\n", strcmp(u.sysname, "Punix") || rollback_frames());
    unlink(PATH);
    printf("t: done\n");
    for (;;)
        pause();
}
