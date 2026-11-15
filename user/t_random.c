/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md): getrandom.
 * Hosted C against musl 1.2.5, run as init on the reference kernel and
 * on this one; raw system calls, every argument a long. Lengths 0, 1,
 * 32, 256 and 257 and what each returns; two 32-byte draws that
 * differ; each flag the reference kernel takes (GRND_NONBLOCK,
 * GRND_RANDOM, GRND_INSECURE, and the pairs it allows), the flags'
 * upper 32 bits ignored (an unsigned int), and EINVAL for a flag it
 * does not know and for RANDOM with INSECURE, before the buffer is
 * looked at; EFAULT for a pointer outside the user half and for one
 * into an unmapped page; and a crude look at 4096 bytes: not all one
 * byte, and between 40 and 60 per cent of the bits set. Each line
 * computes its facts before printing them. It ends by sleeping, so
 * neither kernel has an init exit to react to. */
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

#define GRND_NONBLOCK 1L
#define GRND_RANDOM   2L
#define GRND_INSECURE 4L

static unsigned char buf[8192];

/* The call's result, or minus its errno. */
static long grnd(void *p, long n, long flags)
{
    long r = syscall(SYS_getrandom, (long)p, n, flags);
    return r < 0 ? -errno : r;
}

static void line(const char *what, long v)
{
    printf("t: %s %ld\n", what, v);
    fflush(stdout);
}

int main(void)
{
    line("len 0", grnd(buf, 0L, 0L));
    line("len 1", grnd(buf, 1L, 0L));
    line("len 32", grnd(buf, 32L, 0L));
    line("len 256", grnd(buf, 256L, 0L));
    line("len 257", grnd(buf, 257L, 0L));
    line("len 4096", grnd(buf, 4096L, 0L));

    unsigned char a[32], b[32];
    long ra = grnd(a, 32L, 0L);
    long rb = grnd(b, 32L, 0L);
    int differ = memcmp(a, b, sizeof a) != 0;
    line("two draws", ra == 32 && rb == 32);
    line("two draws differ", differ);

    line("flags NONBLOCK", grnd(buf, 16L, GRND_NONBLOCK));
    line("flags RANDOM", grnd(buf, 16L, GRND_RANDOM));
    line("flags INSECURE", grnd(buf, 16L, GRND_INSECURE));
    line("flags NONBLOCK|RANDOM", grnd(buf, 16L, GRND_NONBLOCK | GRND_RANDOM));
    line("flags NONBLOCK|INSECURE", grnd(buf, 16L, GRND_NONBLOCK | GRND_INSECURE));
    line("flags upper half", grnd(buf, 16L, 1L << 32));
    line("flags RANDOM|INSECURE", grnd(buf, 16L, GRND_RANDOM | GRND_INSECURE));
    line("flags all three", grnd(buf, 16L, 7L));
    line("flags 8", grnd(buf, 16L, 8L));
    line("flags 0x80000000", grnd(buf, 16L, 0x80000000L));
    line("bad flag, bad pointer", grnd((void *)1L, 16L, 8L));

    line("pointer 1", grnd((void *)1L, 16L, 0L));
    line("pointer kernel", grnd((void *)0xffff800000000000UL, 16L, 0L));
    line("pointer NULL, len 0", grnd(NULL, 0L, 0L));
    void *page = mmap(NULL, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    line("pointer unmapped", grnd(page, 16L, 0L));

    long r = grnd(buf, 4096L, 0L);
    long ones = 0;
    int constant = 1;
    for (long i = 0; i < 4096; i++) {
        for (unsigned char c = buf[i]; c; c >>= 1)
            ones += c & 1;
        if (buf[i] != buf[0])
            constant = 0;
    }
    long bits = 8 * 4096;
    line("4096 read", r);
    line("4096 not constant", !constant);
    line("4096 bits 40..60 per cent", ones * 100 >= 40 * bits && ones * 100 <= 60 * bits);

    puts("t: done");
    fflush(stdout);
    for (;;)
        pause();
}
