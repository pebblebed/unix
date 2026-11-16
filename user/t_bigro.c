/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md; PLAN.md,
 * n1k2): an image whose read-only segment is 20 MB of file bytes,
 * past what this kernel's exec once copied (EXEC_MAX_PAGES was 4096
 * pages, 16 MB). Hosted C against musl 1.2.5. `big` is BIG_PAGES
 * pages of .rodata written by the assembler below, so the file holds
 * every byte and the compiler cannot fold a read of it: page p's
 * first word is p, its second a magic, the rest a value of p's own.
 * It sums the first, middle and last pages and prints each sum and
 * whether it is the one the formula gives. Run as init it ends by
 * sleeping; run as a child (user/t_bigroexec.c) it exits with 7 when
 * every sum is right; with "hold" (user/t_bigmem.c) it writes a byte
 * to descriptor 3 and sleeps, so a hundred of it can be counted.
 * The gate's image does not carry it: user/t_bigroexec.manifest. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#define BIG_PAGES 5120                               /* 20 MB */
#define PAGE_WORDS 1024                              /* 32-bit words a page */
#define MAGIC 0x6e316b32u                            /* "n1k2" */

__asm__(".section .rodata.big,\"a\",@progbits\n"
        ".balign 4096\n"
        ".globl big\n"
        "big:\n"
        "pg = 0\n"
        ".rept 5120\n"
        ".long pg\n"
        ".long 0x6e316b32\n"
        ".fill 1022, 4, (pg * 2654435761) & 0xffffffff\n"
        "pg = pg + 1\n"
        ".endr\n"
        ".text\n");
extern const uint32_t big[];

static uint32_t fill_of(uint32_t p)
{
    return (uint32_t)((uint64_t)p * 2654435761u);
}

/* The page's sum as read, and as the formula has it. */
static uint32_t sum_read(uint32_t p)
{
    const volatile uint32_t *w = &big[(uint64_t)p * PAGE_WORDS];
    uint32_t s = 0;
    for (int i = 0; i < PAGE_WORDS; i++)
        s += w[i];
    return s;
}

static uint32_t sum_want(uint32_t p)
{
    return p + MAGIC + 1022u * fill_of(p);
}

int main(int argc, char **argv)
{
    const char *how = argc > 1 ? argv[1] : "init";
    static const uint32_t pages[] = { 0, BIG_PAGES / 2, BIG_PAGES - 1 };
    int ok = 1;
    if (strcmp(how, "hold") != 0)
        printf("t: bigro as %s, %d pages of rodata\n", how, BIG_PAGES);
    for (unsigned i = 0; i < sizeof pages / sizeof pages[0]; i++) {
        uint32_t p = pages[i], got = sum_read(p);
        int right = got == sum_want(p) && big[(uint64_t)p * PAGE_WORDS] == p;
        ok &= right;
        if (strcmp(how, "hold") != 0)
            printf("t: page %u sum %08x %s\n", p, got, right ? "right" : "wrong");
    }
    fflush(stdout);
    if (strcmp(how, "child") == 0)
        _exit(ok ? 7 : 8);
    if (strcmp(how, "hold") == 0) {
        char c = ok ? 'y' : 'n';
        write(3, &c, 1);
    }
    for (;;)
        pause();
}
