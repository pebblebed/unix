/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md; PLAN.md,
 * n1c): an image whose writable segment is mostly .bss. Hosted C
 * against musl 1.2.5. `big` is a 48 MB zero-initialised static array,
 * past the file's bytes, and `data` a little over three pages of
 * initialised ones, so the segment's file bytes end inside a page
 * that the .bss continues (`edge`, the first .bss bytes after them,
 * read as zero there). It reads the first, middle and last pages of
 * `big`, writes them and reads them back, then a forked child writes
 * a page of `big` no one has touched and the parent reads it still
 * zero. It prints what it read and a sum. Run as init it ends by
 * sleeping (no init exit for either kernel to react to); run as a
 * child (user/t_bssexec.c) it exits with the sum's low bits. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define BIG   (48u << 20)
#define PAGE  4096u
#define NDATA 1600                                   /* 12800 bytes: three pages and a part */

/* External, so the compiler keeps them whole and in their sections. */
unsigned char big[BIG];
unsigned long edge[8];
unsigned long data[NDATA] = { 11, 22, 33, [512] = 44, [1024] = 55, [NDATA - 1] = 66 };

int main(int argc, char **argv)
{
    const char *how = argc > 1 ? argv[1] : "init";
    unsigned long sum = 0;
    printf("t: bss as %s\n", how);
    printf("t: data %lu %lu %lu %lu %lu %lu\n", data[0], data[1], data[2], data[512], data[1024],
           data[NDATA - 1]);
    for (int i = 0; i < NDATA; i++)
        sum += data[i];
    unsigned long e = 0;
    for (int i = 0; i < 8; i++)
        e |= edge[i];
    printf("t: edge %lu\n", e);
    const unsigned at[3] = { 0, BIG / 2, BIG - PAGE };
    for (int i = 0; i < 3; i++) {
        unsigned char *p = &big[at[i]];
        unsigned before = p[0] | p[PAGE - 1];
        p[0] = (unsigned char)(i + 1);
        p[PAGE - 1] = (unsigned char)(10 * (i + 1));
        printf("t: page %u read %u wrote %u %u\n", at[i] / PAGE, before, p[0], p[PAGE - 1]);
        sum += p[0] + p[PAGE - 1];
    }
    unsigned untouched = BIG / 4;                    /* a page of big nothing has written */
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        big[untouched] = 77;
        big[0] = 99;
        _exit(big[untouched] == 77 && big[0] == 99 ? 0 : 1);
    }
    int st = 0;
    if (pid < 0 || waitpid(pid, &st, 0) != pid)
        printf("t: fork failed\n");
    else
        printf("t: child status %d, parent reads %u %u\n", WEXITSTATUS(st), big[untouched], big[0]);
    sum += big[untouched] + big[0];
    printf("t: sum %lu\n", sum);
    fflush(stdout);
    if (getpid() != 1)
        return (int)(sum & 0x7f);
    for (;;)
        pause();
}
