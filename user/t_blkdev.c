/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Boot once with a fresh disk, then read the same image read-only.
 * The host independently constructs and compares the entire image. */
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/uio.h>
#include <unistd.h>
#include "frame_words.h"

#define DISK (2 * 1024 * 1024)
#define START 4093
#define LENGTH (65536 + 17)
#define CHECK(x) do { if (!(x)) { printf("t: blk failure line %d errno %d\n", __LINE__, errno); return; } } while (0)

static unsigned char pattern[LENGTH], actual[LENGTH + 2];

static void exercise(void)
{
    struct stat st;
    const char *path = "/dev/vda";
    CHECK(!stat(path, &st) && S_ISBLK(st.st_mode));
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        CHECK(errno == ENXIO);
        puts("t: blk absent");
        return;
    }
    CHECK(!fstat(fd, &st) && S_ISBLK(st.st_mode) && st.st_blksize == 4096);
    CHECK(major(st.st_rdev) == 254 && minor(st.st_rdev) == 0);
    uint64_t size = 0;
    unsigned long sectors = 0;
    int logical = 0, block = 0, ro = -1;
    CHECK(!ioctl(fd, 0x80081272, &size) && size == DISK);
    CHECK(!ioctl(fd, 0x1260, &sectors) && sectors == DISK / 512);
    CHECK(!ioctl(fd, 0x1268, &logical) && (logical == 512 || logical == 4096));
    CHECK(!ioctl(fd, 0x80081270, &block) && block == 4096);
    CHECK(!ioctl(fd, 0x125e, &ro) && (ro == 0 || ro == 1));
    CHECK(ioctl(fd, 0x80081272, (void *)1) == -1 && errno == EFAULT);
    CHECK(ioctl(fd, 0x1268, (void *)-1) == -1 && errno == EFAULT);
    CHECK(pread(fd, actual, 1, -1) == -1 && errno == EINVAL);
    CHECK(pread(fd, (void *)1, 1, 0) == -1 && errno == EFAULT);
    CHECK(lseek(fd, 0, SEEK_END) == DISK && read(fd, actual, 1) == 0);
    CHECK(lseek(fd, 1, SEEK_CUR) == -1 && errno == EINVAL);
    CHECK(lseek(fd, -1, SEEK_SET) == -1 && errno == EINVAL);
    CHECK(pread(fd, actual, 2, DISK - 1) == 1);
    CHECK(write(fd, actual, 1) == -1 && errno == EBADF);
    for (int i = 0; i < LENGTH; i++)
        pattern[i] = (unsigned char)(i * 37 + (i >> 8) + 19);
    char marker[] = "PEB-1254";
    char observed[sizeof marker] = { 0 };
    struct iovec vec[] = { { marker, 3 }, { marker + 3, 5 } };
    if (!ro) {
        CHECK(!close(fd));
        fd = open(path, O_WRONLY);
        CHECK(fd >= 0 && writev(fd, vec, 2) == 8 && !close(fd));
        fd = open(path, O_RDWR);
        CHECK(fd >= 0 && lseek(fd, 1, SEEK_SET) == 1);
        CHECK(pwrite(fd, (void *)1, 1, 0) == -1 && errno == EFAULT);
        CHECK(pwrite(fd, pattern, LENGTH, START) == LENGTH);
        CHECK(pwrite(fd, "Z!", 2, DISK - 1) == 1);
        CHECK(pwrite(fd, pattern, 1, DISK) == -1 && errno == ENOSPC);
        CHECK(lseek(fd, 0, SEEK_CUR) == 1);
        CHECK(!fdatasync(fd) && !fsync(fd));
    } else {
        int wr = open(path, O_WRONLY);
        CHECK(wr >= 0 && write(wr, marker, 1) == -1 && errno == EPERM);
        CHECK(!close(wr));
        wr = open(path, O_RDWR);
        CHECK(wr >= 0 && pwrite(wr, marker, 1, DISK) == -1 && errno == EPERM);
        CHECK(!close(wr));
    }
    CHECK(lseek(fd, 0, SEEK_SET) == 0);
    vec[0].iov_base = observed;
    vec[1].iov_base = observed + 3;
    CHECK(readv(fd, vec, 2) == 8 && !strcmp(marker, observed));
    CHECK(pread(fd, actual, sizeof actual, START - 1) == sizeof actual);
    CHECK(!actual[0] && !actual[LENGTH + 1] && !memcmp(actual + 1, pattern, LENGTH));
    CHECK(pread(fd, actual, 1, DISK - 1) == 1 && actual[0] == 'Z');
    CHECK(!close(fd));
    int census = open("/dev/null", O_RDONLY);
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    for (int i = 0; i < FRAME_TRIES; i++) {
        CHECK(!frame_words_quiet(census, before));
        fd = open(path, O_RDONLY);
        CHECK(fd >= 0 && pread(fd, actual, 4096, START) == 4096 && !close(fd));
        CHECK(!frame_words_quiet(census, after));
        if (units_born(before, after))
            continue;
        CHECK(frames_loose(before) == frames_loose(after));
        CHECK(!close(census));
        printf("t: blk %s sector %d\n", ro ? "persisted" : "written", logical);
        return;
    }
    puts("t: blk census unstable");
}

int main(void)
{
    exercise();
    puts("t: blk done");
    fflush(stdout);
    for (;;)
        pause();
}
