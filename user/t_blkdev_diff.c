/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Compare a fresh 2 MiB virtio disk in each access mode. Print
 * negative errno on failure and check data as well as byte counts. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#define DISK (2 * 1024 * 1024)
#define CHECK(x) do { if (!(x)) { printf("t: FAIL line %d errno %d\n", __LINE__, errno); return; } } while (0)
#define SHOW(call) printf("t: " #call " %ld\n", result(call))

static long result(long r)
{
    return r < 0 ? -errno : r;
}

static void queries(int fd)
{
    static const unsigned long requests[] = {
        0x125e, 0x1260, 0x1268, 0x80081270, 0x80081272
    };
    for (unsigned i = 0; i < sizeof requests / sizeof *requests; i++) {
        unsigned long req = requests[i];
        for (int high = 0; high <= 1; high++) {
            unsigned long value = ~0UL;
            long r = syscall(SYS_ioctl, fd, req | ((unsigned long)high << 32), &value);
            printf("t: ioctl %lx high %d %ld value %lx\n", req, high, result(r), value);
        }
        printf("t: ioctl %lx fault %ld\n", req, result(syscall(SYS_ioctl, fd, req, 1)));
    }
    SHOW(syscall(SYS_ioctl, fd, 0x12ff, 0));
}

static void exercise(void)
{
    int ko = open("/lib/virtio_blk.ko", O_RDONLY);
    CHECK(ko >= 0);
    /* Linux assigns the major dynamically. Punix has a static node. */
    if (!syscall(SYS_finit_module, ko, "", 0)) {
        CHECK(!mount("devtmpfs", "/dev", "devtmpfs", 0, NULL));
    } else {
        CHECK(errno == ENOSYS);
    }
    close(ko);
    const char *path = "/dev/vda";
    struct stat st;
    CHECK(!stat(path, &st));
    printf("t: stat %d %ld\n", !!S_ISBLK(st.st_mode), st.st_size);
    int rd = open(path, O_RDONLY);
    CHECK(rd >= 0);
    CHECK(!fstat(rd, &st));
    printf("t: fstat %d %ld %ld\n", !!S_ISBLK(st.st_mode), st.st_size, st.st_blksize);
    queries(rd);
    SHOW(syscall(SYS_fadvise64, rd, 0, 512, 0));
    SHOW(syscall(SYS_sync_file_range, rd, 0, 512, 7));
    SHOW(syscall(SYS_copy_file_range, rd, 0, rd, 0, 1, 0));
    int ro = -1;
    CHECK(!ioctl(rd, 0x125e, &ro) && (ro == 0 || ro == 1));
    printf("t: readonly %s\n", ro ? "on" : "off");
    int flags = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC);
    CHECK(flags >= 0);
    SHOW(fcntl(flags, F_GETFD));
    SHOW(fcntl(flags, F_GETFL) & O_NONBLOCK);
    close(flags);

    static unsigned char data[8193], buf[8195];
    for (unsigned i = 0; i < sizeof data; i++)
        data[i] = i * 37 + (i >> 8) + 19;
    SHOW(read(rd, buf, 512));
    SHOW(write(rd, data, 1));
    SHOW(lseek(rd, -1, SEEK_SET));
    SHOW(lseek(rd, 0, SEEK_END));
    SHOW(lseek(rd, 1, SEEK_CUR));
    SHOW(lseek(rd, DISK + 1, SEEK_SET));
    SHOW(lseek(rd, 0, SEEK_CUR));
    SHOW(read(rd, buf, 1));
    SHOW(pread(rd, buf, 2, DISK - 1));
    SHOW(pread(rd, buf, 1, DISK + 1));
    SHOW(pread(rd, buf, 1, -1));
    close(rd);

    int wr = open(path, O_WRONLY);
    printf("t: wronly %ld\n", wr < 0 ? -errno : 0L);
    CHECK(wr >= 0);
    SHOW(read(wr, buf, 1));
    SHOW(write(wr, data, 512));
    SHOW(lseek(wr, 0, SEEK_CUR));
    close(wr);
    int fd = open(path, O_RDWR);
    printf("t: rdwr %ld\n", fd < 0 ? -errno : 0L);
    CHECK(fd >= 0);
    struct iovec vec[] = { { data, 7 }, { data + 7, 1024 } };
    SHOW(read(fd, buf, 512));
    if (ro) {
        SHOW(write(fd, data, 1));
        SHOW(pwrite(fd, data, 1, DISK));
        SHOW(writev(fd, vec, 2));
        SHOW(lseek(fd, 0, SEEK_CUR));
        SHOW(pread(fd, buf, sizeof buf, 0));
        static const unsigned char zero[sizeof buf];
        CHECK(!memcmp(buf, zero, sizeof buf));
        close(fd);
        return;
    }
    CHECK(!memcmp(data, buf, 512));
    SHOW(pwrite(fd, data, sizeof data, 4093));
    SHOW(pread(fd, buf, sizeof buf, 4092));
    CHECK(!buf[0] && !memcmp(data, buf + 1, sizeof data) && !buf[sizeof buf - 1]);
    SHOW(lseek(fd, 0, SEEK_CUR));
    SHOW(writev(fd, vec, 2));
    SHOW(lseek(fd, -1031, SEEK_CUR));
    vec[0] = (struct iovec){ buf, 513 };
    vec[1] = (struct iovec){ buf + 513, 518 };
    SHOW(readv(fd, vec, 2));
    CHECK(!memcmp(data, buf, 1031));
    SHOW(lseek(fd, -3, SEEK_END));
    SHOW(write(fd, data, 8));
    SHOW(write(fd, data, 1));
    SHOW(pwrite(fd, data, 1, DISK + 1));
    memset(buf, 0, 3);
    SHOW(pread(fd, buf, 8, DISK - 3));
    CHECK(!memcmp(data, buf, 3));
    SHOW(fdatasync(fd));
    SHOW(fsync(fd));
    close(fd);
}

int main(void)
{
    exercise();
    puts("t: done");
    fflush(stdout);
    pause();
}
