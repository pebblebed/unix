/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The fifth differential test (test/diff/run.sh, syscall/ABI.md):
 * the console as a terminal. Hosted C against musl 1.2.5, run as
 * init on the reference kernel and on this one; the harness feeds
 * user/t_tty.stdin to both serial ports once "t: ready" has been
 * printed, so the line discipline sees the same bytes on both:
 * a plain line, a line with erases and a carriage return, a line
 * killed and retyped, an end of file, bytes read in raw mode, and
 * raw reads timed by VTIME (the times printed as buckets, coarse
 * enough for two kernels under QEMU).
 * One "t: " line per fact both must agree on; the echo the
 * discipline writes is not one and is not compared. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

/* A bucket, never a time: VTIME 5 is half a second. */
static const char *bucket(long ms)
{
    if (ms < 200)
        return "at once";
    if (ms >= 400 && ms <= 1500)
        return "about half a second";
    return "neither";
}

/* One raw read of up to n bytes with VMIN min and VTIME time: what
 * it returned, the bytes (a newline as |), and how long it took. */
static void timed_read(const struct termios *raw, int min, int time, size_t n)
{
    struct termios t = *raw;
    t.c_cc[VMIN] = (cc_t)min;
    t.c_cc[VTIME] = (cc_t)time;
    tcsetattr(0, TCSANOW, &t);
    char b[16];
    long t0 = now_ms();
    long got = read(0, b, n);
    long ms = now_ms() - t0;
    for (long i = 0; i < got; i++)
        if (b[i] == '\n')
            b[i] = '|';
    printf("t: vmin %d vtime %d read %zu: %ld '%.*s' %s\n", min, time, n, got,
           got > 0 ? (int)got : 0, b, bucket(ms));
}

int main(void)
{
    printf("t: isatty %d %d %d\n", isatty(0), isatty(1), isatty(2));
    struct termios tio;
    int r = tcgetattr(0, &tio);
    printf("t: tcgetattr %d icanon %d echo %d echoe %d isig %d icrnl %d opost %d onlcr %d\n", r,
           (tio.c_lflag & ICANON) != 0, (tio.c_lflag & ECHO) != 0, (tio.c_lflag & ECHOE) != 0,
           (tio.c_lflag & ISIG) != 0, (tio.c_iflag & ICRNL) != 0, (tio.c_oflag & OPOST) != 0,
           (tio.c_oflag & ONLCR) != 0);
    printf("t: cc eof %d erase %d kill %d intr %d min %d time %d\n", tio.c_cc[VEOF], tio.c_cc[VERASE],
           tio.c_cc[VKILL], tio.c_cc[VINTR], tio.c_cc[VMIN], tio.c_cc[VTIME]);
    struct winsize ws;
    r = ioctl(0, TIOCGWINSZ, &ws);
    printf("t: winsize %d rows %d cols %d\n", r, ws.ws_row, ws.ws_col);
    errno = 0;
    printf("t: unknown ioctl %d errno %d\n", ioctl(0, 0x7777, 0), errno);
    errno = 0;
    printf("t: ioctl on a closed descriptor %d errno %d\n", ioctl(9, TIOCGWINSZ, &ws), errno);
    printf("t: ready\n");
    fflush(stdout);
    /* From here the results are held until the last input byte has
     * been read: the reference kernel echoes typed input from a work
     * queue, and an echo that lands inside a result line takes the
     * line out of the comparison (the harness keeps lines that begin
     * "t: "). Nothing is typed after the raw read, so nothing can
     * land in what is written then. */
    static char held[4096];
    setvbuf(stdout, held, _IOFBF, sizeof held);
    /* The bytes typed after the raw four may be split by the switch
     * to raw mode, their first part echoed without its newline: the
     * held lines start on a line of their own. */
    printf("\n");

    char line[128];
    for (int i = 0; i < 3; i++) {
        if (fgets(line, sizeof line, stdin) != NULL)
            printf("t: line %d: %s", i, line);
        else
            printf("t: line %d: none\n", i);
    }
    printf("t: end of file %d\n", fgets(line, sizeof line, stdin) == NULL && feof(stdin));
    clearerr(stdin);

    struct termios raw = tio;
    raw.c_lflag &= ~(ICANON | ECHO);
    raw.c_cc[VMIN] = 1;
    raw.c_cc[VTIME] = 0;
    printf("t: raw mode %d\n", tcsetattr(0, TCSANOW, &raw));
    /* the bytes may arrive in pieces (a raw read returns what is
     * there), so read until the four are in */
    char b[8];
    int total = 0;
    long got;
    while (total < 4 && (got = read(0, b + total, (size_t)(4 - total))) > 0)
        total += (int)got;
    printf("t: raw read %d: %.*s", total, total, b);
    printf("t: raw ends with a newline %d\n", total == 4 && b[3] == '\n');
    /* VTIME. Eight more bytes were typed after the four, the last
     * a newline (so their echo, if the canonical discipline saw
     * them, ends its line); wait until all are queued (a second at
     * most), so every read below sees a fixed queue and nothing
     * comes later: three with VMIN 0 come at once; five short of
     * VMIN 8 come when the timer between bytes runs out; with the
     * queue empty, VMIN 0 answers 0 at once without VTIME, after
     * it with. */
    int queued = 0;
    for (int i = 0; i < 100 && (ioctl(0, FIONREAD, &queued) != 0 || queued < 8); i++)
        usleep(10000);
    printf("t: vtime queued %d\n", queued);
    timed_read(&raw, 0, 50, 3);
    timed_read(&raw, 8, 5, 8);
    timed_read(&raw, 0, 0, 8);
    timed_read(&raw, 0, 5, 8);
    printf("t: canonical again %d\n", tcsetattr(0, TCSANOW, &tio));
    int avail = -1;
    printf("t: fionread %d %d\n", ioctl(0, FIONREAD, &avail), avail);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
