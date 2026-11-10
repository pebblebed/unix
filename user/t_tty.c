/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The fifth differential test (test/diff/run.sh, syscall/ABI.md):
 * the console as a terminal. Hosted C against musl 1.2.5, run as
 * init on the reference kernel and on this one; the harness feeds
 * user/t_tty.stdin to both serial ports once "t: ready" has been
 * printed, so the line discipline sees the same bytes on both:
 * a plain line, a line with erases and a carriage return, a line
 * killed and retyped, an end of file, and bytes read in raw mode.
 * One "t: " line per fact both must agree on; the echo the
 * discipline writes is not one and is not compared. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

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
    printf("t: canonical again %d\n", tcsetattr(0, TCSANOW, &tio));
    int avail = -1;
    printf("t: fionread %d %d\n", ioctl(0, FIONREAD, &avail), avail);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
