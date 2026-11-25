/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * t_resolv: the socket survey's musl probe (PLAN.md, n2a;
 * doc/sock-survey.md), a judge of names since n2c (test/netd/run.sh
 * runs it on both kernels, its lines compared). getaddrinfo of a name
 * (musl's resolver: /etc/hosts, then /etc/resolv.conf's servers),
 * connect to each answer in turn, an HTTP/1.0 GET written, the reply
 * read to its end; prints one line a step.
 *   t_resolv NAME PORT PATH
 */
#include <netdb.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

int main(int argc, char **argv)
{
    if (argc != 4) {
        fprintf(stderr, "usage: t_resolv NAME PORT PATH\n");
        return 2;
    }
    struct addrinfo hints, *res, *ai;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    int e = getaddrinfo(argv[1], argv[2], &hints, &res);
    if (e) {
        printf("t: getaddrinfo: %s\n", gai_strerror(e));
        return 1;
    }
    int fd = -1;
    for (ai = res; ai; ai = ai->ai_next) {
        char host[64];
        getnameinfo(ai->ai_addr, ai->ai_addrlen, host, sizeof host, 0, 0, NI_NUMERICHOST);
        printf("t: answer family %d %s\n", ai->ai_family, host);
        fd = socket(ai->ai_family, ai->ai_socktype | SOCK_CLOEXEC, ai->ai_protocol);
        if (fd < 0)
            continue;
        if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0)
            break;
        perror("t: connect");
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);
    if (fd < 0)
        return 1;
    char req[256];
    int n = snprintf(req, sizeof req, "GET %s HTTP/1.0\r\nHost: %s\r\n\r\n", argv[3], argv[1]);
    if (write(fd, req, n) != n) {
        perror("t: write");
        return 1;
    }
    char buf[4096];
    long total = 0;
    ssize_t k;
    while ((k = read(fd, buf, sizeof buf)) > 0)
        total += k;
    printf("t: read %ld bytes, last %zd\n", total, k);
    close(fd);
    return 0;
}
