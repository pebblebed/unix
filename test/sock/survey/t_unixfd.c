/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * t_unixfd: the socket survey's AF_UNIX probe (PLAN.md, n2a;
 * doc/sock-survey.md), the shape of fusermount's hand-back and of a
 * local daemon's control socket. A server binds a stream socket at a
 * path, listens, and a forked client connects; the client asks
 * SO_PEERCRED, sends a line and a pipe's read end by sendmsg with
 * SCM_RIGHTS; the server receives both by recvmsg, reads the pipe the
 * client wrote, and both see the other's close (read 0). Then a
 * socketpair(AF_UNIX, SOCK_DGRAM) passes a descriptor the same way.
 * Prints one line a step.
 */
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

#define PATH "/tmp/t_unixfd.sock"

static int send_fd(int s, const char *msg, int fd)
{
    char cbuf[CMSG_SPACE(sizeof(int))];
    struct iovec iov = { (void *)msg, strlen(msg) };
    struct msghdr m = { 0 };
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    m.msg_control = cbuf;
    m.msg_controllen = sizeof cbuf;
    struct cmsghdr *c = CMSG_FIRSTHDR(&m);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(c), &fd, sizeof fd);
    return sendmsg(s, &m, 0);
}

static int recv_fd(int s, char *buf, int n, int *fd)
{
    char cbuf[CMSG_SPACE(sizeof(int))];
    struct iovec iov = { buf, n - 1 };
    struct msghdr m = { 0 };
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    m.msg_control = cbuf;
    m.msg_controllen = sizeof cbuf;
    int k = recvmsg(s, &m, MSG_CMSG_CLOEXEC);
    *fd = -1;
    if (k < 0)
        return k;
    buf[k] = 0;
    struct cmsghdr *c = CMSG_FIRSTHDR(&m);      /* one message, one descriptor sent */
    if (c && c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS)
        memcpy(fd, CMSG_DATA(c), sizeof *fd);
    return k;
}

int main(void)
{
    struct sockaddr_un a = { .sun_family = AF_UNIX };
    strcpy(a.sun_path, PATH);
    unlink(PATH);
    int l = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (bind(l, (struct sockaddr *)&a, sizeof a) || listen(l, 4)) {
        perror("t: bind/listen");
        return 1;
    }
    printf("t: listening at %s\n", PATH);
    fflush(stdout);
    pid_t p = fork();
    if (p == 0) {
        int s = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (connect(s, (struct sockaddr *)&a, sizeof a)) {
            perror("t: connect");
            _exit(1);
        }
        struct ucred cr;
        socklen_t cl = sizeof cr;
        getsockopt(s, SOL_SOCKET, SO_PEERCRED, &cr, &cl);
        printf("t: client: peer pid is the server's: %d\n", cr.pid == getppid());
        int pp[2];
        pipe(pp);
        write(pp[1], "through the pipe", 16);
        close(pp[1]);
        printf("t: client: sendmsg %d\n", send_fd(s, "hello", pp[0]));
        close(pp[0]);
        char b[8];
        printf("t: client: read after the server's close %zd\n", read(s, b, sizeof b));
        _exit(0);
    }
    struct sockaddr_un peer;
    socklen_t pl = sizeof peer;
    int s = accept4(l, (struct sockaddr *)&peer, &pl, SOCK_CLOEXEC);
    printf("t: accepted, peer address length %u\n", (unsigned)pl);
    char buf[64], pbuf[64];
    int fd;
    int k = recv_fd(s, buf, sizeof buf, &fd);
    int r = fd >= 0 ? (int)read(fd, pbuf, sizeof pbuf - 1) : -1;
    if (r >= 0)
        pbuf[r] = 0;
    printf("t: server: recvmsg %d \"%s\", a descriptor %d, its pipe says \"%s\"\n", k, buf, fd >= 0,
           r >= 0 ? pbuf : "");
    close(fd);
    close(s);
    int st;
    waitpid(p, &st, 0);
    printf("t: client exited %d\n", WEXITSTATUS(st));
    close(l);
    unlink(PATH);

    int sp[2];
    if (socketpair(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0, sp)) {
        perror("t: socketpair");
        return 1;
    }
    int dn = open("/dev/null", O_RDONLY | O_CLOEXEC);
    printf("t: dgram sendmsg %d\n", send_fd(sp[0], "dgram", dn));
    k = recv_fd(sp[1], buf, sizeof buf, &fd);
    printf("t: dgram recvmsg %d \"%s\", a descriptor %d\n", k, buf, fd >= 0);
    return 0;
}
