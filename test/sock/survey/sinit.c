/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * sinit: the init of the socket survey's guest on the reference
 * kernel (PLAN.md, n2a; doc/sock-survey.md). Mounts proc, sys,
 * devtmpfs and a tmpfs on /tmp, loads the virtio-net driver's modules
 * from /lib by finit_module (Alpine's linux-virt builds them as
 * modules; test/netd/refmods.py takes them out), runs /bin/sh
 * /etc/survey.rc (which traces each probe and prints the traces) and
 * powers off.
 */
#include <fcntl.h>
#include <stdio.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static const char *mods[] = { "failover.ko", "net_failover.ko", "virtio_net.ko" };

int main(void)
{
    mount("proc", "/proc", "proc", 0, 0);
    mount("sysfs", "/sys", "sysfs", 0, 0);
    mount("devtmpfs", "/dev", "devtmpfs", 0, 0);
    mount("tmpfs", "/tmp", "tmpfs", 0, 0);
    for (unsigned i = 0; i < sizeof mods / sizeof mods[0]; i++) {
        char p[64];
        snprintf(p, sizeof p, "/lib/%s", mods[i]);
        int fd = open(p, O_RDONLY | O_CLOEXEC);
        long r = syscall(SYS_finit_module, fd, "", 0);
        printf("sinit: finit_module %s: %ld\n", mods[i], r);
        close(fd);
    }
    fflush(stdout);
    pid_t p = fork();
    if (p == 0) {
        char *argv[] = { "sh", "/etc/survey.rc", 0 };
        char *env[] = { "PATH=/bin", "HOME=/", 0 };
        execve("/bin/sh", argv, env);
        _exit(127);
    }
    int st;
    while (waitpid(p, &st, 0) != p)
        ;
    printf("sinit: survey.rc exited %d\n", WEXITSTATUS(st));
    fflush(stdout);
    sync();
    reboot(RB_POWER_OFF);
    return 0;
}
