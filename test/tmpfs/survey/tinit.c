/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * tinit: the init of the tmpfs survey's guest on the reference kernel
 * (PLAN.md, w2a; doc/tmpfs-survey.md). Mounts proc, devtmpfs and a
 * tmpfs on /tmp (as this kernel's first grain will at boot), runs
 * /bin/sh /etc/survey.rc (which traces each probe into /trace, on the
 * initramfs, so the traces do not land in the tmpfs being surveyed,
 * and prints them) and powers off.
 */
#include <stdio.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void)
{
    mount("proc", "/proc", "proc", 0, 0);
    mount("devtmpfs", "/dev", "devtmpfs", 0, 0);
    printf("tinit: mount /tmp: %d\n", mount("tmpfs", "/tmp", "tmpfs", 0, 0));
    fflush(stdout);
    pid_t p = fork();
    if (p == 0) {
        char *argv[] = { "sh", "/etc/survey.rc", 0 };
        char *env[] = { "PATH=/bin", "HOME=/", "TERM=vt100", 0 };
        execve("/bin/sh", argv, env);
        _exit(127);
    }
    int st;
    while (waitpid(p, &st, 0) != p)
        ;
    printf("tinit: survey.rc exited %d\n", WEXITSTATUS(st));
    fflush(stdout);
    sync();
    reboot(RB_POWER_OFF);
    return 0;
}
