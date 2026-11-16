/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * t_parent: what the reference kernel answers where a call acts on a
 * path's last component and the path is a corner case of the walk to
 * the parent (PLAN.md, g6, the walk's; fs/namei.c's
 * filename_parentat): no component, "." and "..", slashes after the
 * last component, a symbolic link as the last component or in the
 * middle, a name too long, a parent that is no directory. Init of a
 * guest on the reference kernel (run.sh), on a tmpfs; each line is a
 * call, its path and the errno. Not in the gate.
 */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <unistd.h>

static const char *en(int r)
{
    static char b[32];
    if (r >= 0)
        return "0";
    switch (errno) {
    case ENOENT: return "ENOENT";
    case EEXIST: return "EEXIST";
    case ENOTDIR: return "ENOTDIR";
    case EISDIR: return "EISDIR";
    case EINVAL: return "EINVAL";
    case EBUSY: return "EBUSY";
    case ENOTEMPTY: return "ENOTEMPTY";
    case ELOOP: return "ELOOP";
    case ENAMETOOLONG: return "ENAMETOOLONG";
    case EPERM: return "EPERM";
    case EACCES: return "EACCES";
    case EXDEV: return "EXDEV";
    }
    snprintf(b, sizeof b, "errno %d", errno);
    return b;
}

/* The tree every case starts from, under /tmp/p (the cwd):
 * d/ (a directory, with d/f a file and d/e an empty directory),
 * f (a file), ld -> d, lf -> f, dang -> nothing, lds -> "d/",
 * loop -> loop. */
static void tree(void)
{
    mkdir("/tmp/p", 0755);
    chdir("/tmp/p");
    mkdir("d", 0755);
    mkdir("d/e", 0755);
    close(open("d/f", O_CREAT | O_WRONLY, 0644));
    close(open("f", O_CREAT | O_WRONLY, 0644));
    symlink("d", "ld");
    symlink("f", "lf");
    symlink("nothing", "dang");
    symlink("d/", "lds");
    symlink("loop", "loop");
}

/* Everything under a directory, and it. */
static void rmtree(const char *p)
{
    DIR *d = opendir(p);
    struct dirent *de;
    char b[512];
    if (d == NULL)
        return;
    while ((de = readdir(d)) != NULL) {
        if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, ".."))
            continue;
        snprintf(b, sizeof b, "%s/%s", p, de->d_name);
        if (unlink(b) != 0)
            rmtree(b);
    }
    closedir(d);
    rmdir(p);
}

static void wipe(void)
{
    chdir("/");
    rmtree("/tmp/p");
    tree();
}

static char longname[300];

static const char *show(const char *p)
{
    if (longname[0] == 0 || strstr(p, longname) == NULL)
        return p;
    return p == longname ? "<256 bytes>" : p[0] == 'd' ? "d/<256 bytes>" : "f/<256 bytes>";
}

static void one(const char *call, const char *p)
{
    int r;
    wipe();
    if (!strcmp(call, "mkdir"))
        r = mkdir(p, 0755);
    else if (!strcmp(call, "unlink"))
        r = unlink(p);
    else if (!strcmp(call, "rmdir"))
        r = rmdir(p);
    else if (!strcmp(call, "creat"))
        r = open(p, O_CREAT | O_WRONLY, 0644);
    else if (!strcmp(call, "excl"))
        r = open(p, O_CREAT | O_EXCL | O_WRONLY, 0644);
    else if (!strcmp(call, "rename-from"))
        r = rename(p, p[0] == '/' ? "/x" : "x");
    else if (!strcmp(call, "rename-to-f"))
        r = rename(p[0] == '/' ? "/dev/console" : "f", p);
    else if (!strcmp(call, "rename-to-d"))
        r = rename(p[0] == '/' ? "/dev" : "d/e", p);
    else
        r = -2;
    printf("t: %-11s \"%s\" %s", call, show(p), en(r));
    if (r >= 0 && (!strcmp(call, "creat") || !strcmp(call, "excl")))
        close(r);
    /* What came of a link that was the last component. */
    if (!strcmp(p, "dang") || !strcmp(p, "dang/")) {
        struct stat st;
        printf(" (nothing: %s)", lstat("nothing", &st) == 0 ? (S_ISDIR(st.st_mode) ? "a directory" : "a file")
                                                             : "none");
    }
    printf("\n");
}

int main(void)
{
    static const char *calls[] = { "mkdir", "unlink", "rmdir", "creat", "excl", "rename-from", "rename-to-f",
                                   "rename-to-d", 0 };
    static char dlong[310], flong[310];
    static const char *paths[] = {
        "", "/", "//", ".", "..", "d/.", "d/..", "./", "new", "new/", "new//", "d/new", "d/new/", "f", "f/", "d",
        "d/", "d/e", "d/e/", "d/f/", "f/new", "nx/new", "ld", "ld/", "ld/new", "ld/new/", "lf", "lf/", "lf/new",
        "dang", "dang/", "dang/new", "lds", "lds/new", "loop", "loop/", "loop/new", longname, dlong, flong, 0 };
    mount("tmpfs", "/tmp", "tmpfs", 0, 0);
    memset(longname, 'n', 256);
    snprintf(dlong, sizeof dlong, "d/%s", longname);
    snprintf(flong, sizeof flong, "f/%s", longname);
    tree();
    for (int c = 0; calls[c]; c++)
        for (int i = 0; paths[i]; i++)
            one(calls[c], paths[i]);
    printf("t: done\n");
    fflush(stdout);
    sync();
    reboot(RB_POWER_OFF);
    return 0;
}
