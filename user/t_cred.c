/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Run as init. Isolate irreversible changes in children. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/un.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) printf("t: FAIL %d %s errno %d\n", __LINE__, #x, errno); } while (0)
#define ERR(x,e) CHECK((x) == -1 && errno == (e))
#define S(n,...) syscall(SYS_##n, __VA_ARGS__)

static void ids(void)
{
    unsigned r, e, s, a, b, c;
    CHECK(getresuid(&r,&e,&s) == 0);
    CHECK(getresgid(&a,&b,&c) == 0);
    CHECK(r == getuid() && e == geteuid() && a == getgid() && b == getegid());
    printf("t: ids %u %u %u %u %u %u\n", r,e,s,a,b,c);
}

static void transitions(void)
{
    CHECK(!S(setresgid,11,12,13));
    CHECK(!S(setresuid,21,22,23));
    ids();
    ERR(S(setresuid,22,24,21), EPERM);
    ERR(S(setresgid,12,14,11), EPERM);
    ERR(S(setreuid,23,-1), EPERM);
    ERR(S(setregid,13,-1), EPERM);
    ERR(S(setuid,22), EPERM);
    ERR(S(setgid,12), EPERM);
    ids();
    CHECK(!S(setgid,13) && !S(setuid,23));
    CHECK(!S(setregid,-1,11) && !S(setreuid,-1,21));
    ids();
    CHECK(!S(setresgid,13,11,-1) && !S(setresuid,23,21,-1));
    CHECK(!S(setregid,13,-1) && !S(setreuid,23,-1));
    ids();
    ERR(S(setgroups,0,NULL), EPERM);
    ERR(S(setgroups,65537,1), EPERM);
    ERR(S(setgroups,1,1), EPERM);
    ERR(S(setuid,-1), EINVAL);
    ERR(S(setgid,-1), EINVAL);
}

static volatile sig_atomic_t sender;
static void handler(int sig, siginfo_t *info, void *ctx)
{
    (void)sig;
    (void)ctx;
    sender = info->si_uid;
}

static void *worker(void *arg)
{
    (void)arg;
    return (void *)(long)(getuid() == 41 && geteuid() == 42 &&
                          getgid() == 31 && getegid() == 32 && getgroups(0,NULL) == 3);
}

static void observe(void)
{
    struct sockaddr_un addr = {.sun_family = AF_UNIX, .sun_path = "listener"};
    int server = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!bind(server, (void *)&addr, sizeof addr) && !listen(server, 1));
    CHECK(!S(setresgid,31,32,33) && !S(setresuid,41,42,43));
    pthread_t thread;
    void *result;
    CHECK(!pthread_create(&thread,NULL,worker,NULL));
    CHECK(!pthread_join(thread,&result) && result == (void *)1);
    int fd = open("/proc/self/status", O_RDONLY);
    char buf[4096] = {0};
    CHECK(read(fd,buf,sizeof buf-1) > 0);
    close(fd);
    CHECK(strstr(buf,"Uid:\t41\t42\t43\t42\n"));
    CHECK(strstr(buf,"Gid:\t31\t32\t33\t32\n"));
    CHECK(strstr(buf,"Groups:\t7 7 99"));
    char path[96];
    snprintf(path, sizeof path, "/proc/%d/task/%d/status", getpid(), getpid());
    fd = open(path, O_RDONLY);
    memset(buf, 0, sizeof buf);
    CHECK(read(fd, buf, sizeof buf - 1) > 0 && strstr(buf, "Groups:\t7 7 99"));
    close(fd);
    int client = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!connect(client, (void *)&addr, sizeof addr));
    int peer = accept(server, NULL, NULL);
    struct sigaction sa = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO};
    CHECK(!sigaction(SIGUSR1,&sa,NULL));
    CHECK(!kill(getpid(),SIGUSR1) && sender == 41);
    sender = 0;
    CHECK(!S(tgkill,getpid(),syscall(SYS_gettid),SIGUSR1) && sender == 41);
    int sv[2];
    CHECK(!socketpair(AF_UNIX,SOCK_STREAM,0,sv));
    CHECK(!S(setresuid,-1,41,42));
    struct ucred u;
    socklen_t len = sizeof u;
    CHECK(!getsockopt(sv[0],SOL_SOCKET,SO_PEERCRED,&u,&len));
    CHECK(u.uid == 42 && u.gid == 32 && u.pid == getpid());
    CHECK(!getsockopt(peer, SOL_SOCKET, SO_PEERCRED, &u, &len));
    CHECK(u.uid == 42 && u.gid == 32 && u.pid == getpid());
    CHECK(!getsockopt(client, SOL_SOCKET, SO_PEERCRED, &u, &len));
    CHECK(u.uid == 0 && u.gid == 0 && u.pid == getpid());
    CHECK(!S(setresuid,-1,42,-1));
    /* Linux copies effective IDs to saved IDs at exec. */
    CHECK(!S(setresgid,-1,-1,32));
    int status, pid = fork();
    if (!pid)
        _exit(worker(NULL) != (void *)1);
    CHECK(pid > 0 && waitpid(pid,&status,0) == pid && status == 0);
    fflush(stdout);
    execl("/bin/t_cred","t_cred","child",NULL);
    CHECK(0);
}

static void saved_ids(void)
{
    CHECK(!S(setresgid,31,32,33) && !S(setresuid,41,42,43));
    ERR(execl("missing","missing",NULL), ENOENT);
    ids();
    fflush(stdout);
    execl("/bin/t_cred","t_cred","postexec",NULL);
    CHECK(0);
}

static void socket_access(void)
{
    struct sockaddr_un a = {.sun_family = AF_UNIX, .sun_path = "stream"};
    struct sockaddr *addr = (void *)&a;
    int listener = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!bind(listener,addr,sizeof a) && !listen(listener,4));
    CHECK(!chown(a.sun_path,41,0) && !chmod(a.sun_path,0600));
    int client = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!S(setresuid,-1,42,-1));
    ERR(connect(client,addr,sizeof a), EACCES);
    CHECK(!S(setresuid,-1,0,-1));
    CHECK(!connect(client,addr,sizeof a));
    close(client);
    CHECK(!S(setresuid,-1,41,-1));
    client = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!connect(client,addr,sizeof a));
    close(client);
    CHECK(!chmod(a.sun_path,0666));
    CHECK(!S(setresuid,-1,0,-1) && !S(setresuid,-1,42,-1));
    client = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!connect(client,addr,sizeof a));
    close(client);
    CHECK(!S(setresuid,-1,0,-1));
    CHECK(!chmod(a.sun_path,0555));
    close(listener);
    client = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(!S(setresuid,-1,42,-1));
    ERR(connect(client,addr,sizeof a), EACCES);
    CHECK(!S(setresuid,-1,0,-1));
    ERR(connect(client,addr,sizeof a), ECONNREFUSED);
    close(client);

    strcpy(a.sun_path,"dgram");
    int server = socket(AF_UNIX, SOCK_DGRAM, 0);
    client = socket(AF_UNIX, SOCK_DGRAM, 0);
    CHECK(!bind(server,addr,sizeof a) && !chmod(a.sun_path,0600));
    CHECK(!S(setresuid,-1,42,-1));
    ERR(connect(client,addr,sizeof a), EACCES);
    ERR(sendto(client,"x",1,0,addr,sizeof a), EACCES);
    CHECK(!S(setresuid,-1,0,-1) && !chmod(a.sun_path,0622));
    CHECK(!S(setresuid,-1,42,-1));
    CHECK(sendto(client,"x",1,0,addr,sizeof a)==1);
    CHECK(!connect(client,addr,sizeof a));
}

static void dac(void)
{
    CHECK(!S(setgid,32) && !S(setresuid,41,42,43));
    CHECK(!access("real",R_OK));
    ERR(S(faccessat2,AT_FDCWD,"real",R_OK,AT_EACCESS), EACCES);
    ERR(open("real",O_RDONLY), EACCES);
    CHECK(open("owner",O_RDONLY) >= 0 && open("group",O_RDONLY) >= 0);
    CHECK(open("supp",O_RDONLY) >= 0 && open("other",O_RDONLY) >= 0);
    ERR(open("supp",O_WRONLY), EACCES);
    ERR(open("supp",O_NOATIME), EPERM);
    ERR(fcntl(open("supp",O_RDONLY),F_SETFL,O_NOATIME), EPERM);
    ERR(chmod("supp",0777), EPERM);
    ERR(chown("owner",0,-1), EPERM);
    ERR(chown("owner",-1,44), EPERM);
    CHECK(!chown("owner",-1,7));
    CHECK(!chmod("owner",0600));
    ERR(truncate("supp",0), EACCES);
    struct timespec times[2] = {{1,0},{2,0}};
    ERR(utimensat(AT_FDCWD,"supp",times,0), EPERM);
    ERR(utimensat(AT_FDCWD,"supp",NULL,0), EACCES);
    CHECK(!utimensat(AT_FDCWD,"other",NULL,0));
    ERR(chdir("private"), EACCES);
    ERR(fchdir(open("private",O_PATH)), EACCES);
    ERR(open("private/../other",O_RDONLY), EACCES);
    ERR(open("locked/new",O_CREAT,0600), EACCES);
    ERR(symlink("owner","locked/link"), EACCES);
    ERR(link("owner","locked/hard"), EACCES);
    ERR(mkfifo("locked/pipe",0600), EACCES);
    ERR(rmdir("private"), EPERM);
    ERR(open("private/foo",O_CREAT,0600), EACCES);
    ERR(mkdir("locked/foo",0700), EACCES);
    ERR(unlink("supp"), EPERM);
    ERR(rename("supp","new"), EPERM);
    CHECK(!mkdir("mine",0700));
    CHECK(creat("mine/file",0600) >= 0);
    struct stat st;
    CHECK(!stat("mine/file",&st) && st.st_uid == 42 && st.st_gid == 32);
    ERR(rename("mine/file","other"), EPERM);
    CHECK(!unlink("mine/file"));
    CHECK(!mkdir("sg/sub",0700));
    CHECK(!stat("sg/sub",&st) && st.st_gid == 99 && (st.st_mode & S_ISGID));
    ERR(execl("real","real",NULL), EACCES);
    ERR(mount("none","mine","tmpfs",0,NULL), EPERM);
    ERR(umount2("mine",0), EPERM);
    ERR(chroot("."), EPERM);
    ERR(S(pivot_root,"mine","mine"), EPERM);
    ERR(kill(1,0), EPERM);
    ERR(S(tkill,1,0), EPERM);
    ERR(S(tgkill,1,1,0), EPERM);
    CHECK(!kill(1,SIGCONT));
    puts("t: dac");
}

static void run(void (*fn)(void))
{
    fflush(stdout);
    int pid = fork(), status;
    if (!pid) {
        fn();
        fflush(stdout);
        _exit(0);
    }
    CHECK(pid > 0 && waitpid(pid,&status,0) == pid && status == 0);
}

int main(int argc, char **argv)
{
    if (argc > 1 && !strcmp(argv[1],"postexec")) {
        ids();
        ERR(S(setuid,43), EPERM);
        ERR(S(setresuid,-1,43,-1), EPERM);
        ERR(S(setgid,33), EPERM);
        return 0;
    }
    if (argc > 1) {
        ids();
        CHECK(getauxval(AT_UID)==41 && getauxval(AT_EUID)==42);
        CHECK(getauxval(AT_GID)==31 && getauxval(AT_EGID)==32);
        CHECK(getgroups(0,NULL)==3);
        return 0;
    }
    mount("proc","/proc","proc",0,NULL);
    /* Punix mounts /tmp at boot. Use a fresh mount on both. */
    CHECK(!mkdir("/tmp/cred",0755));
    CHECK(!mount("tmpfs","/tmp/cred","tmpfs",0,NULL));
    CHECK(!chdir("/tmp/cred") && !chmod(".",01777));
    umask(0);
    ids();
    unsigned g[] = {99,7,7}, bad = -1;
    CHECK(!S(setgroups,0,NULL) && getgroups(0,NULL)==0);
    ERR(S(setgroups,1,&bad), EINVAL);
    ERR(S(setgroups,65537,NULL), EINVAL);
    ERR(S(setgroups,1,1), EFAULT);
    unsigned many[64];
    for (int i = 0; i < 64; i++)
        many[i] = 64 - i;
    CHECK(!S(setgroups,64,many) && getgroups(64,many) == 64);
    CHECK(many[0] == 1 && many[63] == 64);
    CHECK(!S(setgroups,3,g));
    CHECK(getgroups(0,NULL)==3);
    ERR(getgroups(-1,NULL), EINVAL);
    ERR(getgroups(2,g), EINVAL);
    ERR(S(getgroups,3,1), EFAULT);
    CHECK(getgroups(3,g)==3 && g[0]==7 && g[1]==7 && g[2]==99);
    ERR(S(getresuid,g,1,g), EFAULT);
    ERR(S(getresgid,g,g,1), EFAULT);
    ERR(S(setuid,-1), EINVAL);
    ERR(S(setgid,-1), EINVAL);
    CHECK(!S(setuid,1UL<<32) && !S(setgid,1UL<<32));
    run(transitions);
    run(observe);
    run(saved_ids);
    run(socket_access);
    CHECK(!mkdir("private",0700) && !mkdir("locked",0755));
    CHECK(!mkdir("sg",0777) && !chown("sg",0,99) && !chmod("sg",02777));
    CHECK(creat("real",0400)>=0 && !chown("real",41,0));
    CHECK(creat("owner",0400)>=0 && !chown("owner",42,0));
    CHECK(creat("group",0040)>=0 && !chown("group",0,32));
    CHECK(creat("supp",0040)>=0 && !chown("supp",0,7));
    CHECK(creat("other",0006)>=0);
    ERR(execl("real","real",NULL), EACCES);
    run(dac);
    ids();
    puts("t: done");
    fflush(stdout);
    pause();
}
