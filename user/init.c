/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The first process of the boot exercise (PLAN.md, item 11): fork and
 * exec, wait and the status, a thread by clone, vfork and exec, kill
 * and the signal status, exit_group with a thread still running, and
 * the end. Every line it prints is checked by the harness. */
#include "sys.h"

static volatile int thread_done;
static char thread_stack[4096] __attribute__((aligned(16)));

static void thread_main(void)
{
    puts_("init: thread ");
    putnum(gettid());
    puts_(" says hi\n");
    thread_done = 1;
}

static void spin_forever(void)
{
    for (;;)
        __asm__ volatile ("pause");
}

static void report(const char *what, long pid, int status)
{
    puts_("init: ");
    puts_(what);
    puts_(" child ");
    putnum(pid);
    if ((status & 0x7f) == 0) {
        puts_(" exited with status ");
        putnum((status >> 8) & 0xff);
    } else {
        puts_(" killed by signal ");
        putnum(status & 0x7f);
    }
    puts_("\n");
}

int main(int argc, char **argv, char **envp)
{
    (void)argv; (void)envp;
    int status;
    long pid, r;

    puts_("init: pid ");
    putnum(getpid());
    puts_(", argc ");
    putnum(argc);
    puts_("\n");

    /* fork, then exec in the child. */
    pid = fork();
    if (pid == 0) {
        char *av[] = { "hello", "world", 0 };
        char *ev[] = { "HOME=/", 0 };
        execve("/bin/hello", av, ev);
        puts_("init: exec failed\n");
        exit_group(99);
    }
    r = wait4(pid, &status, 0);
    if (r != pid)
        puts_("init: wait4 returned the wrong pid\n");
    report("forked", pid, status);

    /* a thread in this group */
    thread_done = 0;
    r = clone_thread(thread_main, thread_stack + sizeof thread_stack);
    if (r <= 0)
        puts_("init: clone failed\n");
    while (!thread_done)
        __asm__ volatile ("pause");
    puts_("init: thread done\n");

    /* vfork, then exec in the child; the parent runs again after it. */
    pid = vfork_raw();
    if (pid == 0) {
        char *av[] = { "hello", 0 };
        char *ev[] = { 0 };
        execve("hello", av, ev);
        exit_group(98);
    }
    r = wait4(-1, &status, 0);
    report("vforked", pid, status);

    /* a child that never exits: killed. */
    pid = fork();
    if (pid == 0)
        spin_forever();
    kill(pid, SIGKILL);
    r = wait4(pid, &status, 0);
    report("spinning", pid, status);

    /* a child with a spinning thread that calls exit_group: the whole
     * group ends. */
    pid = fork();
    if (pid == 0) {
        clone_thread(spin_forever, thread_stack + sizeof thread_stack);
        exit_group(5);
    }
    r = wait4(pid, &status, 0);
    report("exit_group", pid, status);

    /* a bad exec: a kernel pointer as the path */
    r = execve((const char *)0xffff800000000000ul, (char *const[]){ 0 }, (char *const[]){ 0 });
    puts_("init: exec of a kernel pointer returned ");
    putnum(r);
    puts_("\n");
    r = wait4(-1, &status, 0);
    puts_("init: no more children: wait4 returned ");
    putnum(r);
    puts_("\n");

    puts_("init: done\n");
    return 0;
}
