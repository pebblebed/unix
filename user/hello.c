/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The exec target of the boot exercise: report what it was given and
 * exit 7. */
#include "sys.h"

int main(int argc, char **argv, char **envp)
{
    int envc = 0;
    while (envp[envc])
        envc++;
    puts_("hello: pid ");
    putnum(getpid());
    puts_(", argc ");
    putnum(argc);
    if (argc > 1) {
        puts_(", argv[1] ");
        puts_(argv[1]);
    }
    puts_(", envc ");
    putnum(envc);
    if (envc > 0) {
        puts_(", envp[0] ");
        puts_(envp[0]);
    }
    puts_("\n");
    return 7;
}
