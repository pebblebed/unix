/* Copyright 2026 Pebblebed Management Company, LLC. */
/* strstr, trusted (arch/x86_64/INVARIANTS.md, "lib/strstr.c"). It
 * stays C because it returns a pointer into the string it is given
 * as const, and the printer of model/Print.lean has no cast that
 * drops a qualifier. The two routines it calls, strlen and strncmp,
 * are emitted and proved (lib/string.lean, lib/string_run.lean). */
#include "lib/string.h"

char *strstr(const char *h, const char *nd)
{
    size_t n = strlen(nd);
    if (!n)
        return (char *)h;
    for (; *h; h++)
        if (strncmp(h, nd, n) == 0)
            return (char *)h;
    return 0;
}
