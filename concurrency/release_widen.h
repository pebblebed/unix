/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Test-only, never in the shipped kernel (the root Makefile,
 * build/pipeclose/; PLAN.md, p4): adaptive.c as emitted, compiled
 * again with this file included first, so that adaptive_release's
 * load of the lock's waiters word, the first touch of the lock after
 * the exchange that frees it, is preceded by a call of
 * release_widen (files/pipe_alloc.c, PIPE_CLOSE_WIDEN). The macro
 * names the builtin it wraps; a macro is not expanded inside its own
 * expansion, so the load is the emitted one. The other load of
 * adaptive.c (a holder's state, in acquire) is not the waiters word
 * and is passed through. */
#pragma once
#include <stdint.h>

void release_widen(uint64_t *waiters);

#define __atomic_load_n(p, o) \
    (__builtin_strcmp(#p, "&l->waiters") == 0 ? release_widen((uint64_t *)(void *)(p)) : (void)0, \
     __atomic_load_n(p, o))
