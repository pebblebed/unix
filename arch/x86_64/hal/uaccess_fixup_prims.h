/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted hal/uaccess_fixup.c
 * (hal/uaccess_fixup.lean names each by the text of its call). The
 * fix-up table is the .uaccess_fixup section, an entry a site
 * (hal/uaccess_site.S, emitted, fills it; boot/kernel.ld gathers it
 * between the two symbols), and nothing writes it. */
#pragma once
#include <stdint.h>

struct uaccess_site {
    uint64_t site;
    uint64_t landing;
};
extern const struct uaccess_site uaccess_fixup_start[], uaccess_fixup_end[];
