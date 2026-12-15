/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <elf.h>
#include <stdint.h>
#include <sys/auxv.h>

/* For static judges comparing frame counts, bring the judge's own
 * pages in before the baseline. Otherwise the first call into a
 * cold libc page can look like a leaked frame. */
static void warm_image(void)
{
    const Elf64_Phdr *ph = (void *)getauxval(AT_PHDR);
    unsigned long count = getauxval(AT_PHNUM);
    unsigned long page = getauxval(AT_PAGESZ);
    for (unsigned long i = 0; i < count; i++)
        if (ph[i].p_type == PT_LOAD)
            for (uintptr_t p = ph[i].p_vaddr & ~(page - 1);
                 p < ph[i].p_vaddr + ph[i].p_memsz; p += page)
                (void)*(volatile unsigned char *)p;
}
