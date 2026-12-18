/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted checks on allocator payloads. The boot CPU sets the flag
 * before it frees the first page. No writer after that. */
#pragma once
#include <stdbool.h>
#include "memory_management/page_alloc/frame.h"
#include "lib/panic.h"
#include "lib/string.h"

#define MEM_POISON_FREE  0x6b
#define MEM_POISON_ALLOC 0x5a

extern bool mem_poison_on;

/* The caller owns the slot. Check every byte except a slab link,
 * then overwrite even the link. Both sizes are whole words. */
static inline void mem_poison_alloc(uint8_t *p, uint64_t size, uint64_t skip)
{
    for (uint64_t i = skip; i < size; i++) {
        if (p[i] != MEM_POISON_FREE) {
            uint64_t word;
            memcpy(&word, p + i - i % sizeof word, sizeof word);
            if (size == FRAME_SIZE)
                panic("poison: frame %lu byte %lu word 0x%lx", frame_index(frame_of_virt(p)), i, word);
            panic("poison: object 0x%lx class %lu byte %lu word 0x%lx", (uint64_t)p, size, i, word);
        }
    }
    memset(p, MEM_POISON_ALLOC, size);
}
