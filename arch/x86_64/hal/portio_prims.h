/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives: x86 port I/O. Axioms in arch/x86_64/INVARIANTS.md
 * ("port I/O"). */
#pragma once
#include <stdint.h>

static inline void outb(uint16_t port, uint8_t v)
{
    __asm__ volatile ("outb %0, %1" : : "a"(v), "Nd"(port) : "memory");
}

static inline uint8_t inb(uint16_t port)
{
    uint8_t v;
    __asm__ volatile ("inb %1, %0" : "=a"(v) : "Nd"(port) : "memory");
    return v;
}
