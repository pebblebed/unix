/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives: x86 port I/O of 16 and 32 bits, for PCI
 * configuration mechanism 1 (devices/pci/pci.c). The 8-bit forms are
 * arch/x86_64/hal/portio_prims.h's. Axioms in arch/x86_64/INVARIANTS.md
 * ("devices/pci/pci.c"): each is the one instruction, ordered with
 * respect to surrounding memory accesses (Intel SDM: OUT, IN). */
#pragma once
#include <stdint.h>

static inline void outw(uint16_t port, uint16_t v)
{
    __asm__ volatile ("outw %0, %1" : : "a"(v), "Nd"(port) : "memory");
}

static inline uint16_t inw(uint16_t port)
{
    uint16_t v;
    __asm__ volatile ("inw %1, %0" : "=a"(v) : "Nd"(port) : "memory");
    return v;
}

static inline void outl(uint16_t port, uint32_t v)
{
    __asm__ volatile ("outl %0, %1" : : "a"(v), "Nd"(port) : "memory");
}

static inline uint32_t inl(uint16_t port)
{
    uint32_t v;
    __asm__ volatile ("inl %1, %0" : "=a"(v) : "Nd"(port) : "memory");
    return v;
}
