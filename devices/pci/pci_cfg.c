/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/pci/pci.lean by `lake build pci_gen`. Do not
 * edit. The Lean file holds the functions below and their proofs:
 * the address word's fields recovered and its reserved bits clear
 * (`addr_bus` .. `addr_inj`, `addr_reserved`), the data port inside
 * 0xCFC..0xCFF and aligned (`port_window`), and a write-ones probe's
 * readback decoded as the region's size (`size_probe`);
 * devices/pci/pci_gen.lean is the printer that produced this text.
 * The port traffic is devices/pci/pci.c (trusted).
 */
#include <stdint.h>
#include "devices/pci/pci.h"

uint64_t pci_cfg_addr(uint64_t bus, uint64_t dev, uint64_t fn, uint64_t off);
uint64_t pci_cfg_port(uint64_t off, uint64_t size);
uint64_t pci_bar_kind(uint64_t lo);
uint64_t pci_bar_base(uint64_t lo, uint64_t hi, uint64_t kind);
uint64_t pci_bar_size(uint64_t m, uint64_t kind);

uint64_t pci_cfg_addr(uint64_t bus, uint64_t dev, uint64_t fn, uint64_t off)
{
    uint64_t b;
    uint64_t d;
    uint64_t f;
    uint64_t r;
    uint64_t a;
    b = (bus) % (256);
    d = (dev) % (32);
    f = (fn) % (8);
    r = (off) % (256) - (off) % (4);
    a = PCI_CFG_ENABLE;
    a = a + b * 65536;
    a = a + d * 2048;
    a = a + f * 256;
    a = a + r;
    return a;
}

uint64_t pci_cfg_port(uint64_t off, uint64_t size)
{
    uint64_t p;
    p = (off) % (4) - (off) % (size);
    p = PCI_CFG_DATA + p;
    return p;
}

uint64_t pci_bar_kind(uint64_t lo)
{
    uint64_t t;
    uint64_t k;
    t = (lo) % (8);
    k = PCI_BAR_RESERVED;
    if ((lo) % (2) == 1) {
        k = PCI_BAR_IO;
    } else {
        if (t == 0) {
            k = PCI_BAR_MEM32;
        } else {
            if (t == 4) {
                k = PCI_BAR_MEM64;
            }
        }
    }
    return k;
}

uint64_t pci_bar_base(uint64_t lo, uint64_t hi, uint64_t kind)
{
    uint64_t base;
    uint64_t r;
    if (kind == PCI_BAR_IO) {
        base = lo - (lo) % (4);
    } else {
        base = lo - (lo) % (16);
        if (kind == PCI_BAR_MEM64) {
            r = hi * 4294967296;
            base = base + r;
        }
    }
    return base;
}

uint64_t pci_bar_size(uint64_t m, uint64_t kind)
{
    uint64_t al;
    uint64_t x;
    uint64_t s;
    al = 16;
    if (kind == PCI_BAR_IO) {
        al = 4;
    }
    x = m - (m) % (al);
    s = 0;
    if (x != 0) {
        s = al;
        while (s < x && (x) % (s * 2) == 0) {
            s = s * 2;
        }
    }
    return s;
}
