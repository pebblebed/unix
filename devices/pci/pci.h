/* Copyright 2026 Pebblebed Management Company, LLC. */
/* PCI configuration space by ports 0xCF8 and 0xCFC (mechanism 1) and
 * the table of what is on bus 0 (devices/pci/INVARIANTS.md). The
 * address word, the data port and a BAR's decoding are
 * devices/pci/pci_cfg.c, emitted from devices/pci/pci.lean; the port
 * traffic, its lock and the scan are devices/pci/pci.c, trusted. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

#define PCI_CFG_ADDRESS   0xCF8
#define PCI_CFG_DATA      0xCFC
#define PCI_CFG_ENABLE    0x80000000u     /* bit 31 of the address word */

/* A BAR's kind (pci_bar_kind). PCI_BAR_NONE is the scan's own: a BAR
 * that reads back zero (not implemented), or the high word of the
 * 64-bit BAR before it. */
#define PCI_BAR_MEM32     0
#define PCI_BAR_IO        1
#define PCI_BAR_MEM64     2
#define PCI_BAR_RESERVED  3
#define PCI_BAR_NONE      4

/* Configuration registers read by the scan (PCI Local Bus 3.0, 6.1). */
#define PCI_VENDOR        0x00
#define PCI_DEVICE        0x02
#define PCI_COMMAND       0x04
#define PCI_STATUS        0x06
#define PCI_PROGIF        0x09
#define PCI_SUBCLASS      0x0A
#define PCI_CLASS         0x0B
#define PCI_HEADER        0x0E
#define PCI_BAR0          0x10
#define PCI_SECONDARY_BUS 0x19            /* header type 1 */
#define PCI_CAP_PTR       0x34            /* header types 0 and 1 */
#define PCI_IRQ_LINE      0x3C
#define PCI_IRQ_PIN       0x3D

#define PCI_COMMAND_IO    0x1             /* I/O space decoding */
#define PCI_COMMAND_MEM   0x2             /* memory space decoding */
#define PCI_STATUS_CAPS   0x10            /* a capability list is present */
#define PCI_HEADER_MULTI  0x80            /* function 0: more functions */

#define PCI_CAP_MSI       0x05
#define PCI_CAP_VENDOR    0x09            /* virtio's structures are these */
#define PCI_CAP_MSIX      0x11

/* The table's bounds. PCI_FUNCS_MAX entries (bus 0 has 32 devices of
 * up to 8 functions; QEMU's machine uses a few); a function's walk of
 * its capability list ends after PCI_CAPS_MAX entries, the most that
 * fit between 0x40 and 0x100 at four bytes each, so a list that
 * loops ends; PCI_VCAPS_MAX vendor-specific offsets are kept. */
#define PCI_FUNCS_MAX     32
#define PCI_CAPS_MAX      48
#define PCI_VCAPS_MAX     8

struct pci_bar {
    uint64_t base;                        /* the address it decodes */
    uint64_t size;                        /* bytes, a power of two; 0 if none */
    uint8_t kind;                         /* PCI_BAR_* */
};

/* One function found on bus 0, as the scan read it. Written only by
 * pci_scan, on the boot CPU before any thread is created; read
 * only after. */
struct pci_func {
    uint8_t bus, dev, fn;
    uint16_t vendor, device;
    uint8_t class, subclass, progif;
    uint8_t header;                       /* header type, the multi-function bit included */
    uint8_t irq_line, irq_pin;            /* as the firmware left them; pin 0 is none */
    struct pci_bar bar[6];                /* header type 0: six; type 1: two; type 2: none */
    uint8_t msi, msix;                    /* the capabilities' offsets, 0 if absent */
    uint8_t nvendor;                      /* vendor-specific capabilities found */
    uint8_t vendor_cap[PCI_VCAPS_MAX];    /* their offsets, the first PCI_VCAPS_MAX in list order */
    bool caps_cut;                        /* the walk ended on its bound, not on a null pointer */
};

/* Configuration space of (bus, dev, fn) at off, an access of 1, 2 or 4
 * bytes at an offset aligned to its size, under the configuration
 * lock. A function that is absent reads all ones. */
uint8_t pci_cfg_read8(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off);
uint16_t pci_cfg_read16(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off);
uint32_t pci_cfg_read32(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off);
void pci_cfg_write8(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint8_t v);
void pci_cfg_write16(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint16_t v);
void pci_cfg_write32(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint32_t v);

/* Bus 0, every device and function, into the table, with a line each.
 * Once, from start_kernel on the boot CPU, after smp_start and before
 * the first thread is created. */
void pci_scan(void);

/* The first function on bus 0 with this vendor and device id, or NULL.
 * Valid after pci_scan; the entry is never written again. */
const struct pci_func *pci_find(uint16_t vendor, uint16_t device);

/* The emitted arithmetic (devices/pci/pci_cfg.c). */
uint64_t pci_cfg_addr(uint64_t bus, uint64_t dev, uint64_t fn, uint64_t off);
uint64_t pci_cfg_port(uint64_t off, uint64_t size);
uint64_t pci_bar_kind(uint64_t lo);
uint64_t pci_bar_base(uint64_t lo, uint64_t hi, uint64_t kind);
uint64_t pci_bar_size(uint64_t m, uint64_t kind);
