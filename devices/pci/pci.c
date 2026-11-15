/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: PCI configuration space by ports 0xCF8 (address) and
 * 0xCFC (data), mechanism 1, and the scan of bus 0
 * (arch/x86_64/INVARIANTS.md, "devices/pci/pci.c";
 * devices/pci/INVARIANTS.md). The address word and the data port of
 * an access are pci_cfg_addr and pci_cfg_port, a BAR's kind, base and
 * size pci_bar_kind, pci_bar_base and pci_bar_size
 * (devices/pci/pci_cfg.c, emitted from pci.lean, proved); this file
 * is the port traffic around them, the lock that keeps an address
 * write and its data access together, the table and the boot lines.
 * Nothing is done with a device: no driver, no interrupt enabled, the
 * command register written back as read but for its decoding bits,
 * which are clear during a BAR's probe. Bridges are listed and not
 * followed: only bus 0 is scanned. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/pci/pci.h"
#include "devices/pci/pci_prims.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "concurrency/corelock.h"
#include "devices/console/console.h"

/* The configuration lock: the address port and the data port are a
 * pair, so an address write and the access it selects are one section.
 * A leaf (concurrency/LOCKORDER, pcicfg): nothing is taken under it. */
struct corelock pci_cfg_lock = CORELOCK_INIT;

static struct pci_func pci_table[PCI_FUNCS_MAX];
static unsigned pci_nfuncs;

static void cfg_select(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off)
{
    outl(PCI_CFG_ADDRESS, (uint32_t)pci_cfg_addr(bus, dev, fn, off));
}

uint8_t pci_cfg_read8(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    uint8_t v = inb((uint16_t)pci_cfg_port(off, 1));
    corelock_release(&pci_cfg_lock);
    return v;
}

uint16_t pci_cfg_read16(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    uint16_t v = inw((uint16_t)pci_cfg_port(off, 2));
    corelock_release(&pci_cfg_lock);
    return v;
}

uint32_t pci_cfg_read32(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    uint32_t v = inl((uint16_t)pci_cfg_port(off, 4));
    corelock_release(&pci_cfg_lock);
    return v;
}

void pci_cfg_write8(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint8_t v)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    outb((uint16_t)pci_cfg_port(off, 1), v);
    corelock_release(&pci_cfg_lock);
}

void pci_cfg_write16(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint16_t v)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    outw((uint16_t)pci_cfg_port(off, 2), v);
    corelock_release(&pci_cfg_lock);
}

void pci_cfg_write32(uint8_t bus, uint8_t dev, uint8_t fn, uint8_t off, uint32_t v)
{
    corelock_acquire(&pci_cfg_lock);
    cfg_select(bus, dev, fn, off);
    outl((uint16_t)pci_cfg_port(off, 4), v);
    corelock_release(&pci_cfg_lock);
}

/* A BAR's value and what it reads back after ones are written to it,
 * the value restored. The caller has the function's decoding off. */
static uint32_t bar_probe(struct pci_func *f, uint8_t off, uint32_t *orig)
{
    *orig = pci_cfg_read32(f->bus, f->dev, f->fn, off);
    pci_cfg_write32(f->bus, f->dev, f->fn, off, 0xFFFFFFFFu);
    uint32_t m = pci_cfg_read32(f->bus, f->dev, f->fn, off);
    pci_cfg_write32(f->bus, f->dev, f->fn, off, *orig);
    return m;
}

/* The function's BARs, sized with I/O and memory decoding off around
 * the probes (a BAR holding all ones would otherwise decode wherever
 * that lands) and the command register restored after. */
static void scan_bars(struct pci_func *f, unsigned nbars)
{
    for (unsigned i = 0; i < 6; i++)
        f->bar[i] = (struct pci_bar){ 0, 0, PCI_BAR_NONE };
    if (nbars == 0)
        return;
    uint16_t cmd = pci_cfg_read16(f->bus, f->dev, f->fn, PCI_COMMAND);
    pci_cfg_write16(f->bus, f->dev, f->fn, PCI_COMMAND,
                    (uint16_t)(cmd & ~(PCI_COMMAND_IO | PCI_COMMAND_MEM)));
    for (unsigned i = 0; i < nbars; i++) {
        uint8_t off = (uint8_t)(PCI_BAR0 + 4 * i);
        uint32_t lo, hi = 0;
        uint32_t mlo = bar_probe(f, off, &lo);
        uint64_t kind = pci_bar_kind(lo);
        uint64_t m = mlo, base;
        bool pair = kind == PCI_BAR_MEM64 && i + 1 < nbars;
        if (pair) {
            uint32_t mhi = bar_probe(f, (uint8_t)(off + 4), &hi);
            /* The pair's readback, high word above: the same
             * arithmetic as the pair's base. */
            m = pci_bar_base(mlo, mhi, PCI_BAR_MEM64);
        } else if (kind == PCI_BAR_MEM64) {
            kind = PCI_BAR_RESERVED;      /* a 64-bit BAR in the last slot: malformed */
        }
        base = pci_bar_base(lo, hi, kind);
        uint64_t size = pci_bar_size(m, kind);
        if (size == 0)
            kind = PCI_BAR_NONE;          /* not implemented */
        f->bar[i] = (struct pci_bar){ size ? base : 0, size, (uint8_t)kind };
        if (pair)
            i++;                          /* its high word; the slot stays PCI_BAR_NONE */
    }
    pci_cfg_write16(f->bus, f->dev, f->fn, PCI_COMMAND, cmd);
}

/* The capability list (status bit 4; the pointer at 0x34, each entry's
 * id and next), at most PCI_CAPS_MAX entries. An entry's pointer has
 * its low two bits reserved, and a pointer below 0x40 (into the
 * header) ends the list. */
static void scan_caps(struct pci_func *f)
{
    f->msi = f->msix = f->nvendor = 0;
    f->caps_cut = false;
    if (!(pci_cfg_read16(f->bus, f->dev, f->fn, PCI_STATUS) & PCI_STATUS_CAPS))
        return;
    if ((f->header & 0x7F) > 1)
        return;                           /* CardBus keeps its pointer elsewhere; not read */
    uint8_t p = pci_cfg_read8(f->bus, f->dev, f->fn, PCI_CAP_PTR) & 0xFC;
    unsigned n = 0;
    for (; p >= 0x40 && n < PCI_CAPS_MAX; n++) {
        uint8_t id = pci_cfg_read8(f->bus, f->dev, f->fn, p);
        uint8_t next = pci_cfg_read8(f->bus, f->dev, f->fn, (uint8_t)(p + 1)) & 0xFC;
        if (id == PCI_CAP_MSI && f->msi == 0)
            f->msi = p;
        else if (id == PCI_CAP_MSIX && f->msix == 0)
            f->msix = p;
        else if (id == PCI_CAP_VENDOR && f->nvendor < PCI_VCAPS_MAX)
            f->vendor_cap[f->nvendor++] = p;
        p = next;
    }
    f->caps_cut = p >= 0x40;
}

/* The boot line, built whole and printed by one printk, so it reaches
 * the console in one write. */
struct line {
    char buf[320];
    unsigned n;
};

static void put_c(struct line *l, char c)
{
    if (l->n + 1 < sizeof l->buf)
        l->buf[l->n++] = c;
}

static void put_s(struct line *l, const char *s)
{
    while (*s)
        put_c(l, *s++);
}

static void put_x(struct line *l, uint64_t v, unsigned width)
{
    char d[16];
    unsigned k = 0;
    do {
        d[k++] = "0123456789abcdef"[v % 16];
        v /= 16;
    } while (v != 0 && k < sizeof d);
    while (k < width) {
        put_c(l, '0');
        width--;
    }
    while (k > 0)
        put_c(l, d[--k]);
}

static void put_u(struct line *l, uint64_t v)
{
    char d[20];
    unsigned k = 0;
    do {
        d[k++] = (char)('0' + v % 10);
        v /= 10;
    } while (v != 0 && k < sizeof d);
    while (k > 0)
        put_c(l, d[--k]);
}

static const char *const bar_name[] = {
    [PCI_BAR_MEM32] = "mem32", [PCI_BAR_IO] = "io", [PCI_BAR_MEM64] = "mem64",
    [PCI_BAR_RESERVED] = "reserved",
};

/* pci: BB:DD.F VVVV:DDDD class CC.SS header HH irq N pin P
 *      [barI KIND BASE/SIZE]... [msi O] [msix O] [vendor O...]
 *      [bridge to bus N, not followed] */
static void report(const struct pci_func *f, uint8_t secondary)
{
    struct line l = { .n = 0 };
    put_s(&l, "pci: ");
    put_x(&l, f->bus, 2);
    put_c(&l, ':');
    put_x(&l, f->dev, 2);
    put_c(&l, '.');
    put_x(&l, f->fn, 1);
    put_c(&l, ' ');
    put_x(&l, f->vendor, 4);
    put_c(&l, ':');
    put_x(&l, f->device, 4);
    put_s(&l, " class ");
    put_x(&l, f->class, 2);
    put_c(&l, '.');
    put_x(&l, f->subclass, 2);
    put_s(&l, " header ");
    put_x(&l, f->header, 2);
    put_s(&l, " irq ");
    put_u(&l, f->irq_line);
    put_s(&l, " pin ");
    put_u(&l, f->irq_pin);
    for (unsigned i = 0; i < 6; i++) {
        const struct pci_bar *b = &f->bar[i];
        if (b->kind == PCI_BAR_NONE)
            continue;
        put_s(&l, " bar");
        put_u(&l, i);
        put_c(&l, ' ');
        put_s(&l, bar_name[b->kind]);
        put_c(&l, ' ');
        put_x(&l, b->base, 1);
        put_c(&l, '/');
        put_x(&l, b->size, 1);
    }
    if (f->msi) {
        put_s(&l, " msi ");
        put_x(&l, f->msi, 2);
    }
    if (f->msix) {
        put_s(&l, " msix ");
        put_x(&l, f->msix, 2);
    }
    if (f->nvendor) {
        put_s(&l, " vendor");
        for (unsigned i = 0; i < f->nvendor; i++) {
            put_c(&l, ' ');
            put_x(&l, f->vendor_cap[i], 2);
        }
    }
    if (f->caps_cut)
        put_s(&l, " caps cut");
    if ((f->header & 0x7F) == 1) {
        put_s(&l, " bridge to bus ");
        put_u(&l, secondary);
        put_s(&l, ", not followed");
    } else if ((f->header & 0x7F) == 2) {
        put_s(&l, " cardbus bridge, not followed");
    }
    l.buf[l.n] = '\0';
    printk("%s\n", l.buf);
}

static void scan_func(uint8_t dev, uint8_t fn)
{
    uint16_t vendor = pci_cfg_read16(0, dev, fn, PCI_VENDOR);
    if (vendor == 0xFFFF)
        return;
    if (pci_nfuncs == PCI_FUNCS_MAX) {
        printk("pci: 00:%02x.%x %04x: table full (PCI_FUNCS_MAX %d), not recorded\n", dev, fn,
               vendor, PCI_FUNCS_MAX);
        return;
    }
    struct pci_func *f = &pci_table[pci_nfuncs++];
    f->bus = 0;
    f->dev = dev;
    f->fn = fn;
    f->vendor = vendor;
    f->device = pci_cfg_read16(0, dev, fn, PCI_DEVICE);
    f->progif = pci_cfg_read8(0, dev, fn, PCI_PROGIF);
    f->subclass = pci_cfg_read8(0, dev, fn, PCI_SUBCLASS);
    f->class = pci_cfg_read8(0, dev, fn, PCI_CLASS);
    f->header = pci_cfg_read8(0, dev, fn, PCI_HEADER);
    f->irq_line = pci_cfg_read8(0, dev, fn, PCI_IRQ_LINE);
    f->irq_pin = pci_cfg_read8(0, dev, fn, PCI_IRQ_PIN);
    unsigned type = f->header & 0x7F;
    scan_bars(f, type == 0 ? 6 : type == 1 ? 2 : 0);
    scan_caps(f);
    uint8_t secondary = type == 1 ? pci_cfg_read8(0, dev, fn, PCI_SECONDARY_BUS) : 0;
    report(f, secondary);
}

void pci_scan(void)
{
    for (uint8_t dev = 0; dev < 32; dev++) {
        if (pci_cfg_read16(0, dev, 0, PCI_VENDOR) == 0xFFFF)
            continue;
        uint8_t header = pci_cfg_read8(0, dev, 0, PCI_HEADER);
        uint8_t nfn = (header & PCI_HEADER_MULTI) ? 8 : 1;
        for (uint8_t fn = 0; fn < nfn; fn++)
            scan_func(dev, fn);
    }
    printk("pci: bus 0 scanned, %u functions\n", pci_nfuncs);
}

const struct pci_func *pci_find(uint16_t vendor, uint16_t device)
{
    for (unsigned i = 0; i < pci_nfuncs; i++)
        if (pci_table[i].vendor == vendor && pci_table[i].device == device)
            return &pci_table[i];
    return NULL;
}
