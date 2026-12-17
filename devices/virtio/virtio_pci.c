/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted modern PCI transport for network and block devices.
 * See devices/virtio/INVARIANTS.md for the assumed register layout,
 * feature handshake and DMA contract. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/virtio/virtio.h"
#include "devices/virtio/virtq.h"
#include "memory_management/page_alloc/frame.h"
#include "devices/pci/pci.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/hal/page.h"
#include "concurrency/adaptive.h"
#include "vm/kva.h"
#include "vm/kva_region.h"
#include "devices/console/console.h"
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "concurrency/corelock_prims.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"

struct virtio_pci virtio_net_pci;

/* Pin the priority-zero worker and route its level line to the same
 * CPU. Publish the worker before the interrupt can arrive. */
uint64_t virtio_route(struct virtio_pci *v, unsigned vector, struct thread **worker,
                      const char *name, void (*entry)(void *))
{
    preempt_disable();
    *worker = thread_create_pinned(name, entry, NULL, 0);
    uint64_t cpu = cpu_id();
    ioapic_route_level(v->irq_line, vector, (uint32_t)this_ccb()->apic_id);
    preempt_enable();
    return cpu;
}

#define PCI_COMMAND_MASTER 0x4            /* bus mastering: the device may read and write memory */
#define PCI_COMMAND_INTX_OFF 0x400        /* interrupt disable */
#define VIRTIO_NO_VECTOR   0xFFFF

struct vcap {
    bool found;
    uint8_t bar;
    uint32_t offset, length;
    uint8_t at;                           /* the capability's offset in configuration space */
};

static const char *device_name(uint16_t id)
{
    return id == VIRTIO_BLK_MODERN ? "virtio-blk" : "virtio-net";
}

static bool refuse(const struct pci_func *f, const char *why)
{
    printk("%s: %02x:%02x.%x refused: %s\n", device_name(f->device), f->bus, f->dev, f->fn, why);
    return false;
}

bool virtio_pci_probe(struct virtio_pci *v, uint16_t device, unsigned queues,
                      uint32_t required, uint32_t optional, unsigned config_size)
{
    const struct pci_func *f = pci_find(VIRTIO_VENDOR, device);
    if (f == NULL && device == VIRTIO_NET_MODERN)
        f = pci_find(VIRTIO_VENDOR, VIRTIO_NET_TRANSITION);
    if (f == NULL) {
        printk("%s: no device\n", device_name(device));
        return false;
    }

    /* The first capability of each type (virtio 1.x, 4.1.4: the
     * driver uses the first it can). */
    struct vcap cap[5] = { { 0 } };
    for (unsigned i = 0; i < f->nvendor; i++) {
        uint8_t at = f->vendor_cap[i];
        uint8_t type = pci_cfg_read8(f->bus, f->dev, f->fn, (uint8_t)(at + VIRTIO_CAP_TYPE));
        if (type < VIRTIO_CFG_COMMON || type > VIRTIO_CFG_DEVICE || cap[type].found)
            continue;
        cap[type].found = true;
        cap[type].at = at;
        cap[type].bar = pci_cfg_read8(f->bus, f->dev, f->fn, (uint8_t)(at + VIRTIO_CAP_BAR));
        cap[type].offset = pci_cfg_read32(f->bus, f->dev, f->fn, (uint8_t)(at + VIRTIO_CAP_OFFSET));
        cap[type].length = pci_cfg_read32(f->bus, f->dev, f->fn, (uint8_t)(at + VIRTIO_CAP_LENGTH));
    }
    if (!cap[VIRTIO_CFG_COMMON].found)
        return refuse(f, "legacy-only (no common configuration capability)");
    if (!cap[VIRTIO_CFG_NOTIFY].found || !cap[VIRTIO_CFG_ISR].found || !cap[VIRTIO_CFG_DEVICE].found)
        return refuse(f, "a notify, ISR or device configuration capability is missing");

    /* One memory BAR holds all four, and each lies inside it. */
    uint8_t bar = cap[VIRTIO_CFG_COMMON].bar;
    if (bar >= 6 || (f->bar[bar].kind != PCI_BAR_MEM32 && f->bar[bar].kind != PCI_BAR_MEM64))
        return refuse(f, "the common configuration is not in a memory BAR");
    const struct pci_bar *b = &f->bar[bar];
    if (b->size == 0 || b->size > (uint64_t)VIRTIO_BAR_PAGES_MAX * PAGE_SIZE || (b->base & (PAGE_SIZE - 1)) != 0)
        return refuse(f, "the BAR is larger than VIRTIO_BAR_PAGES_MAX pages or not page aligned");
    for (unsigned t = VIRTIO_CFG_COMMON; t <= VIRTIO_CFG_DEVICE; t++) {
        if (cap[t].bar != bar)
            return refuse(f, "the structures are in more than one BAR");
        if ((uint64_t)cap[t].offset + cap[t].length > b->size)
            return refuse(f, "a structure runs past its BAR");
    }
    if (cap[VIRTIO_CFG_COMMON].length < VIRTIO_C_SIZE || cap[VIRTIO_CFG_ISR].length < 1 ||
        cap[VIRTIO_CFG_DEVICE].length < config_size)
        return refuse(f, "a structure is shorter than its fields");

    /* Memory decoding and bus mastering on; the BAR mapped uncached
     * in the kernel's area, as the I/O APIC's page is: not RAM, not a
     * frame of the allocator, mapped once and never unmapped. */
    uint16_t cmd = pci_cfg_read16(f->bus, f->dev, f->fn, PCI_COMMAND);
    pci_cfg_write16(f->bus, f->dev, f->fn, PCI_COMMAND, (uint16_t)(cmd | PCI_COMMAND_MEM | PCI_COMMAND_MASTER));
    uint64_t npages = (b->size + PAGE_SIZE - 1) / PAGE_SIZE;
    uintptr_t va = kva_alloc(npages);
    if (va == 0)
        return refuse(f, "no run in the kernel's area for the BAR");
    adaptive_acquire(&kva_lock);          /* mmu_kpte's callers serialise under it */
    for (uint64_t i = 0; i < npages; i++)
        pte_write(mmu_kpte(va + i * PAGE_SIZE),
                  (b->base + i * PAGE_SIZE) | PTE_P | PTE_RW | PTE_PCD | PTE_PWT | PTE_G | PTE_NX);
    adaptive_release(&kva_lock);
    v->dev = f->dev;
    v->fn = f->fn;
    v->irq_line = f->irq_line;
    v->common = (volatile uint8_t *)va + cap[VIRTIO_CFG_COMMON].offset;
    v->notify = (volatile uint8_t *)va + cap[VIRTIO_CFG_NOTIFY].offset;
    v->isr = (volatile uint8_t *)va + cap[VIRTIO_CFG_ISR].offset;
    v->devcfg = (volatile uint8_t *)va + cap[VIRTIO_CFG_DEVICE].offset;
    v->devcfg_len = cap[VIRTIO_CFG_DEVICE].length;
    v->notify_len = cap[VIRTIO_CFG_NOTIFY].length;
    v->notify_mul = pci_cfg_read32(f->bus, f->dev, f->fn,
                                   (uint8_t)(cap[VIRTIO_CFG_NOTIFY].at + VIRTIO_CAP_NOTIFY_MUL));

    /* Reset, and wait for the status to read zero (3.1.1, 4.1.4.3.2). */
    virtio_w8(v->common, VIRTIO_C_STATUS, 0);
    unsigned tries = 0;
    while (virtio_r8(v->common, VIRTIO_C_STATUS) != 0 && tries < VIRTIO_RESET_TRIES)
        tries++;
    if (tries == VIRTIO_RESET_TRIES)
        return refuse(f, "the status did not read zero after a reset");
    virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_ACKNOWLEDGE);
    virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_ACKNOWLEDGE | VIRTIO_S_DRIVER);

    /* Only VERSION_1 and the requested low-word features. */
    virtio_w32(v->common, VIRTIO_C_DFSELECT, 0);
    v->features_lo = virtio_r32(v->common, VIRTIO_C_DF);
    virtio_w32(v->common, VIRTIO_C_DFSELECT, 1);
    v->features_hi = virtio_r32(v->common, VIRTIO_C_DF);
    if (!(v->features_hi & VIRTIO_F_VERSION_1_HI)) {
        virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
        return refuse(f, "VERSION_1 is not offered");
    }
    if ((v->features_lo & required) != required) {
        virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
        return refuse(f, "missing required feature");
    }
    v->accepted_lo = required | (optional & v->features_lo);
    v->accepted_hi = VIRTIO_F_VERSION_1_HI;
    virtio_w32(v->common, VIRTIO_C_GFSELECT, 0);
    virtio_w32(v->common, VIRTIO_C_GF, v->accepted_lo);
    virtio_w32(v->common, VIRTIO_C_GFSELECT, 1);
    virtio_w32(v->common, VIRTIO_C_GF, v->accepted_hi);
    virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_ACKNOWLEDGE | VIRTIO_S_DRIVER | VIRTIO_S_FEATURES_OK);
    if (!(virtio_r8(v->common, VIRTIO_C_STATUS) & VIRTIO_S_FEATURES_OK)) {
        virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
        return refuse(f, "the device did not keep FEATURES_OK");
    }

    v->nqueues = virtio_r16(v->common, VIRTIO_C_NQUEUES);
    if (queues > 2 || v->nqueues < queues) {
        virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
        return refuse(f, "insufficient queues");
    }
    for (uint16_t q = 0; q < queues; q++) {
        virtio_w16(v->common, VIRTIO_C_QSELECT, q);
        v->qsize_max[q] = virtio_r16(v->common, VIRTIO_C_QSIZE);
    }
    /* INTx on: the command register's interrupt-disable bit clear;
     * MSI-X stays as the reset left it, disabled, so the device
     * signals by its INTx pin (virtio 1.x, 4.1.4.5). */
    cmd = pci_cfg_read16(f->bus, f->dev, f->fn, PCI_COMMAND);
    pci_cfg_write16(f->bus, f->dev, f->fn, PCI_COMMAND, (uint16_t)(cmd & ~PCI_COMMAND_INTX_OFF));
    v->present = true;
    printk("%s: %02x:%02x.%x modern, bar%u at %lx, features %08x.%08x accepted %08x.%08x, "
           "%u queues, sizes %u %u, notify multiplier %u\n",
           device_name(device), f->bus, f->dev, f->fn, bar, (uint64_t)va, v->features_hi, v->features_lo, v->accepted_hi,
           v->accepted_lo, v->nqueues, v->qsize_max[0], v->qsize_max[1], v->notify_mul);
    return true;
}

bool virtio_net_probe(void)
{
    struct virtio_pci *v = &virtio_net_pci;
    if (!virtio_pci_probe(v, VIRTIO_NET_MODERN, 2, VIRTIO_NET_F_MAC, 0, 6))
        return false;
    for (unsigned i = 0; i < 6; i++)
        v->mac[i] = virtio_r8(v->devcfg, i);
    printk("virtio-net: mac %02x:%02x:%02x:%02x:%02x:%02x\n", v->mac[0], v->mac[1], v->mac[2], v->mac[3],
           v->mac[4], v->mac[5]);
    return true;
}

/* The queues' sizes and areas given to the device, each enabled,
 * then DRIVER_OK (3.1.1, steps 7 and 8; 4.1.5.1.3). The queues are
 * as virtq_init left them, with or without buffers offered. */
bool virtio_net_start(struct virtq *rx, struct virtq *tx)
{
    return virtio_pci_start(&virtio_net_pci, rx, tx);
}

bool virtio_pci_start(struct virtio_pci *v, struct virtq *first, struct virtq *second)
{
    struct virtq *q[2] = { first, second };
    if (!v->present)
        return false;
    for (uint16_t i = 0; i < (second ? 2 : 1); i++) {
        if (v->qsize_max[i] < VIRTQ_N) {
            virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
            printk("virtio: queue %u holds %u entries, fewer than VIRTQ_N %d: refused\n", i, v->qsize_max[i],
                   VIRTQ_N);
            v->present = false;
            return false;
        }
        virtio_w16(v->common, VIRTIO_C_QSELECT, i);
        virtio_w16(v->common, VIRTIO_C_QSIZE, VIRTQ_N);
        virtio_w16(v->common, VIRTIO_C_QMSIX, VIRTIO_NO_VECTOR);
        virtio_w64(v->common, VIRTIO_C_QDESC, frame_phys(q[i]->area[0]));
        virtio_w64(v->common, VIRTIO_C_QDRIVER, frame_phys(q[i]->area[1]));
        virtio_w64(v->common, VIRTIO_C_QDEVICE, frame_phys(q[i]->area[2]));
        v->notify_off[i] = virtio_r16(v->common, VIRTIO_C_QNOTIFY);
        if ((uint64_t)v->notify_off[i] * v->notify_mul + 2 > v->notify_len) {
            virtio_w8(v->common, VIRTIO_C_STATUS, VIRTIO_S_FAILED);
            v->present = false;
            return false;
        }
        virtio_w16(v->common, VIRTIO_C_QENABLE, 1);
    }
    virtio_w8(v->common, VIRTIO_C_STATUS,
              VIRTIO_S_ACKNOWLEDGE | VIRTIO_S_DRIVER | VIRTIO_S_FEATURES_OK | VIRTIO_S_DRIVER_OK);
    uint8_t st = virtio_r8(v->common, VIRTIO_C_STATUS);
    if ((st & (VIRTIO_S_NEEDS_RESET | VIRTIO_S_FAILED)) || !(st & VIRTIO_S_DRIVER_OK)) {
        printk("virtio: the status reads %02x after DRIVER_OK: refused\n", st);
        v->present = false;
        return false;
    }
    return true;
}
