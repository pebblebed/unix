/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The virtio modern PCI transport for network and block devices
 * (devices/virtio/INVARIANTS.md; PLAN.md, n1i). The registers'
 * layout and the device's side of every exchange are trusted, an
 * axiom line in arch/x86_64/INVARIANTS.md ("devices/virtio/"); each
 * fact relied on is quoted as an assumption in
 * devices/virtio/INVARIANTS.md. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

#define VIRTIO_VENDOR          0x1af4
#define VIRTIO_BLK_MODERN      0x1042
#define VIRTIO_NET_MODERN      0x1041     /* 0x1040 + device id 1 */
#define VIRTIO_NET_TRANSITION  0x1000     /* transitional: both interfaces */

/* A virtio vendor capability (struct virtio_pci_cap), offsets in
 * configuration space from the capability. */
#define VIRTIO_CAP_TYPE        3          /* u8 cfg_type */
#define VIRTIO_CAP_BAR         4          /* u8 bar */
#define VIRTIO_CAP_OFFSET      8          /* le32 offset in the BAR */
#define VIRTIO_CAP_LENGTH      12         /* le32 length */
#define VIRTIO_CAP_NOTIFY_MUL  16         /* le32 notify_off_multiplier (notify only) */
#define VIRTIO_CFG_COMMON      1
#define VIRTIO_CFG_NOTIFY      2
#define VIRTIO_CFG_ISR         3
#define VIRTIO_CFG_DEVICE      4

/* The common configuration structure (struct virtio_pci_common_cfg). */
#define VIRTIO_C_DFSELECT      0x00       /* le32 device_feature_select */
#define VIRTIO_C_DF            0x04       /* le32 device_feature */
#define VIRTIO_C_GFSELECT      0x08       /* le32 driver_feature_select */
#define VIRTIO_C_GF            0x0C       /* le32 driver_feature */
#define VIRTIO_C_MSIX          0x10       /* le16 msix_config */
#define VIRTIO_C_NQUEUES       0x12       /* le16 num_queues */
#define VIRTIO_C_STATUS        0x14       /* u8 device_status */
#define VIRTIO_C_GENERATION    0x15       /* u8 config_generation */
#define VIRTIO_C_QSELECT       0x16       /* le16 queue_select */
#define VIRTIO_C_QSIZE         0x18       /* le16 queue_size */
#define VIRTIO_C_QMSIX         0x1A       /* le16 queue_msix_vector */
#define VIRTIO_C_QENABLE       0x1C       /* le16 queue_enable */
#define VIRTIO_C_QNOTIFY       0x1E       /* le16 queue_notify_off */
#define VIRTIO_C_QDESC         0x20       /* le64 queue_desc */
#define VIRTIO_C_QDRIVER       0x28       /* le64 queue_driver: the available ring */
#define VIRTIO_C_QDEVICE       0x30       /* le64 queue_device: the used ring */
#define VIRTIO_C_SIZE          0x38

#define VIRTIO_S_ACKNOWLEDGE   0x01
#define VIRTIO_S_DRIVER        0x02
#define VIRTIO_S_DRIVER_OK     0x04
#define VIRTIO_S_FEATURES_OK   0x08
#define VIRTIO_S_NEEDS_RESET   0x40
#define VIRTIO_S_FAILED        0x80

/* Feature bits: the low word (select 0) and the high word (select 1). */
#define VIRTIO_NET_F_MAC       (1u << 5)  /* the device has a MAC address */
#define VIRTIO_F_VERSION_1_HI  (1u << 0)  /* bit 32 */

#define VIRTIO_ISR_QUEUE       0x01
#define VIRTIO_ISR_CONFIG      0x02

#define VIRTIO_NET_RXQ         0
#define VIRTIO_NET_TXQ         1

/* What this kernel will map of a device's BAR, and how often it reads
 * the status register for a reset to finish. */
#define VIRTIO_BAR_PAGES_MAX   16
#define VIRTIO_RESET_TRIES     1000

/* Per-device transport state, set up once on the boot thread. */
struct virtio_pci {
    bool present;                         /* probed and accepted */
    uint8_t dev, fn;                      /* on bus 0 */
    uint8_t irq_line;                     /* as the firmware left it */
    volatile uint8_t *common;             /* the four structures, mapped */
    volatile uint8_t *notify;
    volatile uint8_t *isr;
    volatile uint8_t *devcfg;
    uint32_t notify_mul, notify_len;
    uint32_t devcfg_len;
    uint32_t features_lo, features_hi;    /* offered */
    uint32_t accepted_lo, accepted_hi;    /* written back */
    uint16_t nqueues;
    uint16_t qsize_max[2];                /* queue sizes before configuration */
    uint16_t notify_off[2];               /* each queue's queue_notify_off */
    uint8_t mac[6];
};

extern struct virtio_pci virtio_net_pci;
struct virtq;
struct thread;
uint64_t virtio_route(struct virtio_pci *v, unsigned vector, struct thread **worker,
                      const char *name, void (*entry)(void *));
bool virtio_pci_probe(struct virtio_pci *v, uint16_t device, unsigned queues,
                      uint32_t required, uint32_t optional, unsigned config_size);
bool virtio_pci_start(struct virtio_pci *v, struct virtq *first, struct virtq *second);

/* Find the network device, map its structures, reset it, and take it
 * to FEATURES_OK with VERSION_1 and MAC accepted and nothing else;
 * a line says what was found, or why it was refused. Thread context
 * (it takes kva_lock), once, after pci_scan. Returns whether a
 * device is present and accepted. */
bool virtio_net_probe(void);

/* Give the device the two queues (their sizes, VIRTQ_N, and their
 * three areas' addresses), enable them and set DRIVER_OK. After
 * virtio_net_probe returned true; once. */
bool virtio_net_start(struct virtq *rx, struct virtq *tx);

/* The registers, by width (x86 is little-endian, as the structures
 * are). */
static inline uint8_t virtio_r8(volatile uint8_t *base, uint32_t off)
{
    return *(volatile uint8_t *)(base + off);
}
static inline uint16_t virtio_r16(volatile uint8_t *base, uint32_t off)
{
    return *(volatile uint16_t *)(base + off);
}
static inline uint32_t virtio_r32(volatile uint8_t *base, uint32_t off)
{
    return *(volatile uint32_t *)(base + off);
}
static inline void virtio_w8(volatile uint8_t *base, uint32_t off, uint8_t v)
{
    *(volatile uint8_t *)(base + off) = v;
}
static inline void virtio_w16(volatile uint8_t *base, uint32_t off, uint16_t v)
{
    *(volatile uint16_t *)(base + off) = v;
}
static inline void virtio_w32(volatile uint8_t *base, uint32_t off, uint32_t v)
{
    *(volatile uint32_t *)(base + off) = v;
}
/* A 64-bit field is written as two 32-bit halves, low first (virtio
 * 1.x, 4.1.3.1). */
static inline void virtio_w64(volatile uint8_t *base, uint32_t off, uint64_t v)
{
    virtio_w32(base, off, (uint32_t)v);
    virtio_w32(base, off + 4, (uint32_t)(v >> 32));
}

/* A queue has new available buffers: the queue's index written to
 * its notify address (4.1.4.4, 4.1.5.2). One store; any context. */
static inline void virtio_notify(struct virtio_pci *v, unsigned q)
{
    virtio_w16(v->notify, (uint32_t)v->notify_off[q] * v->notify_mul, (uint16_t)q);
}

static inline void virtio_net_notify(unsigned q)
{
    virtio_notify(&virtio_net_pci, q);
}

/* The ISR status: bit 0 a queue's interrupt, bit 1 a configuration
 * change. Reading it clears it and lowers the INTx line (4.1.4.5).
 * One load; the stub's. */
static inline uint8_t virtio_net_isr_read(void)
{
    return virtio_r8(virtio_net_pci.isr, 0);
}
