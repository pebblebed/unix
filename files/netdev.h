/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The frame descriptor /dev/net0 (files/netdev.c, emitted;
 * files/netdev_glue.c, trusted; syscall/ABI.md): a character device
 * whose descriptor carries whole Ethernet frames, one a read and one
 * a write, over the virtio network device (devices/virtio). */
#pragma once
#include <stdint.h>

#define NETDEV_MAJOR  10                /* Linux's misc major, where /dev/net/tun is; minor 0 */

/* The ioctls, in this kernel's private range: Linux's
 * SIOCDEVPRIVATE..SIOCDEVPRIVATE + 15 (0x89f0..0x89ff), which Linux
 * gives a device's own socket requests and never a character
 * device's. */
#define NETDEV_GETMAC 0x89f0            /* the MAC address: 6 bytes at arg */
#define NETDEV_GETMTU 0x89f1            /* the MTU, 1500: a 4-byte int at arg */
#define NETDEV_GETTXCOUNT 0x89f2        /* the frames offered to the device since boot: 8 bytes at arg */

void netdev_init(void);
uint64_t netdev_ioctl_len(uint64_t req);
