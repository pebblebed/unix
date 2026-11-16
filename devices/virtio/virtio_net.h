/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The virtio network device: Ethernet frames in and out
 * (devices/virtio/INVARIANTS.md, "The network device"; PLAN.md,
 * n1i). virtio_net.c is trusted C over the proved queue
 * (virtq.c). This header is what the frame descriptor (/dev/net0,
 * n1j) calls. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

#define NET_FRAME_MAX   1514    /* an Ethernet frame without its FCS: 14 + an MTU of 1500 */
#define NET_FRAME_MIN   14      /* its header */
#define NET_HDR         12      /* struct virtio_net_hdr with VERSION_1 (5.1.6) */
#define NET_RXQ_MAX     16      /* received frames kept for a reader; more are dropped and counted */

/* virtio_net_send's refusals. */
#define NET_OK          0
#define NET_NODEV       (-1)    /* no device */
#define NET_BADLEN      (-2)    /* not NET_FRAME_MIN..NET_FRAME_MAX bytes */
#define NET_FULL        (-3)    /* every transmit buffer is with the device: try again after a wait */

struct virtio_net_stats {
    uint64_t irqs;              /* entries of the stub */
    uint64_t rx_frames;         /* frames queued for a reader */
    uint64_t rx_dropped;        /* frames dropped because NET_RXQ_MAX were waiting */
    uint64_t rx_badlen;         /* used entries whose length is no frame's: dropped */
    uint64_t tx_frames;         /* frames offered to the device */
    uint64_t tx_done;           /* transmit buffers the device returned */
    uint64_t tx_full;           /* sends refused NET_FULL */
    uint64_t bad_used;          /* used entries naming no offered descriptor (VIRTQ_BAD) */
};

/* Bring the device up: the queues made, every receive buffer
 * offered, the interrupt routed to the calling CPU and its thread
 * created pinned there, DRIVER_OK. Thread context, once, after
 * virtio_net_probe and ioapic_init. Returns whether frames can now
 * be sent and received. */
bool virtio_net_init(void);
bool virtio_net_up(void);
void virtio_net_mac(uint8_t mac[6]);

/* Send one frame, len bytes from its destination address on (no
 * FCS): copied into a transmit buffer behind a zeroed virtio-net
 * header and offered to the device. Never waits: NET_FULL when every
 * transmit buffer is with the device (a wait on the sequence word,
 * below, ends when one comes back). Thread context, any CPU, no lock
 * held. The frame is the device's once NET_OK is returned; whether
 * it reaches a wire is the device's business. */
int virtio_net_send(const void *frame, uint64_t len);

/* Take one received frame: the oldest waiting, at most cap bytes of
 * it copied to buf, its whole length returned (so a result above cap
 * says the copy is cut); 0 when none waits. Never waits. Frames are
 * whole (NET_FRAME_MIN..NET_FRAME_MAX bytes, the virtio-net header
 * stripped), in the order the device returned them, each taken by
 * one caller. Thread context, any CPU, no lock held. */
uint64_t virtio_net_recv(void *buf, uint64_t cap);

/* Whether a frame waits; for a poll's scan. */
bool virtio_net_readable(void);

/* The wait a reader, a sender or a poller uses: read the sequence
 * word, test (virtio_net_recv, virtio_net_send, virtio_net_readable),
 * and if there was nothing sleep on it; the word counts up, and the
 * sleepers and every poll waiter (poll_notify) are woken, after each
 * frame queued and each transmit buffer returned, so a change
 * between the test and the sleep is seen. virtio_net_wait returns
 * sleepq_wait's result (scheduler/sleepq.h): woken, timed out after
 * ticks (0: no limit), SLEEPQ_AGAIN if the word had moved, or
 * interrupted by a signal. */
uint64_t virtio_net_seq(void);
uint64_t virtio_net_wait(uint64_t seq, uint64_t ticks);

void virtio_net_stats_read(struct virtio_net_stats *out);

/* The boot's judge: ARP exchanges with the user network's gateway,
 * and the overflow count. Prints its lines; panics on a wrong reply.
 * Thread context, after virtio_net_init returned true. */
void virtio_net_selftest(void);
