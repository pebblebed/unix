/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of the frame descriptor beside the emitted
 * files/netdev.c (files/netdev.lean names each by the text of its
 * call; the axiom lines are arch/x86_64/INVARIANTS.md's). The driver's
 * calls are devices/virtio/virtio_net.h's, with the contracts n1i
 * stated there; what the model assumes of each is its body in
 * netdev.lean:
 *
 * virtio_net_recv(buf, cap): one frame taken, oldest first, at most
 *   cap bytes of it copied to buf, its whole length returned
 *   (NET_FRAME_MIN..NET_FRAME_MAX), or 0 when none waits; atomic
 *   under the driver's lock (`recvBody`);
 * virtio_net_send(buf, len), len checked: NET_OK, the frame the
 *   device's, or NET_FULL when every transmit buffer is out
 *   (`sendBody`);
 * virtio_net_readable(), netdev_tx_room(): whether a frame waits,
 *   whether a transmit buffer may be free (a load each);
 * virtio_net_seq(), virtio_net_wait(sq, 0): the sequence word, and the
 *   sleep until it is no longer sq or a signal (`waitBody`); the driver
 *   counts it up, wakes its sleepers and notifies poll after each
 *   frame queued and each transmit buffer returned, the queue's change
 *   first. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "devices/virtio/virtio_net.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "syscall/syscall.h"

#define NETDEV_INTR UINT64_MAX              /* netdev_take: a signal ended the sleep; no length is this */

/* The values files/netdev.lean reads. */
_Static_assert(NET_FRAME_MIN == 14 && NET_FRAME_MAX == 1514, "netdev.lean's frameMin, frameMax");
_Static_assert(NET_OK == 0 && (uint64_t)NET_FULL == 18446744073709551613u, "netdev.lean's netOK, netFULL");
_Static_assert(NETDEV_INTR == 18446744073709551615u, "netdev.lean's ndIntr");
_Static_assert(SLEEPQ_WOKEN == 1 && SLEEPQ_INTR == 3, "netdev.lean's sqWOKEN, sqINTR");

/* The open count: 0, or 1 while one open file holds the device. */
extern uint64_t netdev_owner;

/* The calling thread's stage, NET_FRAME_MAX bytes: where a read's
 * frame is taken to (files/netdev_glue.c). */
uint8_t *netdev_stage(void);
/* A frame dropped needs no bytes: recv's copy of 0 bytes goes here. */
extern uint8_t netdev_sink[1];
/* Whether a transmit buffer may be free: fewer frames offered than
 * returned plus VIRTQ_N, by the driver's counts. It may say yes when
 * none is (the send then refuses, and the caller waits on the word);
 * it says no only while every buffer is out, and the return of one
 * counts the word up after it is counted here. */
uint64_t netdev_tx_room(void);

/* The emitted operations (netdev.c). */
uint64_t netdev_open(void);
void netdev_release(void);
uint64_t netdev_take(uint64_t nb);
uint64_t netdev_send(const void *buf, uint64_t len, uint64_t nb);
uint64_t netdev_poll(void);
