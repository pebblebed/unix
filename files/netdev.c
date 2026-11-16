/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/netdev.lean by `lake build netdev_gen`. Do
 * not edit. The Lean files hold the frame descriptor's operations,
 * the proofs (netdev_inv and netdev_step: open_exclusive,
 * no_lost_wakeup_reader and _writer, owe_paid, send_len, and
 * netdev_tso, the same under x86-TSO: the program has no plain
 * store) and the printer that produced this text. The driver's calls
 * are devices/virtio/virtio_net.h's, the stage and the tests
 * files/netdev_prims.h's; files/netdev_glue.c makes the file, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/netdev_prims.h"
#include "syscall/syscall.h"

uint64_t netdev_open(void);
void netdev_release(void);
uint64_t netdev_take(uint64_t nb);
uint64_t netdev_send(const void *buf, uint64_t len, uint64_t nb);
uint64_t netdev_poll(void);

uint64_t netdev_open(void)
{
    uint64_t old;
    uint64_t r;
    old = 0;
    (void)__atomic_compare_exchange_n(&netdev_owner, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    if (old != 0) {
        r = ERR(EBUSY);
        return r;
    }
    r = 1;
    while (r != 0) {
        r = virtio_net_recv(netdev_sink, 0);
    }
    r = 0;
    return r;
}

void netdev_release(void)
{
    uint64_t r;
    r = 1;
    while (r != 0) {
        r = virtio_net_recv(netdev_sink, 0);
    }
    (void)__atomic_exchange_n(&netdev_owner, 0, __ATOMIC_ACQ_REL);
}

uint64_t netdev_take(uint64_t nb)
{
    uint64_t r;
    uint64_t sq;
    uint64_t ws;
    while (1) {
        r = virtio_net_recv(netdev_stage(), NET_FRAME_MAX);
        if (r != 0) {
            return r;
        }
        if (nb != 0) {
            return r;
        }
        sq = virtio_net_seq();
        r = virtio_net_recv(netdev_stage(), NET_FRAME_MAX);
        if (r != 0) {
            return r;
        }
        ws = virtio_net_wait(sq, 0);
        if (ws == SLEEPQ_INTR) {
            r = NETDEV_INTR;
            return r;
        }
    }
    return r;
}

uint64_t netdev_send(const void *buf, uint64_t len, uint64_t nb)
{
    uint64_t s;
    uint64_t sq;
    uint64_t ws;
    uint64_t r;
    if (len < NET_FRAME_MIN) {
        r = ERR(EINVAL);
        return r;
    }
    if (NET_FRAME_MAX < len) {
        r = ERR(EMSGSIZE);
        return r;
    }
    while (1) {
        s = (uint64_t)virtio_net_send(buf, len);
        if (s == NET_OK) {
            r = 0;
            return r;
        }
        if (nb != 0) {
            r = ERR(EAGAIN);
            return r;
        }
        sq = virtio_net_seq();
        s = (uint64_t)virtio_net_send(buf, len);
        if (s == NET_OK) {
            r = 0;
            return r;
        }
        ws = virtio_net_wait(sq, 0);
        if (ws == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            return r;
        }
    }
    return r;
}

uint64_t netdev_poll(void)
{
    uint64_t rd;
    uint64_t wr;
    uint64_t ev;
    ev = 0;
    rd = virtio_net_readable();
    if (rd != 0) {
        ev = ev + POLLIN;
    }
    wr = netdev_tx_room();
    if (wr != 0) {
        ev = ev + POLLOUT;
    }
    return ev;
}
