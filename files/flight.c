/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/flight.lean by `lake build flight_gen`. Do not
 * edit. The Lean files hold the three operations on a cell of a
 * message in flight, the proofs (flight_inv: flight_count,
 * freed_unnamed, cell_live, held_live, take_empties, park_fills,
 * park_refused, and flight_tso, the same under x86-TSO: the program
 * has no plain store) and the printer that produced this text.
 * file_put is files/vnode.c's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/unix.h"

struct file * flight_park(struct file **c, struct file *f);
struct file * flight_take(struct file **c);
void flight_drop(struct file **c);

struct file * flight_park(struct file **c, struct file *f)
{
    struct file *old;
    old = 0;
    (void)__atomic_compare_exchange_n(&*c, &old, f, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old;
}

struct file * flight_take(struct file **c)
{
    struct file *f;
    f = __atomic_exchange_n(&*c, 0, __ATOMIC_ACQ_REL);
    return f;
}

void flight_drop(struct file **c)
{
    struct file *g;
    g = __atomic_exchange_n(&*c, 0, __ATOMIC_ACQ_REL);
    if (g != 0) {
        file_put(g);
    }
}
