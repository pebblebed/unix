/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pollscan.lean by `lake build pollscan_gen`. Do
 * not edit. The Lean file holds one scan of poll's pollfds, read from
 * the caller's memory a pollfd at a time, the proof that every copy
 * lies inside the range the dispatcher checked and that a scan makes
 * at most nfds passes, and the printer that produced this text. The
 * primitives are files/pollscan_prims.h (files/calls.c) and the
 * scratch copies (syscall/ucopy.c); sys_poll and sys_ppoll call this
 * with the dispatcher's checked range.
 */
#include <stdint.h>
#include "files/pollscan_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t poll_scan_user(uint64_t p, uint64_t nfds);

uint64_t poll_scan_user(uint64_t p, uint64_t nfds)
{
    uint64_t left;
    uint64_t r;
    uint64_t i;
    uint64_t ready;
    uint64_t more;
    uint64_t ret;
    uint64_t q;
    i = 0;
    ready = 0;
    more = 1;
    ret = 0;
    while (i < nfds && more == 1) {
        q = p + POLLFD_LEN * i;
        left = copy_in_scratch(q, POLLFD_LEN);
        if (left != 0) {
            more = 0;
            ret = ERR(EFAULT);
        } else {
            r = poll_one();
            ready = ready + r;
            left = copy_out_scratch(q + POLLFD_REVENTS, POLLFD_REVENTS_LEN);
            if (left != 0) {
                more = 0;
                ret = ERR(EFAULT);
            } else {
                i = i + 1;
            }
        }
    }
    if (ret == 0) {
        ret = ready;
    }
    return ret;
}
