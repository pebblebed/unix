/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted hal/uaccess_wrap.c
 * (hal/uaccess_wrap.lean names each by the text of its call), all in
 * hal/user.c. uaccess_enter: preemption off and the calling thread's
 * space installed on this CPU, for the length of a raw copy.
 * uaccess_leave_retry: preemption on again, and 1 if a copy that
 * faulted may be tried again: the thread has a space and its caller
 * did not have preemption off already.
 * uaccess_fault_in(dst, n): thread context, preemption on; asks vm
 * to make every page of [dst, dst + n) the thread's own
 * (vm/space.h, space_fault_in); 1 if every page is writable after.
 * uaccess_fault_in_read(src, n): the same for a read; asks vm to
 * give every page of [src, src + n) what a read fault would (an
 * untouched page the zero frame); 1 if every page is readable
 * after. The raw routines are hal/uaccess_site.S's, emitted. */
#pragma once
#include <stdint.h>

#define UACCESS_COW_TRIES 4
#define UACCESS_PREFAULT_RETRIES 2

struct copy_attempt {
    uint64_t addr, len, cookie;
    _Bool retry;
};
uint64_t uaccess_file_leave(const void *p, uint64_t n, uint64_t left);
uint64_t uaccess_retry_in(const void *p, uint64_t n);
uint64_t uaccess_retry_out(void *p, uint64_t n);

void uaccess_enter(void);
uint64_t uaccess_leave_retry(void);
uint64_t uaccess_fault_in(void *dst, uint64_t n);
uint64_t uaccess_fault_in_read(const void *src, uint64_t n);

uint64_t uaccess_copy_in_raw(void *dst, const void *src, uint64_t n);
uint64_t uaccess_copy_out_raw(void *dst, const void *src, uint64_t n);
