/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Proved-boundary mremap(2) argument validation, transition planning,
 * and reverse-map/file-offset helpers, emitted from proc/mremap.lean
 * (proc/mremap.c). */
#pragma once
#include <stdint.h>

#define MREMAP_ACT_ERR_EFAULT   0
#define MREMAP_ACT_ERR_EINVAL   1
#define MREMAP_ACT_ERR_ENOMEM   2
#define MREMAP_ACT_NOOP         3
#define MREMAP_ACT_SHRINK       4
#define MREMAP_ACT_GROW_INPLACE 5
#define MREMAP_ACT_MOVE_AUTO    6
#define MREMAP_ACT_MOVE_FIXED   7

/* Largest size that rounds up to a page multiple without uint64_t wrap. */
#define MREMAP_SIZE_MAX     (~(uint64_t)(PAGE_SIZE - 1))
/* Maximum file mapping end offset (2^63, matching sys_mmap). */
#define MREMAP_FILE_OFF_MAX (UINT64_C(1) << 63)

uint64_t mremap_validate(uint64_t old_addr, uint64_t old_size, uint64_t new_size,
                         uint64_t flags, uint64_t new_addr);
uint64_t mremap_plan(uint64_t old_addr, uint64_t old_len, uint64_t new_len,
                     uint64_t flags, uint64_t vma_found, uint64_t vma_va,
                     uint64_t vma_end, uint64_t vma_shared, uint64_t vma_file,
                     uint64_t vma_off, uint64_t gap_free, uint64_t fixed_ok);
uint64_t mremap_rmap_inherit(uint64_t is_file, uint64_t move_len);
uint64_t mremap_new_file_off(uint64_t is_file, uint64_t vma_off,
                             uint64_t old_addr, uint64_t vma_va);
