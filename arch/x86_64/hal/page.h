/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Page sizes on x86_64: the architecture's binding of arch/INVARIANTS.md
 * "Pages" (arch/x86_64/INVARIANTS.md, "Constants"). Three numbers fix
 * every size: the base page's shift, the index bits per level of the
 * walk, and the levels at which a leaf may sit. Everything outside
 * arch/ works in units of PAGE_SIZE and never writes 4096; the frame
 * allocator's unit (memory_management/page_alloc/frame.h) is one base
 * page. Included from assembly too (boot.S, trampoline.S). */
#pragma once

#define PAGE_SHIFT     12                  /* the base page: 4 KB */
#define PT_INDEX_BITS  9                   /* entries per table: 512 */
#define PT_LEVELS      4                   /* the walk's depth (no 5-level paging) */
#define PAGE_LEAF_LEVELS 3                 /* a leaf may sit at levels 0, 1, 2 */

/* The shift of a leaf at level l of the walk: 12, 21, 30. */
#define PAGE_LEVEL_SHIFT(l) (PAGE_SHIFT + PT_INDEX_BITS * (l))

#define LARGE_SHIFT    PAGE_LEVEL_SHIFT(1)  /* 2 MB: the kernel's own windows */
#define HUGE_SHIFT     PAGE_LEVEL_SHIFT(2)  /* 1 GB: mapped nowhere yet; CPUID.80000001H:EDX[26] */

#ifdef __ASSEMBLER__
#define PAGE_SIZE      (1 << PAGE_SHIFT)
#define LARGE_SIZE     (1 << LARGE_SHIFT)
#else
#include <stdint.h>
#define PAGE_SIZE      (UINT64_C(1) << PAGE_SHIFT)
#define LARGE_SIZE     (UINT64_C(1) << LARGE_SHIFT)
#define HUGE_SIZE      (UINT64_C(1) << HUGE_SHIFT)
#define PT_ENTRIES     (1u << PT_INDEX_BITS)
#endif
