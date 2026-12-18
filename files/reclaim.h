/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

uint64_t reclaim_scan(uint64_t used);
uint64_t reclaim_isolate(uint64_t clean, uint64_t busy, uint64_t builders);
uint64_t reclaim_recheck(uint64_t same, uint64_t clean);
uint64_t reclaim_drop(uint64_t valid, uint64_t shared, uint64_t dropped);

struct fuse_node;
/* Empty, skipped or freed. Called with no locks held. */
enum reclaim_result { RECLAIM_EMPTY, RECLAIM_SKIP, RECLAIM_FREED };
enum reclaim_result initramfs_reclaim_one(void);
enum reclaim_result fuse_reclaim_one(struct fuse_node *source);
