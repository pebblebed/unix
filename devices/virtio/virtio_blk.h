/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>
#include <stdbool.h>

struct virtio_pci;
extern struct virtio_pci virtio_blk_pci;

void virtio_blk_probe(void);
void virtio_blk_init(void);
void virtio_blk_wake(void *unused);
bool virtio_blk_up(void);
bool virtio_blk_readonly(void);
uint64_t virtio_blk_size(void);
uint32_t virtio_blk_sector(void);
bool virtio_blk_flush(void);
/* One kernel chunk within capacity. */
bool virtio_blk_io(uint64_t off, void *buf, uint64_t len, bool write);
