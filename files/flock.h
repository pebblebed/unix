/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

struct fdtable;
struct file;

/* The caller holds f. Input and output are in thread scratch. */
uint64_t posix_lock(struct fdtable *t, uint64_t fd, struct file *f, uint64_t cmd);
void flock_release(struct file *f);
