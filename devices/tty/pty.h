/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>
struct file;
#define PTY_MAX 64
#define PTY_MAJOR 136
uint64_t pty_generation(uint64_t index);
uint64_t pty_owner(uint64_t index);
uint64_t pty_open_master(struct file *f);
uint64_t pty_open_current(struct file *f);
void pty_init(void);
