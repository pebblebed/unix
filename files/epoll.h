/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Epoll (files/epoll.c, emitted; files/epoll_alloc.c and
 * files/calls.c, trusted). */
#pragma once
#include <stdint.h>

struct file;
struct epoll;

/* The epoll of an open file made by sys_epoll_create1, NULL for any
 * other file. */
struct epoll *epoll_of(struct file *f);
