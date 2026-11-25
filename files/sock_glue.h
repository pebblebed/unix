/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel's socket layer over the network daemon (files/sock.c,
 * emitted from files/sock.lean; files/sock_glue.c, trusted;
 * doc/netsock.md, the wire; syscall/ABI.md): what the rest of the
 * kernel calls. The kernel holds no protocol: a socket is an id, a
 * word of readiness and requests to the daemon behind /dev/netsock. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "syscall/syscall.h"

struct file;

/* The misc major's open, for minor NETSOCK_DEV_MINOR (files/
 * netdev_glue.c owns the major's table entry): a connection and a
 * socket table, one open at a time (ERR(EBUSY)). */
uint64_t netsock_open(struct file *f);

/* socket(2). The family chooses the maker (sock_glue.c's table: one
 * line a family); AF_INET's sockets are the daemon's. The flags of
 * `type` (SOCK_NONBLOCK, SOCK_CLOEXEC) are taken here. */
uint64_t sys_socket(uint64_t domain, uint64_t type, uint64_t protocol);
/* connect(2): the address, SOCKADDR_IN_LEN bytes of it, is in the
 * thread's scratch area when `has` (the dispatcher's copy). */
uint64_t sys_connect(uint64_t fd, bool has, uint64_t addrlen);
uint64_t sys_connect_name(uint64_t fd, uint64_t n);

/* Whether f is a socket of this layer (fstat's S_IFSOCK). */
bool sock_file_is(struct file *f);
