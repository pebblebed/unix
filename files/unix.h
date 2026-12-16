/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Local sockets, AF_UNIX (files/unix_glue.c, trusted; files/flight.c,
 * emitted; files/INVARIANTS.md, "file_ops", local socket; PLAN.md,
 * n2f; doc/sock-survey.md). A pair made by socketpair: two open
 * files, each direction carried by a pipe of files/pipe.c, a
 * message's passed files held in cells of files/flight.c. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "files/vfs.h"

/* The bounds. A direction of a stream pair holds at most PIPE_SIZE
 * bytes and UNIX_QUEUE_MAX control records; a direction of a
 * datagram or seqpacket pair UNIX_QUEUE_MAX messages of at most
 * UNIX_MSG_MAX bytes; a message carries at most SCM_MAX_FD files
 * (the reference kernel's number). */
#define UNIX_MSG_MAX   RECORD_SCRATCH
#define UNIX_QUEUE_MAX 512
#define SCM_MAX_FD     253

/* Names (PLAN.md, n2f.3): at most UNIX_NAMES_MAX local sockets are
 * bound at once (a bind beyond them answers ENOMEM), and a listener
 * holds at most UNIX_BACKLOG_MAX connections waiting to be accepted
 * (its backlog and one, cut to this). The values are
 * files/unixname.lean's NR and NB. A name is at most UNIX_PATH_MAX
 * bytes of input, plus a terminator for a filesystem path. */
#define UNIX_NAMES_MAX   64
#define UNIX_BACKLOG_MAX 32
#define UNIX_PATH_MAX    108

/* Nonzero for a local socket's file. */
bool unix_is_sock(struct file *f);

/* socket(AF_UNIX, type, protocol)'s maker (files/sock_glue.c's table
 * of families): a new open file, one reference, the caller's. */
uint64_t unix_make(uint64_t type, uint64_t protocol, uint64_t nonblock, struct file **out);

/* files/flight.c, generated from files/flight.lean: a cell of a
 * message, a word that is 0 or a file whose reference is the cell's.
 * flight_park: the cell's old value; 0 means f was parked and its
 * reference is the cell's, anything else that the cell was taken and
 * the caller keeps its reference. flight_take: the cell's file, the
 * reference now the caller's, or 0; the cell is empty after.
 * flight_drop: a take and a file_put of what it took. */
struct file *flight_park(struct file **c, struct file *f);
struct file *flight_take(struct file **c);
void flight_drop(struct file **c);

/* files/unixname.c, generated from files/unixname.lean: the pool of
 * name records and each record's queue of connections waiting to be
 * accepted (files/unixname_prims.h has the storage and what the
 * numbers are). unix_name_alloc: a record claimed for the token, or
 * 0 with none free. unix_name_bind: 0 and the record is published
 * under the key's name, or ERR(EADDRINUSE). unix_name_listen: the
 * most that may wait (0: none, the record does not listen).
 * unix_name_connect: 0 and e is queued at the record published under
 * the key's name; ERR(ECONNREFUSED) with none, or one that does not
 * listen; or that record's number when its queue is full.
 * unix_name_accept: the connection that waited longest at the
 * record, or 0. The close of a bound socket: unix_name_unbind,
 * unix_name_drain until it answers 0, unix_name_free. */
uint64_t unix_name_alloc(uint64_t tok);
uint64_t unix_name_bind(uint64_t r, uint64_t key);
void unix_name_listen(uint64_t r, uint64_t bl);
/* Caller holds unix_name_lock. Zero means no published key. */
uint64_t unix_name_lookup(uint64_t key);
uint64_t unix_name_connect(uint64_t key, uint64_t e);
uint64_t unix_name_accept(uint64_t r);
void unix_name_unbind(uint64_t r);
uint64_t unix_name_drain(uint64_t r);
void unix_name_free(uint64_t r);
