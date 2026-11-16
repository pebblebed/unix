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

/* Nonzero for a local socket's file. */
bool unix_is_sock(struct file *f);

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
