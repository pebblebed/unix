/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of the local sockets' names beside the emitted
 * files/unixname.c (files/unixname.lean names each by the text of
 * its call; the axiom lines are arch/x86_64/INVARIANTS.md's;
 * files/unix_glue.c defines them).
 *
 * The storage. unix_names[1..UNIX_NAMES_MAX] are the records (0 is
 * no record), static and never freed; unix_q and unix_qs are their
 * cells and the cells' stamps, UNIX_BACKLOG_MAX a record, record r's
 * at r * UNIX_BACKLOG_MAX. The model's words: `nst` is `owner`,
 * `nbl` `backlog`, `nstamp` `stamp`, `nseq` `seq`, `q` and `qs` the
 * two arrays; `nkey`, a record's name, is `bound` with `type`, `len`
 * and `name` or `node`, below.
 *
 * A name is a key. The model has a record's name as one word, 0 or a
 * key, and a caller's name as a key. Here a caller's name is a
 * struct unix_addr the caller holds, passed by its address (`key`),
 * and a record's is its `bound` word with the bytes beside it:
 *   unix_name_same(j, key)   the model's load of record j's `nkey`,
 *       read only for its equality with `key`: `key` when record j
 *       is published with the same typed key, else 0.
 *   unix_name_publish(r, key)  the model's exchange of `nkey[r]`
 *       for `key`: the name copied into the record, then `bound`
 *       set.
 *   unix_name_unpublish(r)   the exchange for 0: `bound` cleared.
 * Each is called only inside a section of unix_name_lock, by
 * unixname.c, so a record's bytes are written and compared under
 * the lock. Keys compare type and either pinned vnode identity
 * or the length and all bytes of an abstract name. None takes
 * a lock, sleeps or calls out.
 *
 * unix_name_wake(r) is the model's one fetchAdd on `nseq[r]`: the
 * word counted up under the channel's sleep-queue lock, every
 * sleeper on the record's channel woken, and poll notified; it
 * touches no other word. A caller that waits (files/unix_glue.c: a
 * connect at a full queue, an accept at an empty one) reads the
 * word, asks unixname.c again, and sleeps on the value it read.
 *
 * The lock is one adaptive lock, class unixname (concurrency/LOCKORDER,
 * files 3): taken with no lock held, nothing taken under it. */
#pragma once
#include <stdint.h>
#include "files/unix.h"
#include "concurrency/adaptive.h"

/* A local socket's name: the socket's type (names of different types
 * are different names, as the reference kernel's abstract names are)
 * and the bytes of sun_path, with a trailing NUL for paths. */
struct unix_addr {
    uint64_t type;
    uint64_t len;                       /* bytes of `name`, including any NUL */
    struct vnode *node;                 /* NULL for abstract names */
    uint8_t name[UNIX_PATH_MAX + 1];    /* room for a path terminator */
};

struct unix_name_rec {
    uint64_t owner;                     /* 0 free, else the socket that claimed it; RMW (unixname.c) */
    uint64_t bound;                     /* published; written under unix_name_lock */
    uint64_t backlog;                   /* 0, or the most connections that may wait; exchanged */
    uint64_t stamp;                     /* the next cell's stamp; counted up under the lock */
    uint64_t seq;                       /* the wait word: counted up by unix_name_wake */
    uint64_t effective;
    uint64_t pid;                       /* the listener's, as of its listen; for a client's SO_PEERCRED */
    struct unix_addr addr;              /* the name while bound; written under unix_name_lock */
};

extern struct unix_name_rec unix_names[UNIX_NAMES_MAX + 1];
extern uint64_t unix_q[(UNIX_NAMES_MAX + 1) * UNIX_BACKLOG_MAX];
extern uint64_t unix_qs[(UNIX_NAMES_MAX + 1) * UNIX_BACKLOG_MAX];
extern struct adaptive unix_name_lock;

/* The values files/unixname.lean reads (NR, NB). */
_Static_assert(UNIX_NAMES_MAX == 64 && UNIX_BACKLOG_MAX == 32, "unixname.lean's NR and NB");

uint64_t unix_name_same(uint64_t j, uint64_t key);
void unix_name_publish(uint64_t r, uint64_t key);
void unix_name_unpublish(uint64_t r);
void unix_name_wake(uint64_t r);
