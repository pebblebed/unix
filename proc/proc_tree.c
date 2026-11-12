/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/proc_tree.lean by `lake build proc_tree_gen`.
 * Do not edit. The Lean files hold the parentage tree and the groups'
 * threads as a program (proc_tree.lean), the proofs that the parent
 * words make a forest with every child on its parent's list once,
 * that a group's list is its threads and its count their number, that
 * it is live exactly while the count is not 0, and that a record in
 * hand is off the table and no other CPU's (proc_tree_thm, and
 * proc_tree_tso for x86-TSO), and the printer that produced this
 * text. Every function here is called with proc_lock held: the proofs
 * take the lock around each, and that the callers in proc/proc.c do
 * is trusted. The storage's names, the bad paths and the two calls
 * the exit makes out of the model (the orphaned-group check and the
 * free) are proc/proc_tree_prims.h's.
 */
#include <stddef.h>
#include <stdint.h>
#include "proc/proc_table.h"
#include "proc/proc_tree.h"
#include "proc/proc_tree_prims.h"

uint64_t proc_tree_enter(struct proc *p, struct proc *parent);
uint64_t proc_tree_thread_in(struct proc *p);
void proc_tree_thread_join(struct proc *p, struct thread *tj);
void proc_tree_thread_leave(struct proc *p, struct thread *tj);
uint64_t proc_tree_thread_out(struct proc *p);
struct proc * proc_tree_exit(struct proc *p);
void proc_tree_reap(struct proc *p, struct proc *z);

uint64_t proc_tree_enter(struct proc *p, struct proc *parent)
{
    uint64_t id;
    struct proc *h;
    id = proc_table_enter(p);
    p->state = PROC_LIVE;
    p->nthreads = 1;
    p->threads = THREAD_NONE;
    p->children = NULL;
    p->parent = parent;
    if (parent != NULL) {
        h = parent->children;
        p->sibling = h;
        parent->children = p;
    } else {
        p->sibling = NULL;
    }
    if (id == INIT_PID) {
        init_proc = p;
    }
    return id;
}

uint64_t proc_tree_thread_in(struct proc *p)
{
    uint64_t id;
    uint64_t nt;
    nt = p->nthreads;
    p->nthreads = nt + 1;
    id = proc_table_next_id();
    return id;
}

void proc_tree_thread_join(struct proc *p, struct thread *tj)
{
    struct thread *tf;
    tf = p->threads;
    tj->group_next = tf;
    p->threads = tj;
}

void proc_tree_thread_leave(struct proc *p, struct thread *tj)
{
    struct thread *tn;
    struct thread *tprev;
    struct thread *tq;
    tn = tj->group_next;
    tprev = THREAD_NONE;
    tq = p->threads;
    while (tq != THREAD_NONE && tq != tj) {
        tprev = tq;
        tq = tq->group_next;
    }
    if (tq == THREAD_NONE) {
        proc_tree_bad_thread(p, tj);
    } else {
        if (tprev == THREAD_NONE) {
            p->threads = tn;
        } else {
            tprev->group_next = tn;
        }
    }
    tj->group_next = THREAD_NONE;
}

uint64_t proc_tree_thread_out(struct proc *p)
{
    uint64_t nt;
    nt = p->nthreads;
    nt = nt - 1;
    p->nthreads = nt;
    return nt;
}

struct proc * proc_tree_exit(struct proc *p)
{
    struct proc *ip;
    struct proc *c;
    struct proc *nx;
    struct proc *h;
    uint64_t cs;
    struct proc *z;
    struct proc *parent;
    p->state = PROC_ZOMBIE;
    ip = init_proc;
    c = p->children;
    p->children = NULL;
    while (c != NULL) {
        nx = c->sibling;
        if (ip != NULL && ip != p) {
            c->parent = ip;
            h = ip->children;
            c->sibling = h;
            ip->children = c;
            proc_tree_orphaned(c, p);
        } else {
            c->parent = NULL;
            cs = c->state;
            if (cs == PROC_ZOMBIE) {
                z = c;
                proc_table_remove(z);
                proc_tree_free(c);
            }
        }
        c = nx;
    }
    parent = p->parent;
    if (ip == p) {
        init_proc = NULL;
    }
    if (parent == NULL) {
        z = p;
        proc_table_remove(z);
    }
    return parent;
}

void proc_tree_reap(struct proc *p, struct proc *z)
{
    struct proc *zn;
    struct proc *prev;
    struct proc *q;
    zn = z->sibling;
    prev = NULL;
    q = p->children;
    while (q != NULL && q != z) {
        prev = q;
        q = q->sibling;
    }
    if (q == NULL) {
        proc_tree_bad_child(p, z);
    } else {
        if (prev == NULL) {
            p->children = zn;
        } else {
            prev->sibling = zn;
        }
    }
    proc_table_remove(z);
}
