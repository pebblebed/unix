/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/path.lean by `lake build path_gen`. Do not
 * edit. The Lean files hold what the path walk reads of a path's
 * text: whether it is absolute, its next component and what the walk
 * does with it, whether its last component asked for a directory,
 * and what kind of step a name is; the proofs (files/path_run.lean);
 * and the printer that produced this text. The walk itself is
 * files/vnode.c's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"

uint64_t step_kind(struct vnode *dir, const char *name, uint64_t len, struct vnode *root);
uint64_t path_begin(struct path_walk *ws, const char *path);
uint64_t path_component(struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout, uint64_t *nlout);
uint64_t path_wants_dir(const struct path_walk *ws, struct vnode *w);

uint64_t step_kind(struct vnode *dir, const char *name, uint64_t len, struct vnode *root)
{
    uint64_t pd;
    uint64_t sk;
    uint64_t pb;
    pd = S_ISDIR(dir->mode);
    if (pd == 0) {
        sk = STEP_NOTDIR;
        return sk;
    }
    if (len == 1) {
        pb = *(const uint8_t *)(name);
        if (pb == '.') {
            sk = STEP_SELF;
            return sk;
        }
    }
    if (len == 2) {
        pb = *(const uint8_t *)(name);
        if (pb == '.') {
            pb = *(const uint8_t *)(name + 1);
            if (pb == '.') {
                if (dir == root) {
                    sk = STEP_SELF;
                } else {
                    sk = STEP_UP;
                }
                return sk;
            }
        }
    }
    sk = STEP_DOWN;
    return sk;
}

uint64_t path_begin(struct path_walk *ws, const char *path)
{
    const char *pq;
    uint64_t pb;
    uint64_t wk;
    ws->comp = path;
    ws->len = 0;
    ws->end = path;
    pq = path;
    pb = *(const uint8_t *)(pq);
    if (pb != '/') {
        ws->p = pq;
        wk = 0;
        return wk;
    }
    while (pb == '/') {
        pq = pq + 1;
        pb = *(const uint8_t *)(pq);
    }
    ws->p = pq;
    wk = 1;
    return wk;
}

uint64_t path_component(struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout, uint64_t *nlout)
{
    const char *pp;
    uint64_t pb;
    uint64_t wk;
    const char *pq;
    uint64_t plen;
    uint64_t pd;
    const char *pn;
    pp = ws->p;
    pb = *(const uint8_t *)(pp);
    if (pb == 0) {
        if (want_last == 0 && nmout != NULL) {
            *nmout = pp;
            *nlout = 0;
        }
        wk = PATH_END;
        return wk;
    }
    pq = pp;
    while (pb != 0 && pb != '/') {
        pq = pq + 1;
        pb = *(const uint8_t *)(pq);
    }
    plen = pq - pp;
    if (NAME_MAX < plen) {
        pd = S_ISDIR(cur->mode);
        if (pd != 0) {
            wk = PATH_TOOLONG;
        } else {
            wk = PATH_NOTDIR;
        }
        return wk;
    }
    pn = pq;
    while (pb == '/') {
        pn = pn + 1;
        pb = *(const uint8_t *)(pn);
    }
    if (pb == 0 && want_last == 0) {
        pd = S_ISDIR(cur->mode);
        if (pd == 0) {
            wk = PATH_NOTDIR;
            return wk;
        }
        *nmout = pp;
        *nlout = plen;
        wk = PATH_END;
        return wk;
    }
    ws->comp = pp;
    ws->len = plen;
    ws->end = pq;
    ws->p = pn;
    if (pb == 0) {
        wk = PATH_LAST;
    } else {
        wk = PATH_STEP;
    }
    return wk;
}

uint64_t path_wants_dir(const struct path_walk *ws, struct vnode *w)
{
    const char *pq;
    uint64_t pb;
    uint64_t pd;
    uint64_t nd;
    pq = ws->end;
    pb = *(const uint8_t *)(pq);
    pd = S_ISDIR(w->mode);
    if (pb == '/' && pd == 0) {
        nd = 1;
    } else {
        nd = 0;
    }
    return nd;
}
