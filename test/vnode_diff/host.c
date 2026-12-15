/* Copyright 2026 Pebblebed Management Company, LLC. */
/*
 * test/vnode_diff/host.c: the C side of test/vnode_diff/run.py
 * (PLAN.md, g6d). files/vfs.c's vfs_lookup, vfs_lookup_root,
 * vfs_root, vfs_path_of, file_new, mount_alloc and mount_free,
 * copied out unchanged by run.py into vfs_fns.c (included at the
 * end), run on the host against the calls they make, answered here
 * from the case's queues the way Model.lean answers the model's:
 *
 *   fscontext_root, fscontext_cwd  the queue's vnode, one reference
 *                                  (no context: the proc's fs NULL)
 *   vfs_walk, vfs_step             the first argument's reference
 *                                  put, then an answer; on 0 the
 *                                  queue's next vnode into *out, one
 *                                  reference
 *   name_in                        the queue's bit: 1 is ENOENT
 *   path_prepend                   the queue's bit: 1 is "does not fit"
 *   path_root, path_out            the root's text and a length of 5
 *   vnode_get, vnode_put           a count a vnode; the put to zero
 *                                  is a release
 *   mount_root_get                 the record's root, one reference
 *   slab_alloc                     the queue's file (0: none)
 *   resolves_unmasked              nothing: vfs.c's assertion that a
 *                                  path is resolved unmasked reads
 *                                  the interrupt flag and no count
 *                                  (PLAN.md, x-tmpfs-busy); the model
 *                                  has no statement for it
 *
 * Vnodes, files and mounts are 1..N here as in the model; a pointer
 * prints as its index. Input and output are Model.lean's.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"
#include "files/pack_prims.h"
#include "files/fd.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "syscall/syscall.h"
#include "memory_management/slab_alloc/slab.h"

#define NV 8
#define NF 8

static struct vnode vn[NV + 1];
static uint64_t cnt[NV + 1];
static struct file fpool[NF + 1];
static uint64_t flive[NF + 1];
static struct thread th;
static struct proc pr;
static char fsdummy;

static struct mount mount_pool[MOUNT_MAX];
static struct mount *root_mount;
static struct adaptive mount_lock;
static bool mount_held;

void adaptive_acquire(struct adaptive *l)
{
    if (l != &mount_lock || mount_held)
        abort();
    mount_held = true;
}

void adaptive_release(struct adaptive *l)
{
    if (l != &mount_lock || !mount_held)
        abort();
    mount_held = false;
}

static uint64_t next_dev = 1;
static uint64_t file_serials;

static struct thread *me(void) { return &th; }

/* The queues. */
#define QMAX 64
struct queue { char name[32]; uint64_t v[QMAX]; int n, at; };
static struct queue qs[16];
static int nq;

static struct queue *q(const char *name)
{
    for (int i = 0; i < nq; i++)
        if (strcmp(qs[i].name, name) == 0)
            return &qs[i];
    struct queue *r = &qs[nq++];
    memset(r, 0, sizeof *r);
    snprintf(r->name, sizeof r->name, "%s", name);
    return r;
}

static uint64_t next(const char *name)
{
    struct queue *r = q(name);
    if (r->at >= r->n) {
        printf("res queue %s empty\n", name);
        exit(0);
    }
    return r->v[r->at++];
}

static uint64_t vi(const struct vnode *v) { return v == NULL ? 0 : (uint64_t)(v - vn); }
static struct vnode *vp(uint64_t i) { return i == 0 ? NULL : &vn[i]; }

struct vnode *vnode_get(struct vnode *v)
{
    cnt[vi(v)]++;
    printf("ev cnt %llu +1\n", (unsigned long long)vi(v));
    return v;
}

void vnode_put(struct vnode *v)
{
    uint64_t i = vi(v);
    cnt[i]--;
    printf("ev cnt %llu -1\n", (unsigned long long)i);
    if (cnt[i] == 0)
        printf("ev release %llu\n", (unsigned long long)i);
}

static struct vnode *given(const char *name)
{
    struct vnode *v = vp(next(name));
    if (v != NULL)
        vnode_get(v);
    return v;
}

struct vnode *fscontext_root(struct fscontext *c)
{
    (void)c;
    printf("ev call fscontext_root\n");
    return given("fscontext_root");
}

struct vnode *fscontext_cwd(struct fscontext *c)
{
    (void)c;
    printf("ev call fscontext_cwd\n");
    return given("fscontext_cwd");
}

struct vnode *mount_root_get(struct mount *m)
{
    if (!mount_held)
        abort();
    struct vnode *x = m->root;
    if (x != NULL)
        vnode_get(x);
    return x;
}

static uint64_t answer(const char *name, struct vnode *in, struct vnode **out)
{
    vnode_put(in);
    uint64_t r = next(name);
    if (r == 0) {
        *out = vp(next(name));
        vnode_get(*out);
        return 0;
    }
    return ERR(r);
}

uint64_t vfs_walk(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow,
                  struct vnode **out, const char **name, uint64_t *namelen, bool umount)
{
    (void)umount; (void)path; (void)want_last; (void)follow; (void)name; (void)namelen;
    printf("ev call vfs_walk 0:%llu 1:%llu\n", (unsigned long long)vi(start), (unsigned long long)vi(root));
    return answer("vfs_walk", start, out);
}

uint64_t vfs_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out)
{
    (void)name; (void)len;
    printf("ev call vfs_step 0:%llu 3:%llu\n", (unsigned long long)vi(dir), (unsigned long long)vi(root));
    return answer("vfs_step", dir, out);
}

static uint64_t name_in(struct vnode *dir, struct vnode *child, struct kdirent *de)
{
    printf("ev call name_in 0:%llu 1:%llu\n", (unsigned long long)vi(dir), (unsigned long long)vi(child));
    de->namelen = 1;
    de->name[0] = 'x';
    return next("name_in") == 0 ? 0 : ERR(ENOENT);
}

uint64_t path_prepend(char *tmp, uint64_t end, const char *name, uint64_t namelen)
{
    (void)tmp; (void)name; (void)namelen;
    printf("ev call path_prepend\n");
    return next("path_prepend") ? UINT64_MAX : end - 2;
}

uint64_t path_root(char *tmp, uint64_t end) { (void)tmp; return end; }
static void resolves_unmasked(const char *what) { (void)what; }
uint64_t path_out(void *buf, uint64_t n, char *tmp, uint64_t end) { (void)buf; (void)n; (void)tmp; (void)end; return 5; }

uint64_t slab_alloc(uint64_t size)
{
    (void)size;
    uint64_t k = next("top");
    if (k == 0)
        return 0;
    flive[k] = 1;
    printf("ev word flive %llu 0 1\n", (unsigned long long)k);
    return (uint64_t)&fpool[k];
}

void slab_free(uint64_t p) { (void)p; }

void panic(const char *fmt, ...)
{
    printf("res panic %s\n", fmt);
    exit(0);
}

#include "vfs_fns.c"

/* vfs_root as an event, then vfs.c's (copied as vfs_root_copied). */
struct vnode *vfs_root(void)
{
    printf("ev call vfs_root\n");
    return vfs_root_copied();
}

static uint64_t fi(const struct file *f) { return f == NULL ? 0 : (uint64_t)(f - fpool); }
static uint64_t mi(const struct mount *m) { return m == NULL ? 0 : (uint64_t)(m - mount_pool) + 1; }

int main(void)
{
    char line[256], prog[32] = "", name[64] = "";
    uint64_t loc[8] = {0};              /* hv, v, lk, nm */
    static const struct { const char *name; uint64_t v; } syms[] = {
        {"ERR(EPERM)", ERR(EPERM)}, {"ERR(ERANGE)", ERR(ERANGE)}, {"ERR(ENOTDIR)", ERR(ENOTDIR)},
        {"ERR(ENAMETOOLONG)", ERR(ENAMETOOLONG)}, {"ERR(ELOOP)", ERR(ELOOP)}, {"ERR(ENOSPC)", ERR(ENOSPC)},
        {"ERR_FIRST", ERR_FIRST},
    };
    for (unsigned i = 0; i < sizeof syms / sizeof syms[0]; i++)
        printf("sym %s %llu\n", syms[i].name, (unsigned long long)syms[i].v);
    while (fgets(line, sizeof line, stdin)) {
        char a[64], b[64];
        unsigned long long x, y;
        if (sscanf(line, "case %63s", name) == 1) {
            memset(vn, 0, sizeof vn); memset(cnt, 0, sizeof cnt);
            memset(fpool, 0, sizeof fpool); memset(flive, 0, sizeof flive);
            memset(mount_pool, 0, sizeof mount_pool); memset(loc, 0, sizeof loc);
            nq = 0; root_mount = &mount_pool[0];
            th.proc = &pr; pr.fs = (struct fscontext *)&fsdummy;
        } else if (sscanf(line, "prog %31s", prog) == 1) {
        } else if (sscanf(line, "loc %63s %llu", a, &x) == 2) {
            if (!strcmp(a, "hv")) loc[0] = x;
            if (!strcmp(a, "v")) loc[1] = x;
            if (!strcmp(a, "lk")) loc[2] = x;
            if (!strcmp(a, "nm")) loc[3] = x;
            if (!strcmp(a, "noctx") && x) pr.fs = NULL;
        } else if (sscanf(line, "mem %63s %llu %llu", a, &x, &y) == 3) {
            if (!strcmp(a, "vcnt")) cnt[x] = y;
            if (!strcmp(a, "mroot")) mount_pool[x - 1].root = vp(y);
            if (!strcmp(a, "mlive")) mount_pool[x - 1].state = y;
            if (!strcmp(a, "flive")) flive[x] = y;
            if (!strcmp(a, "frefs")) fpool[x].refs = y;
        } else if (sscanf(line, "q %63s %llu", b, &x) == 2) {
            struct queue *r = q(b);
            r->v[r->n++] = x;
        } else if (strncmp(line, "end", 3) == 0) {
            printf("case %s\n", name);
            uint64_t r = 0, w = 0, nf = 0, nm = 0;
            if (!strcmp(prog, "lookup")) {
                struct vnode *out = NULL;
                struct vnode *ls = vp(loc[0]);
                if (loc[2] == 0 || ls != NULL)
                    r = vfs_lookup(ls, "p", true, &out);
                else
                    r = vfs_lookup_root("p", true, &out);
                w = vi(out);
            } else if (!strcmp(prog, "pathof")) {
                char buf[64];
                r = vfs_path_of(vp(loc[1]), buf, sizeof buf);
            } else if (!strcmp(prog, "allocf")) {
                struct file *f = file_new(NULL, 0, NULL);
                nf = fi(f);
                if (f != NULL) {
                    printf("ev word frefs %llu 0 %llu\n", (unsigned long long)nf, (unsigned long long)f->refs);
                    if (f->v != NULL)
                        printf("ev word fv %llu 0 %llu\n", (unsigned long long)nf, (unsigned long long)vi(f->v));
                }
            } else if (!strcmp(prog, "allocm")) {
                uint64_t before[MOUNT_MAX], err = 0;
                for (int i = 0; i < MOUNT_MAX; i++) before[i] = mount_pool[i].state;
                struct mount *m = mount_alloc(NULL, &err);
                nm = mi(m);
                for (int i = 0; i < MOUNT_MAX; i++)
                    if (mount_pool[i].state != before[i])
                        printf("ev word mlive %d %llu %llu\n", i + 1, (unsigned long long)before[i],
                               (unsigned long long)mount_pool[i].state);
                r = err;
            } else if (!strcmp(prog, "mfree")) {
                uint64_t before = mount_pool[loc[3] - 1].state;
                mount_free(&mount_pool[loc[3] - 1]);
                if (mount_pool[loc[3] - 1].state != before)
                    printf("ev word mlive %llu %llu %llu\n", (unsigned long long)loc[3],
                           (unsigned long long)before, (unsigned long long)mount_pool[loc[3] - 1].state);
            }
            printf("res r=%llu w=%llu nf=%llu nm=%llu\n", (unsigned long long)r, (unsigned long long)w,
                   (unsigned long long)nf, (unsigned long long)nm);
        }
    }
    return 0;
}
