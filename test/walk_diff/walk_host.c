/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * test/walk_diff/walk_host.c: the C side of the walk's differential
 * run (test/walk_diff/run.py). Built for the host with the kernel's
 * own C of the walk: files/vnode.c, path.c, mtab.c, mtabd.c and
 * ifs.c as emitted, and the hand-written frames of files/vfs.c
 * (walk_init ... walk_wants_dir) and files/initramfs.c's ifs_lookup,
 * which run.py copies out of those files unchanged into walk_fns.c.
 * Nothing of the walk is written here.
 *
 * What is written here: the image and the log.
 *
 * The image. A case is the model's memory, as test/walk_diff/Model.lean
 * reads it (`mem NAME INDEX VALUE`), and the walk's arguments (`loc`).
 * This file lays the same words out as files/vfs.h's and
 * files/ifs_prims.h's structs, one table entry a name: vnode k is
 * nodes[k].v (0 is NULL), mount k is mnts[k], the text address a is
 * text + a. That table is the spelling files/vnode.lean's, path.lean's,
 * mtab.lean's and ifs.lean's contexts give the words (isdir and islnk
 * are the mode's type, vlink the link, vmnt the mnt, vcnt the refs,
 * ichild/inext/iparent/inlen/iname the inode's, mroot/mcov/mnext the
 * mount's, mounts the list's head, pbyte a byte of text).
 *
 * The log. Each call the walk makes out of vnode.c to a function
 * another file defines is wrapped (ld --wrap): its name and its
 * arguments as the model's values (a vnode or a mount its number, a
 * text pointer its address, the out-words 1, a struct the walk keeps
 * on its stack '?'). path_begin's call from inside walk_push is not
 * logged: in the model it is the push's body, not a call. The
 * filesystem's lookup and release are the vnode operations below. At
 * the end: the answer (an error as its number, as the model's values
 * of ERR(...) are), *out, *name and *namelen, and every count.
 */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"
#include "files/mtab_prims.h"
#include "files/ifs_prims.h"

#define NV 160
#define NM 8
#define NT 8192

static struct inode nodes[NV + 1];
static struct mount mnts[NM + 1];
static char text[NT];
static uint64_t nv;
static const char *name_out;
static uint64_t namelen_out;

struct mount *mounts;
struct adaptive mount_lock;

/* What the emitted files and the copied functions call that the walk
 * never reaches. */
void adaptive_acquire(struct adaptive *a) { (void)a; }
void adaptive_release(struct adaptive *a) { (void)a; }
void panic(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    printf("panic ");
    vprintf(fmt, ap);
    printf("\n");
    va_end(ap);
    fflush(stdout);
    exit(2);
}
struct file *file_for_vnode(struct vnode *v, uint64_t flags, uint64_t *err)
{ (void)v; (void)flags; (void)err; panic("file_for_vnode"); return NULL; }
void file_free(struct file *f) { (void)f; panic("file_free"); }
struct mount *mount_alloc(const struct fs_type *fs, uint64_t *err)
{ (void)fs; (void)err; panic("mount_alloc"); return NULL; }
void mount_free(struct mount *m) { (void)m; panic("mount_free"); }
uint64_t mount_busy(struct mount *m) { (void)m; panic("mount_busy"); return 0; }

static long vid(const struct vnode *v)
{
    if (v == NULL)
        return 0;
    for (uint64_t k = 1; k <= nv; k++)
        if (&nodes[k].v == v)
            return (long)k;
    return -1;
}

static long mid(const struct mount *m)
{
    if (m == NULL)
        return 0;
    for (int k = 1; k <= NM; k++)
        if (&mnts[k] == m)
            return k;
    return -1;
}

static long tid(const char *p)
{
    if (p == NULL)
        return 0;
    if (p >= text && p < text + NT)
        return p - text;
    return -1;
}

static long oid(const void *p)
{
    if (p == NULL)
        return 0;
    if (p == (const void *)&name_out || p == (const void *)&namelen_out)
        return 1;
    return -1;
}

/* walk_fns.c: files/vfs.c's frames and files/initramfs.c's lookup,
 * copied by run.py. */
uint64_t ifs_lookup_copied(struct vnode *dir, const char *name, uint64_t len, struct vnode **out);

static uint64_t op_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    printf("ev call vnode_lookup | 0:dir=%ld 1:name=%ld 2:len=%lu\n", vid(dir), tid(name), (unsigned long)len);
    return ifs_lookup_copied(dir, name, len, out);
}

static void op_release(struct vnode *v)
{
    printf("ev prim vnode_release | 0:v=%ld\n", vid(v));
}

static const struct vnode_ops ops = { .lookup = op_lookup, .release = op_release };

/* The wrapped calls. */
uint64_t __real_path_begin(struct path_walk *ws, const char *path);
uint64_t __real_path_component(struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout, uint64_t *nlout);
uint64_t __real_step_kind(struct vnode *dir, const char *name, uint64_t len, struct vnode *root);
struct mount *__real_mount_rooted_at(struct vnode *dir);
struct mount *__real_mount_covering(struct vnode *v);
struct vnode *__real_mount_up(struct mount *m, struct vnode *dir);
struct vnode *__real_mount_down(struct mount *m, struct vnode *w);
void __real_walk_init(struct walk_frames *wf, bool umount);
uint64_t __real_walk_link(struct walk_frames *wf, const struct path_walk *ws, struct vnode *w, uint64_t wk, bool follow);
uint64_t __real_walk_push(struct walk_frames *wf, struct path_walk *ws, struct vnode *w);
struct vnode *__real_walk_drop(struct walk_frames *wf);
struct vnode *__real_walk_pop(struct walk_frames *wf, struct path_walk *ws);
uint64_t __real_walk_wants_dir(const struct walk_frames *wf, struct vnode *cur);

static int in_push;

uint64_t __wrap_path_begin(struct path_walk *ws, const char *path)
{
    if (!in_push)
        printf("ev call path_begin | 0:ws=? 1:path=%ld\n", tid(path));
    return __real_path_begin(ws, path);
}

uint64_t __wrap_path_component(struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout, uint64_t *nlout)
{
    printf("ev call path_component | 0:ws=? 1:cur=%ld 2:want_last=%d 3:nmout=%ld 4:nlout=%ld\n",
           vid(cur), (int)want_last, oid(nmout), oid(nlout));
    return __real_path_component(ws, cur, want_last, nmout, nlout);
}

uint64_t __wrap_step_kind(struct vnode *dir, const char *name, uint64_t len, struct vnode *root)
{
    printf("ev call step_kind | 0:dir=%ld 1:name=%ld 2:len=%lu 3:root=%ld\n",
           vid(dir), tid(name), (unsigned long)len, vid(root));
    return __real_step_kind(dir, name, len, root);
}

struct mount *__wrap_mount_rooted_at(struct vnode *dir)
{
    printf("ev call mount_rooted_at | 0:dir=%ld\n", vid(dir));
    return __real_mount_rooted_at(dir);
}

struct mount *__wrap_mount_covering(struct vnode *v)
{
    printf("ev call mount_covering | 0:v=%ld\n", vid(v));
    return __real_mount_covering(v);
}

struct vnode *__wrap_mount_up(struct mount *m, struct vnode *dir)
{
    printf("ev call mount_up | 0:m=%ld 1:dir=%ld\n", mid(m), vid(dir));
    return __real_mount_up(m, dir);
}

struct vnode *__wrap_mount_down(struct mount *m, struct vnode *w)
{
    printf("ev call mount_down | 0:m=%ld 1:w=%ld\n", mid(m), vid(w));
    return __real_mount_down(m, w);
}

void __wrap_walk_init(struct walk_frames *wf, bool umount)
{
    printf("ev call walk_init | 0:wf=? 1:umount=%d\n", umount);
    __real_walk_init(wf, umount);
}

uint64_t __wrap_walk_link(struct walk_frames *wf, const struct path_walk *ws, struct vnode *w, uint64_t wk, bool follow)
{
    printf("ev call walk_link | 0:wf=? 1:ws=? 2:w=%ld 3:wk=%lu 4:follow=%d\n",
           vid(w), (unsigned long)wk, (int)follow);
    return __real_walk_link(wf, ws, w, wk, follow);
}

uint64_t __wrap_walk_push(struct walk_frames *wf, struct path_walk *ws, struct vnode *w)
{
    printf("ev call walk_push | 0:wf=? 1:ws=? 2:w=%ld\n", vid(w));
    in_push = 1;
    uint64_t r = __real_walk_push(wf, ws, w);
    in_push = 0;
    return r;
}

struct vnode *__wrap_walk_drop(struct walk_frames *wf)
{
    printf("ev call walk_drop | 0:wf=?\n");
    return __real_walk_drop(wf);
}

struct vnode *__wrap_walk_pop(struct walk_frames *wf, struct path_walk *ws)
{
    printf("ev call walk_pop | 0:wf=? 1:ws=?\n");
    return __real_walk_pop(wf, ws);
}

uint64_t __wrap_walk_wants_dir(const struct walk_frames *wf, struct vnode *cur)
{
    printf("ev call walk_wants_dir | 0:wf=? 1:cur=%ld\n", vid(cur));
    return __real_walk_wants_dir(wf, cur);
}

/* The image, from the model's words. */
static void word(const char *n, uint64_t i, uint64_t v)
{
    struct vnode *vv = i <= NV ? &nodes[i].v : NULL;
    struct inode *in = i <= NV ? &nodes[i] : NULL;
    struct mount *m = i <= NM ? &mnts[i] : NULL;
#define VN(x) ((x) == 0 ? NULL : &nodes[x])
    if (!strcmp(n, "pbyte") && i < NT)
        text[i] = (char)v;
    else if (!strcmp(n, "isdir") && vv)
        vv->mode = v ? S_IFDIR : vv->mode;
    else if (!strcmp(n, "islnk") && vv)
        vv->mode = v ? S_IFLNK : vv->mode;
    else if (!strcmp(n, "vlink") && vv)
        vv->link = text + v;
    else if (!strcmp(n, "vmnt") && vv)
        vv->mnt = v ? &mnts[v] : NULL;
    else if (!strcmp(n, "vcnt") && vv)
        vv->refs = v;
    else if (!strcmp(n, "ichild") && in)
        in->children = VN(v);
    else if (!strcmp(n, "inext") && in)
        in->next = VN(v);
    else if (!strcmp(n, "iparent") && in)
        in->parent = VN(v);
    else if (!strcmp(n, "inlen") && in)
        in->namelen = (uint8_t)v;
    else if (!strcmp(n, "iname"))
        nodes[i / 256].name[i % 256] = (char)v;
    else if (!strcmp(n, "mroot") && m)
        m->root = v ? &nodes[v].v : NULL;
    else if (!strcmp(n, "mcov") && m)
        m->covered = v ? &nodes[v].v : NULL;
    else if (!strcmp(n, "mnext") && m)
        m->next = v ? &mnts[v] : NULL;
    else if (!strcmp(n, "mounts"))
        mounts = v ? &mnts[v] : NULL;
    else if (!strcmp(n, "nlout"))
        namelen_out = v;
    else if (!strcmp(n, "nmout"))
        name_out = v ? text + v : NULL;
    else {
        printf("unknown word %s %lu\n", n, (unsigned long)i);
        exit(2);
    }
#undef VN
}

static uint64_t er(uint64_t r)
{
    return r >= ERR_FIRST ? -r : r;
}

int main(void)
{
    char line[512], name[64], w[64];
    uint64_t start = 0, root = 0, path = 0, want_last = 0, follow = 0, nmout = 0;
    while (fgets(line, sizeof line, stdin)) {
        unsigned long a, b;
        if (sscanf(line, "case %63s", name) == 1) {
            memset(nodes, 0, sizeof nodes);
            memset(mnts, 0, sizeof mnts);
            memset(text, 0, sizeof text);
            mounts = NULL;
            nv = 0;
            name_out = NULL;
            namelen_out = 0;
            start = root = path = want_last = follow = nmout = 0;
            for (int k = 1; k <= NV; k++)
                nodes[k].v.ops = &ops, nodes[k].v.mode = S_IFREG;
            printf("case %s\n", name);
        } else if (sscanf(line, "mem %63s %lu %lu", w, &a, &b) == 3) {
            word(w, a, b);
        } else if (sscanf(line, "loc %63s %lu", w, &a) == 2) {
            if (!strcmp(w, "start")) start = a;
            else if (!strcmp(w, "root")) root = a;
            else if (!strcmp(w, "path")) path = a;
            else if (!strcmp(w, "want_last")) want_last = a;
            else if (!strcmp(w, "follow")) follow = a;
            else if (!strcmp(w, "nmout")) nmout = a;
        } else if (sscanf(line, "nv %lu", &a) == 1) {
            nv = a;
        } else if (!strncmp(line, "end", 3)) {
            struct vnode *out = NULL;
            uint64_t r = vfs_walk(&nodes[start].v, &nodes[root].v, text + path, want_last != 0, follow != 0,
                                  &out, nmout ? &name_out : NULL, &namelen_out, false);
            printf("res %lu %ld %ld %lu\n", (unsigned long)er(r), r == 0 ? vid(out) : -1,
                   tid(name_out), (unsigned long)namelen_out);
            for (uint64_t k = 1; k <= nv; k++)
                printf("cnt %lu %lu\n", (unsigned long)k, (unsigned long)nodes[k].v.refs);
            fflush(stdout);
        }
    }
    return 0;
}

/* These reference models run with root search permission and no
 * FUSE daemon. The generated step still consumes the directory. */
struct vnode *mount_child(struct vnode *dir, const char *name, uint64_t len)
{
    (void)dir;
    (void)name;
    (void)len;
    return NULL;
}

uint64_t vfs_search_step(struct vnode *dir, const char *name, uint64_t len,
                         struct vnode *root, struct vnode **out)
{
    return vfs_walk_step(dir, name, len, root, out);
}
