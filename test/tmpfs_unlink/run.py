# Copyright 2026 Pebblebed Management Company, LLC.
"""Force the lookup/remove race from PLAN's w2d on the real C bodies.

An earlier lookup can return an old node while remove takes a replacement
with the same name. Copy the checked-in emitted remove and trusted glue
unchanged. The stub supplies the old reference until mutation is locked.
A sticky directory must reject the old owner and allow the new one. Only the node
actually removed may get a new ctime, before its name's reference is put.
Since w2f the removed node has a hard link's charge (xnames), which the
unlink gives back to the mount's nr_inodes count (`charged`) by the
copied xname_giveback, before the put too.
Since x-tmpfs-busy a node has two vnodes: the directory's programs and
the names count on the node's own one, which is what this judge reads;
the public one's count is never touched by an unlink.
An optional source root runs the same judge against an older checkout.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile


def body(text, name):
    m = re.search(r"(?m)^[^\n]*\b" + re.escape(name) + r"\([^;]*?\)\n\{", text)
    if m is None:
        return ""
    depth = 1
    end = m.end()
    while depth:
        depth += (text[end] == "{") - (text[end] == "}")
        end += 1
    return text[m.start():end] + "\n"


root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
glue = (root / "files/tmpfs.c").read_text()
emitted = (root / "files/tmpfs_dir.c").read_text()
prefix = r'''
#include <assert.h>
#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define ERR(e) (-(uint64_t)(e))
#define S_ISDIR(m) (((m) & 0170000) == 0040000)
#define TMPFS_LIVE 1
#define TMPFS_DEAD 2
struct adaptive { int held; };
struct vnode { uint64_t refs, nlink, mode; };
struct tmpfs_ent { struct tmpfs_ent *next; struct vnode *node; };
struct tmpfs { struct adaptive lock, mutation; uint64_t charged; };
struct tmpfs_node {
    struct vnode v;
    struct vnode own;
    uint32_t uid;
    struct tmpfs *tf;
    struct adaptive lock;
    struct { struct tmpfs_ent *head; } dir;
    uint64_t state;
    struct vnode *parent;
    uint64_t ctime[2];
    uint64_t xnames;
};
static struct tmpfs_node old, removed;
static int locked;
static struct adaptive *mutation;
static uint32_t caller;
static uint64_t cred_effective(void) { return caller; }
static uint64_t ctime_at_put, charged_at_put;
static struct tmpfs_node *node_of(struct vnode *v) { return (void *)v; }
static struct vnode *own_of(struct tmpfs_node *n) { return &n->own; }
static struct tmpfs_node *tmpfs_nd(struct vnode *x)
{ return (struct tmpfs_node *)((char *)x - __builtin_offsetof(struct tmpfs_node, own)); }
static struct tmpfs_node *node_own(struct vnode *x) { return tmpfs_nd(x); }
static void adaptive_acquire(struct adaptive *l) {
    assert(!locked && !l->held);
    if (l != mutation) locked = 1;
    l->held = 1;
}
static void adaptive_release(struct adaptive *l) {
    assert(l->held && (l == mutation ? !locked : locked));
    locked = l->held = 0;
}
static void now(uint64_t t[2]) { t[0] = 100; t[1] = 0; }
static void tset(uint64_t a[2], const uint64_t b[2]) { a[0] = b[0]; a[1] = b[1]; }
static void vnode_put(struct vnode *v) {
    assert(!locked && v->refs > 0);
    if (v == &removed.own) {
        ctime_at_put = removed.ctime[0];
        charged_at_put = removed.tf->charged;
    }
    --v->refs;
}
static void dir_changed(struct tmpfs_node *d) { assert(!locked); (void)d; }
static void kfree(void *p) { assert(!locked); free(p); }
static uint64_t tmpfs_name_eq(const struct tmpfs_ent *e, const char *name, uint64_t len)
{ (void)e; (void)name; (void)len; return 1; }
static struct vnode *tmpfs_dir_lookup(struct tmpfs *tf, struct vnode *d, const char *name, uint64_t len)
{
    (void)d; (void)name; (void)len;
    struct vnode *v = tf->mutation.held ? &removed.own : &old.own;
    ++v->refs;
    return v;
}
void tmpfs_unlinked(struct vnode *v);
'''
main = r'''
int main(void)
{
    struct tmpfs tf = {.charged = 5};
    struct tmpfs_node parent = {.v = {.refs = 1, .mode = 0040000}, .own = {.refs = 2}, .tf = &tf,
                                .state = TMPFS_LIVE};
    old.own.refs = 1;
    old.ctime[0] = removed.ctime[0] = 10;
    removed.own.refs = 2;
    removed.own.nlink = 1;
    removed.tf = &tf;
    removed.xnames = 1;
    struct tmpfs_ent *e = calloc(1, sizeof *e);
    e->node = &removed.own;
    parent.dir.head = e;
    mutation = &tf.mutation;
    parent.v.mode |= 01000;
    caller = old.uid = 42;
    removed.uid = 43;
    assert(tmpfs_unlink(&parent.v, "same-name", 9) == ERR(EPERM));
    assert(!mutation->held && parent.dir.head == e && removed.own.refs == 2);
    assert(tf.charged == 5 && removed.ctime[0] == 10);
    caller = removed.uid;
    uint64_t r = tmpfs_unlink(&parent.v, "same-name", 9);
    if (r || old.ctime[0] != 10 || removed.ctime[0] != 100 ||
        ctime_at_put != 100 || old.own.refs != 1 || removed.own.refs != 1 || removed.own.nlink ||
        removed.v.refs != 0 || parent.v.refs != 1 || parent.dir.head || locked || mutation->held ||
        removed.xnames != 0 || tf.charged != 4 || charged_at_put != 4) {
        fprintf(stderr, "tmpfs unlink race: old ctime %llu, removed ctime %llu, result %llu, charged %llu\n",
                (unsigned long long)old.ctime[0], (unsigned long long)removed.ctime[0], (unsigned long long)r,
                (unsigned long long)tf.charged);
        return 1;
    }
    puts("tmpfs unlink: a replacement's ctime, and a link's charge given back, on the exact removed node, "
         "before its put");
}
'''
copied = body(emitted, "tmpfs_dir_remove")
assert copied, "no emitted remove definition"
for name in ("names_uncharge", "xname_giveback", "tmpfs_unlinked", "sticky_check", "tmpfs_remove", "tmpfs_unlink"):
    copied += body(glue, name)
with tempfile.TemporaryDirectory(prefix="punix-unlink-") as tmp:
    src, exe = Path(tmp) / "judge.c", Path(tmp) / "judge"
    src.write_text(prefix + copied + main)
    cc = os.environ.get("HOSTCC") or shutil.which("clang") or "cc"
    subprocess.run([cc, "-std=c11", "-O2", str(src), "-o", str(exe)], check=True)
    sys.exit(subprocess.run([str(exe)]).returncode)
