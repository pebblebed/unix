/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Read-only proc. A walk owns its link text. An open owns its
 * snapshot, including for getdents, which runs under pos_lock. */
#include <stddef.h>
#include "files/procfs.h"
#include "files/vfs.h"
#include "files/fd.h"
#include "files/epoll.h"
#include "files/ifs_prims.h"
#include "files/pack_prims.h"
#include "files/pipe_prims.h"
#include "files/tmpfs.h"
#include "proc/proc_table.h"
#include "proc/proc_table_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/smp.h"
#include "memory_management/slab_alloc/slab.h"
#include "devices/tty/tty.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "vm/space.h"
#include "lib/string.h"

enum kind { ROOT, SELF, CPUINFO, MEMINFO, MOUNTS, PID, EXE, MAPS, STATUS, STAT, CMDLINE, COMM, TASK, FD, TID, TSTATUS, LINK };
static const char *const names[] = {
    [SELF] = "self", [CPUINFO] = "cpuinfo", [MEMINFO] = "meminfo",
    [MOUNTS] = "mounts", [EXE] = "exe", [MAPS] = "maps", [STATUS] = "status",
    [STAT] = "stat", [CMDLINE] = "cmdline", [COMM] = "comm", [TASK] = "task",
    [FD] = "fd", [TSTATUS] = "status",
};

struct node {
    struct vnode v;
    struct vnode *parent;
    enum kind kind;
    uint64_t pid, fd, flags;
    char text[PATH_MAX_KERNEL];
};

static const struct vnode_ops ops;

/* Five low bits for the entry kind and ten for a descriptor.
 * Stable numbers let a reverse walk identify a fresh lookup. */
_Static_assert(LINK < 32 && FD_MAX <= 1024, "proc inode fields");
static uint64_t ino(enum kind k, uint64_t pid, uint64_t fd)
{
    return 1 + (pid << 15) + (fd << 5) + k;
}

static uint32_t mode(enum kind k)
{
    switch (k) {
    case ROOT: case PID: case FD: case TASK: case TID: return S_IFDIR | 0555;
    case SELF: case EXE: return S_IFLNK | 0777;
    case LINK: return S_IFLNK | 0700;
    default: return S_IFREG | 0444;
    }
}

static uint64_t digits(char *s, uint64_t x, unsigned base, unsigned width)
{
    char rev[21];
    unsigned n = 0;
    do {
        rev[n++] = "0123456789abcdef"[x % base];
        x /= base;
    } while (x || n < width);
    for (unsigned i = 0; i < n; i++)
        s[i] = rev[n - i - 1];
    s[n] = 0;
    return n;
}

static bool number(const char *s, uint64_t len, uint64_t *out)
{
    if (!len || (len > 1 && s[0] == '0'))
        return false;
    uint64_t x = 0;
    for (uint64_t i = 0; i < len; i++) {
        unsigned d = s[i] - '0';
        if (d > 9 || x > (UINT64_MAX - d) / 10)
            return false;
        x = x * 10 + d;
    }
    *out = x;
    return true;
}

/* A tmpfs regular file has no parent word. Find a live name under
 * the name lock, keeping the traversal off the kernel stack. Each
 * descent costs at least two path bytes. */
static uint64_t tmp_name(struct vnode *v, char *path)
{
    struct tmpfs *tf = v->mnt->priv;
    struct tmpfs_ent **stack = kmalloc(PATH_MAX_KERNEL / 2 * sizeof *stack);
    if (!stack)
        return ERR(ENOMEM);
    unsigned depth = 0;
    uint64_t end = strlen(path), r = ERR(ENOENT);
    adaptive_acquire(&tf->lock);
    struct tmpfs_ent *e = tf->rootn->dir.head;
    while (e || depth) {
        if (!e) {
            e = stack[--depth];
            end -= e->namelen + 1;
        } else if (end + 1 + e->namelen < PATH_MAX_KERNEL) {
            struct tmpfs_node *child = tmpfs_nd(e->node);
            if (&child->v == v || child->state == TMPFS_LIVE) {
                path[end++] = '/';
                memcpy(path + end, e->name, e->namelen);
                end += e->namelen;
                if (&child->v == v) {
                    path[end] = 0;
                    r = 0;
                    break;
                }
                stack[depth++] = e;
                e = child->dir.head;
                continue;
            }
        }
        e = e->next;
    }
    adaptive_release(&tf->lock);
    kfree(stack);
    return r;
}

/* vfs_path_of walks "..", which requires a directory. Append the
 * leaf separately. No filesystem lock crosses the reverse walk. */
static uint64_t pathname(struct vnode *v, char *path)
{
    if (!v || !v->mnt)
        return ERR(ENOENT);
    if (S_ISDIR(v->mode)) {
        uint64_t r = vfs_path_of(v, path, PATH_MAX_KERNEL);
        return IS_ERR(r) ? r : 0;
    }
    if (tmpfs_owns(v->mnt)) {
        uint64_t r = vfs_path_of(v->mnt->root, path, PATH_MAX_KERNEL);
        return IS_ERR(r) ? r : tmp_name(v, path);
    }
    struct vnode *dir;
    const char *name;
    char num[21];
    if (v->ops == &ops) {
        struct node *n = (struct node *)v;
        dir = n->parent;
        if (n->kind == LINK) {
            digits(num, n->fd, 10, 0);
            name = num;
        } else
            name = names[n->kind];
    } else if (!strncmp(v->mnt->fs->name, "devpts", 7)) {
        dir = v->mnt->root;
        digits(num, vnode_minor(v), 10, 0);
        name = vnode_major(v) == 5 ? "ptmx" : num;
    } else if (!strncmp(v->mnt->fs->name, "initramfs", 10)) {
        struct inode *i = (struct inode *)v;
        dir = &i->parent->v;
        name = i->name;
    } else
        return ERR(ENOENT);
    uint64_t r = vfs_path_of(dir, path, PATH_MAX_KERNEL);
    if (IS_ERR(r))
        return r;
    uint64_t end = r - 1;
    if (end > 1)
        path[end++] = '/';
    if (end + strlen(name) >= PATH_MAX_KERNEL)
        return ERR(ENAMETOOLONG);
    memcpy(path + end, name, strlen(name) + 1);
    return 0;
}

static uint64_t fd_target(struct file *f, char *path)
{
    if (f->v)
        return pathname(f->v, path);
    bool poll = epoll_of(f) != NULL;
    if (poll || (f->flags & FILE_WHOLE)) {
        const char *s = poll ? "anon_inode:[eventpoll]" : "anon_inode:[eventfd]";
        memcpy(path, s, strlen(s) + 1);
    } else {
        const char *s = f->ops->sock ? "socket:[" : "pipe:[";
        uint64_t id = f->serial;
        if (!f->ops->sock) {
            if (!f->ops->call_begin)
                return ERR(ENOENT);
            /* Both pipe ends share the ring for their entire lives. */
            id = frame_index(((struct pipe *)f->priv)->ring_frame);
        }
        uint64_t len = strlen(s);
        memcpy(path, s, len);
        len += digits(path + len, id, 10, 0);
        path[len++] = ']';
        path[len] = 0;
    }
    return 0;
}

/* proc_lock held. The exec handoff is bracketed in proc/proc.c. */
static struct mm *pin_mm(struct proc *p)
{
    return !p->replacing_mm && p->mm ? mm_get(p->mm) : NULL;
}

static uint64_t resolve_node(struct node *n)
{
    if (n->kind == SELF) {
        struct proc *p = me_proc();
        if (!p)
            return ERR(ENOENT);
        digits(n->text, p->pid, 10, 0);
        return 0;
    }
    adaptive_acquire(&proc_lock);
    struct proc *p = proc_table_find(n->pid);
    if (!p) {
        adaptive_release(&proc_lock);
        return ERR(ENOENT);
    }
    struct mm *m = n->kind == EXE ? pin_mm(p) : NULL;
    struct fdtable *t = n->kind == LINK && p->files ? fdtable_get(p->files) : NULL;
    adaptive_release(&proc_lock);
    if (n->kind == LINK) {
        if (!t)
            return ERR(ENOENT);
        struct file *f = fd_lookup(t, n->fd);
        fdtable_put(t);
        if (!f)
            return ERR(ENOENT);
        uint64_t r = fd_target(f, n->text);
        file_put(f);
        return r;
    }
    if (n->kind == EXE) {
        if (!m)
            return ERR(ENOENT);
        struct vnode *exe = m->exe ? vnode_get(m->exe) : NULL;
        mm_put(m);
        uint64_t r = pathname(exe, n->text);
        if (exe)
            vnode_put(exe);
        return r;
    }
    return 0;
}

static void release_node(struct vnode *v)
{
    struct node *n = (struct node *)v;
    if (n->parent)
        vnode_put(n->parent);
    kfree(n);
}

static uint64_t make_node(struct mount *mnt, struct vnode *parent, enum kind k,
                          uint64_t pid, uint64_t fd, struct vnode **out)
{
    struct node *n = kmalloc(sizeof *n);
    if (!n)
        return ERR(ENOMEM);
    *n = (struct node){ .kind = k, .pid = pid, .fd = fd,
        .v = { .ops = &ops, .mnt = mnt, .mode = mode(k), .ino = ino(k, pid, fd),
               .refs = 1, .nlink = S_ISDIR(mode(k)) ? 2 : 1 } };
    if (k == SELF || pid) {
        uint64_t r = resolve_node(n);
        if (r) {
            kfree(n);
            return r;
        }
    }
    if (S_ISLNK(n->v.mode)) {
        n->v.link = n->text;
        n->v.size = strlen(n->text);
    }
    if (parent)
        n->parent = vnode_get(parent);
    *out = &n->v;
    return 0;
}

/* Some images supply a static mount table for tools such as df.
 * The covered directory stays pinned and the archive is immutable.
 * Never consult another live filesystem through a covered vnode. */
static const struct inode *mount_list(struct mount *m)
{
    struct vnode *dir = m->covered;
    if (!dir || strncmp(dir->mnt->fs->name, "initramfs", 10))
        return NULL;
    struct vnode *v = ifs_find(dir, "mounts", 6);
    return v && S_ISREG(v->mode) ? (const struct inode *)v : NULL;
}

static enum kind last_named(struct node *d)
{
    if (d->kind == ROOT)
        return mount_list(d->v.mnt) ? MOUNTS : MEMINFO;
    if (d->kind == TID)
        return TSTATUS;
    return d->kind == PID ? FD : d->kind;
}

static uint64_t lookup(struct vnode *dir, const char *s, uint64_t len, struct vnode **out)
{
    struct node *d = (struct node *)dir;
    if (len == 2 && !memcmp(s, "..", 2)) {
        *out = vnode_get(d->parent ? d->parent : dir);
        return 0;
    }
    enum kind last = last_named(d);
    for (enum kind k = d->kind + 1; k <= last; k++)
        if (strlen(names[k]) == len && !memcmp(s, names[k], len))
            return make_node(dir->mnt, dir, k, d->pid, 0, out);
    uint64_t x;
    if (number(s, len, &x)) {
        if (d->kind == ROOT && x)
            return make_node(dir->mnt, dir, PID, x, 0, out);
        if (d->kind == TASK && x == d->pid)
            return make_node(dir->mnt, dir, TID, x, 0, out);
        if (d->kind == FD && x < FD_MAX)
            return make_node(dir->mnt, dir, LINK, d->pid, x, out);
    }
    return ERR(ENOENT);
}

static uint64_t readlink(struct vnode *v, char *buf, uint64_t n)
{
    if (n > v->size)
        n = v->size;
    memcpy(buf, v->link, n);
    return n;
}

/* Slab-sized pieces let a large maps or descriptor list grow without
 * a fixed truncation point. The file's last put covers failed opens. */
struct piece {
    struct piece *next;
    unsigned char data[KMALLOC_MAX - sizeof(void *)];
};

struct snapshot {
    struct piece *head, *tail;
    uint64_t len;
    bool failed;
};

#define PIECE sizeof(((struct piece *)0)->data)

static void append(struct snapshot *s, const void *src, uint64_t len)
{
    const unsigned char *p = src;
    while (len && !s->failed) {
        uint64_t off = s->len % PIECE;
        if (!off) {
            struct piece *b = kmalloc(sizeof *b);
            if (!b) {
                s->failed = true;
                return;
            }
            b->next = NULL;
            if (s->tail)
                s->tail->next = b;
            else
                s->head = b;
            s->tail = b;
        }
        uint64_t k = len < PIECE - off ? len : PIECE - off;
        memcpy(s->tail->data + off, p, k);
        s->len += k;
        p += k;
        len -= k;
    }
}

static uint64_t copy_bytes(struct snapshot *s, uint64_t off, void *dst, uint64_t len)
{
    if (off >= s->len)
        return 0;
    if (len > s->len - off)
        len = s->len - off;
    struct piece *b = s->head;
    while (off >= PIECE) {
        off -= PIECE;
        b = b->next;
    }
    for (uint64_t done = 0; done < len; b = b->next) {
        uint64_t k = len - done < PIECE - off ? len - done : PIECE - off;
        memcpy((char *)dst + done, b->data + off, k);
        done += k;
        off = 0;
    }
    return len;
}

static void free_pieces(struct snapshot *s)
{
    while (s->head) {
        struct piece *b = s->head;
        s->head = b->next;
        kfree(b);
    }
}

static void release_file(struct file *f)
{
    struct snapshot *s = f->priv;
    if (s) {
        free_pieces(s);
        kfree(s);
    }
}

static void emit(struct snapshot *s, const char *str)
{
    append(s, str, strlen(str));
}

static void decimal(struct snapshot *s, uint64_t x)
{
    char buf[21];
    append(s, buf, digits(buf, x, 10, 0));
}

static void hex(struct snapshot *s, uint64_t x, unsigned width)
{
    char buf[21];
    append(s, buf, digits(buf, x, 16, width));
}

static void cpuinfo(struct snapshot *s)
{
    struct cpuid_regs id = cpuid(0, 0);
    char vendor[13] = {0}, model[49] = "x86_64";
    memcpy(vendor, &id.ebx, 4);
    memcpy(vendor + 4, &id.edx, 4);
    memcpy(vendor + 8, &id.ecx, 4);
    if (cpuid(0x80000000, 0).eax >= 0x80000004)
        for (unsigned i = 0; i < 3; i++) {
            struct cpuid_regs part = cpuid(0x80000002 + i, 0);
            memcpy(model + 16 * i, &part, 16);
        }
    uint64_t online = smp_online();
    for (uint64_t i = 0; i < online; i++) {
        emit(s, "processor\t: ");
        decimal(s, i);
        emit(s, "\nvendor_id\t: ");
        emit(s, vendor);
        emit(s, "\nmodel name\t: ");
        emit(s, model);
        emit(s, "\n\n");
    }
}

static void meminfo(struct snapshot *s)
{
    uint64_t free = __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) * (FRAME_SIZE / 1024);
    emit(s, "MemTotal:       ");
    decimal(s, frame_total * (FRAME_SIZE / 1024));
    emit(s, " kB\nMemFree:        ");
    decimal(s, free);
    emit(s, " kB\nMemAvailable:   ");
    decimal(s, free);
    emit(s, " kB\n");
}

/* Linux 6.12 x86-64 UAPI. Name both alignment gaps so every byte
 * copied to scratch is initialized. */
struct linux_sysinfo {
    int64_t uptime;
    uint64_t loads[3], totalram, freeram, sharedram, bufferram, totalswap, freeswap;
    uint16_t procs, pad;
    uint32_t align;
    uint64_t totalhigh, freehigh;
    uint32_t mem_unit, tail;
};

_Static_assert(sizeof(struct linux_sysinfo) == SYSINFO_LEN && SYSINFO_LEN <= SCRATCH_LEN &&
               offsetof(struct linux_sysinfo, totalram) == 32 &&
               offsetof(struct linux_sysinfo, freeram) == 40 &&
               offsetof(struct linux_sysinfo, procs) == 80 &&
               offsetof(struct linux_sysinfo, totalhigh) == 88 &&
               offsetof(struct linux_sysinfo, mem_unit) == 104, "sysinfo ABI");

uint64_t sys_sysinfo(void)
{
    uint64_t ns = clock_ns(CLOCK_BOOTTIME);
    struct linux_sysinfo info = {
        .uptime = ns / 1000000000 + (ns % 1000000000 != 0),
        .totalram = (uint64_t)frame_total * PAGE_SIZE,
        .freeram = (uint64_t)__atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) * PAGE_SIZE,
        .mem_unit = 1,
    };
    adaptive_acquire(&proc_lock);
    for (struct proc *p = all_procs; p; p = p->next_all)
        if (p->state == PROC_LIVE) {
            uint64_t n = p->nthreads;
            uint64_t room = UINT16_MAX - info.procs;
            info.procs += (uint16_t)(n < room ? n : room);
        }
    adaptive_release(&proc_lock);
    memcpy(ucopy_scratch(), &info, sizeof info);
    return 0;
}

/* Sample scheduler states while membership is stable. */
static const char *process_state(struct proc *p)
{
    if (p->state == PROC_ZOMBIE)
        return "Z (zombie)";
    if (p->stopped)
        return "T (stopped)";
    for (struct thread *t = p->threads; t; t = t->group_next)
        if (__atomic_load_n(&t->state, __ATOMIC_RELAXED) != THREAD_BLOCKED)
            return "R (running)";
    return "S (sleeping)";
}

static void memory_usage(struct mm *m, uint64_t *bytes, uint64_t *rss)
{
    adaptive_acquire(&m->lock);
    for (struct vma *v = m->head; v; v = v->next) {
        *bytes += v->end - v->va;
        uintptr_t a = v->va;
        while ((a = space_next_mapped(m->space, a, v->end)) < v->end) {
            uint64_t prot;
            struct frame *f = space_lookup(m->space, a, &prot);
            if (f && f != space_zero_frame_made())
                (*rss)++;
            a += PAGE_SIZE;
        }
    }
    adaptive_release(&m->lock);
}

static uint64_t process_info(struct snapshot *s, uint64_t pid, enum kind kind)
{
    adaptive_acquire(&proc_lock);
    struct proc *p = proc_table_find(pid);
    if (!p) {
        adaptive_release(&proc_lock);
        return ERR(ENOENT);
    }
    uint64_t parent = p->parent ? p->parent->pid : 0;
    struct credentials c = p->cred;
    uint64_t threads = p->nthreads;
    const char *state = process_state(p);
    uint64_t pgid = p->pgid, sid = p->sid;
    uint32_t tty = p->ctty ? p->ctty->dev : 0;
    uint64_t fg = tty ? p->ctty->pgrp : 0;
    char name[sizeof p->comm];
    memcpy(name, p->comm, sizeof name);
    struct mm *m = kind == STAT ? pin_mm(p) : NULL;
    adaptive_release(&proc_lock);

    uint64_t bytes = 0, rss = 0;
    if (m) {
        memory_usage(m, &bytes, &rss);
        mm_put(m);
    }
    size_t len = strlen(name);
    if (kind == COMM) {
        append(s, name, len);
        append(s, "\n", 1);
        return 0;
    }
    if (kind == CMDLINE) {
        /* No saved argv. Return one NUL-terminated comm. */
        if (*state != 'Z') {
            append(s, name, len);
            append(s, "", 1);
        }
        return 0;
    }
    if (kind == STAT) {
        /* Index by Linux field number. Untracked counters are zero. */
        uint64_t fields[53] = {
            [4] = parent, [5] = pgid, [6] = sid,
            [7] = tty, [8] = fg,
            [18] = 20, [20] = threads, [23] = bytes, [24] = rss,
            [25] = UINT64_MAX, [38] = SIGCHLD,
        };
        decimal(s, pid);
        emit(s, " (");
        append(s, name, len);
        emit(s, ") ");
        append(s, state, 1);
        for (unsigned i = 4; i <= 52; i++) {
            emit(s, " ");
            if (i == 8 && !fg)
                emit(s, "-1");
            else
                decimal(s, fields[i]);
        }
        emit(s, "\n");
        return 0;
    }
    emit(s, "Name:\t");
    for (unsigned i = 0; i < len; i++) {
        if (name[i] == '\n')
            emit(s, "\\n");
        else if (name[i] == '\\')
            emit(s, "\\\\");
        else
            append(s, name + i, 1);
    }
    emit(s, "\nState:\t");
    emit(s, state);
    emit(s, "\nTgid:\t");
    decimal(s, pid);
    emit(s, "\nPid:\t");
    decimal(s, pid);
    emit(s, "\nPPid:\t");
    decimal(s, parent);
    uint32_t ids[] = { c.ruid, c.euid, c.suid, c.euid, c.rgid, c.egid, c.sgid, c.egid };
    for (unsigned i = 0; i < 8; i++) {
        emit(s, i == 0 ? "\nUid:\t" : i == 4 ? "\nGid:\t" : "\t");
        decimal(s, ids[i]);
    }
    emit(s, "\nGroups:\t");
    for (unsigned i = 0; i < c.ngroups; i++) {
        decimal(s, c.groups[i]);
        emit(s, " ");
    }
    emit(s, "\nThreads:\t");
    decimal(s, threads);
    emit(s, "\n");
    return 0;
}

static void mapping(struct snapshot *s, const struct vma *v)
{
    struct vnode *file = v->vn;
    uint64_t dev = file && file->mnt ? file->mnt->dev : 0;
    hex(s, v->va, 8);
    emit(s, "-");
    hex(s, v->end, 8);
    char perm[] = { ' ', v->prot & PROT_READ ? 'r' : '-', v->prot & PROT_WRITE ? 'w' : '-',
                    v->prot & PROT_EXEC ? 'x' : '-', v->flags & MAP_SHARED ? 's' : 'p', ' ' };
    append(s, perm, sizeof perm);
    hex(s, v->file_off, 8);
    emit(s, " ");
    hex(s, dev >> 8, 2);
    emit(s, ":");
    hex(s, dev & 255, 2);
    emit(s, " ");
    decimal(s, file ? file->ino : 0);
    if (v->flags & VMA_STACK)
        emit(s, " [stack]");
    else if (v->flags & VMA_HEAP)
        emit(s, " [heap]");
    else if (file) {
        char path[PATH_MAX_KERNEL];
        if (pathname(file, path))
            emit(s, " (deleted)");
        else {
            emit(s, " ");
            for (char *c = path; *c; c++)
                if (*c == '\n')
                    emit(s, "\\012");
                else
                    append(s, c, 1);
        }
    }
    emit(s, "\n");
}

static uint64_t maps(struct snapshot *s, uint64_t pid)
{
    adaptive_acquire(&proc_lock);
    struct proc *p = proc_table_find(pid);
    struct mm *m = p ? pin_mm(p) : NULL;
    adaptive_release(&proc_lock);
    if (!m)
        return ERR(ENOENT);

    struct vma *head = NULL, **tail = &head;
    uint64_t r = 0;
    adaptive_acquire(&m->lock);
    for (struct vma *v = m->head; v; v = v->next) {
        *tail = vma_copy(v);
        if (!*tail) {
            r = ERR(ENOMEM);
            break;
        }
        tail = &(*tail)->next;
    }
    adaptive_release(&m->lock);
    for (struct vma *v = head; v && !r && !s->failed; v = v->next)
        mapping(s, v);
    vma_drain(head);
    mm_put(m);
    return r;
}

static uint64_t directory(struct snapshot *s, struct node *d)
{
    if (d->kind == ROOT) {
        /* Grow outside proc_lock and retry the snapshot if needed. */
        _Static_assert(PIECE % sizeof(uint64_t) == 0, "whole pids");
        for (;;) {
            struct piece *b = kmalloc(sizeof *b);
            if (!b)
                return ERR(ENOMEM);
            b->next = s->head;
            s->head = b;
            s->len = 0;
            adaptive_acquire(&proc_lock);
            struct proc *p = all_procs;
            for (; p && b; p = p->next_all) {
                memcpy(b->data + s->len % PIECE, &p->pid, sizeof p->pid);
                s->len += sizeof p->pid;
                if (!(s->len % PIECE))
                    b = b->next;
            }
            bool complete = !p;
            adaptive_release(&proc_lock);
            if (complete)
                return 0;
        }
    }
    adaptive_acquire(&proc_lock);
    struct proc *p = proc_table_find(d->pid);
    if (!p) {
        adaptive_release(&proc_lock);
        return ERR(ENOENT);
    }
    struct fdtable *t = d->kind == FD && p->files ? fdtable_get(p->files) : NULL;
    adaptive_release(&proc_lock);
    if (d->kind == TASK)
        append(s, &d->pid, sizeof d->pid);
    if (t) {
        adaptive_acquire(&t->lock);
        for (uint64_t i = 0; i < t->size; i++)
            if (t->slots[i].file)
                append(s, &i, sizeof i);
        adaptive_release(&t->lock);
        fdtable_put(t);
    }
    return 0;
}

static uint64_t open_file(struct file *f)
{
    struct node *n = (struct node *)f->v;
    struct snapshot *s = kmalloc(sizeof *s);
    if (!s)
        return ERR(ENOMEM);
    *s = (struct snapshot){0};
    f->priv = s;
    uint64_t r = 0;
    switch (n->kind) {
    case CPUINFO: cpuinfo(s); break;
    case MEMINFO: meminfo(s); break;
    case MOUNTS: {
        const struct inode *table = mount_list(f->v->mnt);
        if (!table)
            return ERR(ENOENT);
        append(s, table->data, table->v.size);
        break;
    }
    case TSTATUS: case STAT: case COMM: case CMDLINE: case STATUS: r = process_info(s, n->pid, n->kind); break;
    case MAPS: r = maps(s, n->pid); break;
    default: r = directory(s, n); break;
    }
    return s->failed ? ERR(ENOMEM) : r;
}

static uint64_t read_file(struct file *f, void *buf, uint64_t len)
{
    uint64_t *pos = file_pos_word(f);
    uint64_t n = copy_bytes(f->priv, *pos, buf, len);
    *pos += n;
    return n;
}

/* Fixed names come first. The snapshot holds just the numeric tail.
 * vfs_path_of also calls readdir directly, without a positioned file. */
static bool entry(struct node *d, struct snapshot *s, uint64_t pos, struct kdirent *de)
{
    const char *name;
    char num[21];
    if (pos < 2) {
        name = pos ? ".." : ".";
        de->ino = pos && d->parent ? d->parent->ino : d->v.ino;
        de->type = DT_DIR;
    } else {
        uint64_t count = last_named(d) - d->kind;
        uint64_t pid = d->pid, fd = 0;
        enum kind k;
        pos -= 2;
        if (pos < count) {
            k = d->kind + 1 + pos;
            name = names[k];
        } else {
            pos -= count;
            if (!s || pos >= s->len / sizeof(uint64_t))
                return false;
            uint64_t x;
            copy_bytes(s, pos * sizeof x, &x, sizeof x);
            if (d->kind == ROOT) {
                k = PID;
                pid = x;
            } else if (d->kind == TASK) {
                k = TID;
            } else {
                k = LINK;
                fd = x;
            }
            digits(num, x, 10, 0);
            name = num;
        }
        de->ino = ino(k, pid, fd);
        de->type = mode(k) >> 12;
    }
    de->namelen = strlen(name);
    memcpy(de->name, name, de->namelen + 1);
    return true;
}

static uint64_t read_dir(struct file *f, void *buf, uint64_t len)
{
    struct kdirent de;
    uint64_t done = 0;
    while (entry((struct node *)f->v, f->priv, f->pos, &de)) {
        uint64_t k = dirent_pack(buf, done, len, de.ino, f->pos + 1, de.type, de.name, de.namelen);
        if (!k)
            return done ? done : ERR(EINVAL);
        done += k;
        f->pos++;
    }
    return done;
}

static uint64_t readdir(struct vnode *v, uint64_t *pos, struct kdirent *de)
{
    struct node *d = (struct node *)v;
    struct snapshot s = {0};
    uint64_t r = directory(&s, d);
    if (!r)
        r = s.failed ? ERR(ENOMEM) : entry(d, &s, *pos, de);
    free_pieces(&s);
    if (r == 1)
        (*pos)++;
    return r;
}

static uint64_t read_isdir(struct file *f, void *buf, uint64_t len)
{
    (void)f; (void)buf; (void)len;
    return ERR(EISDIR);
}

static const struct file_ops reg_ops = {
    .open = open_file, .read = read_file, .lseek = vfs_regfile_lseek, .release = release_file,
};

static const struct file_ops dir_ops = {
    .open = open_file, .read = read_isdir, .readdir = read_dir,
    .lseek = vfs_regfile_lseek, .release = release_file,
};

static const struct vnode_ops ops = {
    .lookup = lookup, .readlink = readlink, .readdir = readdir, .release = release_node,
    .reg_fops = &reg_ops, .dir_fops = &dir_ops,
};

static uint64_t mount_proc(struct mount *m, const void *src, uint64_t len, struct vnode **out)
{
    uint64_t r = make_node(m, NULL, ROOT, 0, 0, out);
    if (!r) {
        m->rdonly = 1;
        struct node *root = (struct node *)*out;
        root->flags = ST_RDONLY | (len == sizeof(uint64_t) ? *(const uint64_t *)src : ST_RELATIME);
    }
    return r;
}

static uint64_t busy(struct mount *m)
{
    /* Each descendant keeps its parent. Only the mount and the
     * unmounter may hold the root when the mount is removed. */
    return __atomic_load_n(&m->root->refs, __ATOMIC_ACQUIRE) != 2;
}

static uint64_t statfs(struct vnode *v, struct kstatfs *st)
{
    st->type = PROC_SUPER_MAGIC;
    st->bsize = 1024;
    st->namelen = NAME_MAX;
    st->flags = ((struct node *)v->mnt->root)->flags;
    return 0;
}

static uint64_t user_mount(struct vnode *at, const struct mount_options *opts)
{
    return S_ISDIR(at->mode) ? vfs_mount("proc", &opts->stflags, sizeof opts->stflags, at) : ERR(ENOTDIR);
}

void procfs_register(void)
{
    static const struct fs_ops fsops = {
        .user_mount = user_mount, .mount = mount_proc, .busy = busy, .statfs = statfs,
    };
    static struct fs_type type = { .name = "proc", .ops = &fsops, .no_cover = true };
    fs_register(&type);
}
