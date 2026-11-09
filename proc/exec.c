/* Copyright 2026 Pebblebed Management Company, LLC. */
/* exec: the thread's exec buffer the dispatcher's sites fill, the
 * embedded image table, the static ELF loader, and the switch of the
 * calling thread to the new image (proc/INVARIANTS.md, "exec is
 * atomic from user space"). Trusted C.
 *
 * Images. An executable is a regular file with an execute bit, found
 * by the file layer's path walk (files/vfs.h, vfs_lookup) and read
 * through its filesystem's `read`: the headers into kernel buffers,
 * each segment's bytes straight into the frames that will hold it.
 *
 * Loading. ET_EXEC for x86-64 with PT_LOAD segments only; each
 * segment's pages get a frame apiece (zeroed, the file's bytes
 * copied), mapped with the segment's permission, readable always,
 * writable or executable but not both; two segments sharing a page
 * must agree on the permission (lld's default layout keeps them
 * apart). The stack is EXEC_STACK_PAGES pages below USER_STACK_TOP,
 * with argc, argv, envp and the auxiliary vector laid out as the SysV
 * ABI has them and the strings above. Everything is built in a fresh
 * space; only when it is complete does the thread take it: the
 * group's other threads are first made to leave, the old space is
 * dropped, and the frame the thread returns to ring 3 through is
 * rewritten to the entry. Any failure before that leaves the old
 * image whole and returns the error. */
#include <stddef.h>
#include "proc/proc.h"
#include "proc/elf.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/space.h"
#include "files/vfs.h"
#include "files/fd.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

#define EXEC_MAX_PAGES   4096                        /* 16 MB of image */

/* --- The exec buffer (threads/thread.h, thread->exec) --------------- */

static struct exec_buf *buf(void)
{
    struct exec_buf *b = this_ccb()->current->exec;
    if (b == NULL)
        panic("exec: thread %lu has no exec buffer", thread_tid(this_ccb()->current));
    return b;
}

void exec_begin(void)
{
    struct exec_buf *b = buf();
    b->used = 0;
    b->path[0] = 0;
}

/* Copy a NUL-terminated user string of at most max bytes (NUL
 * included) a byte at a time through the site, so no byte past the
 * NUL is touched: 0, ERR(EFAULT) on a fault, ERR(E2BIG) without a
 * NUL within max. */
static uint64_t copy_in_str(char *dst, uint64_t src, uint64_t max)
{
    for (uint64_t i = 0; i < max; i++) {
        if (uaccess_copy_in(&dst[i], (const void *)(src + i), 1) != 0)
            return ERR(EFAULT);
        if (dst[i] == 0)
            return 0;
    }
    return ERR(E2BIG);
}

uint64_t exec_path(uint64_t p)
{
    return copy_in_str(buf()->path, p, EXEC_STR_MAX);
}

uint64_t copy_in_word(uint64_t q, uint64_t *w)
{
    return uaccess_copy_in(w, (const void *)q, sizeof *w) != 0 ? ERR(EFAULT) : 0;
}

static uint64_t pack_str(uint64_t slot, uint64_t w)
{
    struct exec_buf *b = buf();
    if (b->used + EXEC_STR_MAX > sizeof b->pack)
        return ERR(E2BIG);
    uint64_t r = copy_in_str(&b->pack[b->used], w, EXEC_STR_MAX);
    if (r != 0)
        return r;
    b->off[slot] = (uint16_t)b->used;
    b->used += strlen(&b->pack[b->used]) + 1;
    return 0;
}

uint64_t exec_arg(uint64_t i, uint64_t w)
{
    return pack_str(i, w);
}

uint64_t exec_env(uint64_t j, uint64_t w)
{
    return pack_str(EXEC_ARGV_MAX + j, w);
}

uint64_t copy_out_word(uint64_t p, uint64_t st)
{
    uint32_t word = (uint32_t)st;                    /* Linux's int status */
    return uaccess_copy_out((void *)p, &word, sizeof word);
}

/* --- The image ------------------------------------------------------ */

/* The executable a path names: a regular file with an execute bit
 * (files/vfs.h), with a reference for the caller. */
static uint64_t image_open(const char *path, struct vnode **out)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup(NULL, path, &v);
    if (IS_ERR(r))
        return r;
    if (!S_ISREG(v->mode) || (v->mode & 0111) == 0 || v->ops->read == NULL) {
        vnode_put(v);
        return ERR(EACCES);
    }
    *out = v;
    return 0;
}

/* Read exactly n bytes at off of the image, or fail. */
static bool image_read(struct vnode *v, uint64_t off, void *buf, uint64_t n)
{
    uint64_t got = v->ops->read(v, off, buf, n);
    return !IS_ERR(got) && got == n;
}

/* --- The loader ----------------------------------------------------- */

struct load {
    struct space *S;
    uint64_t entry;
    uint64_t phdr;                                   /* AT_PHDR, 0 if the headers are not mapped */
    uint64_t phnum, phent;
    uint64_t pages;                                  /* mapped so far, for the bound */
    uint64_t end;                                    /* the highest address of a segment: the heap starts
                                                        at the page above */
};

static uint64_t prot_of(uint32_t pflags)
{
    uint64_t prot = SPACE_PROT_R;
    if (pflags & PF_W)
        prot |= SPACE_PROT_W;
    if (pflags & PF_X)
        prot |= SPACE_PROT_X;
    return prot;
}

/* The frame mapped at page va of L->S, made and mapped with prot if
 * absent; NULL if present with another permission or memory is short. */
static struct frame *page_frame(struct load *L, uintptr_t va, uint64_t prot)
{
    uint64_t have;
    struct frame *f = space_lookup(L->S, va, &have);
    if (f != FRAME_NONE)
        return have == prot ? f : NULL;
    if (L->pages >= EXEC_MAX_PAGES)
        return NULL;
    f = frame_alloc(FRAME_OWNER_USER);
    if (f == FRAME_NONE)
        return NULL;
    memset(frame_virt(f), 0, FRAME_SIZE);
    space_map(L->S, va, f, prot);
    L->pages++;
    return f;
}

/* Copy len bytes of the image from file offset src (or zeros, with
 * no image) to user address va of L->S, page by page, the pages made
 * with prot as needed. */
static bool load_bytes(struct load *L, uintptr_t va, struct vnode *img, uint64_t src, uint64_t len,
                       uint64_t prot)
{
    while (len > 0) {
        uintptr_t page = va & ~(uintptr_t)(PAGE_SIZE - 1);
        uint64_t off = va - page;
        uint64_t n = PAGE_SIZE - off;
        if (n > len)
            n = len;
        struct frame *f = page_frame(L, page, prot);
        if (f == NULL)
            return false;
        if (img != NULL && !image_read(img, src, (uint8_t *)frame_virt(f) + off, n))
            return false;
        va += n;
        len -= n;
        src += n;
    }
    return true;
}

#define ELF_PHNUM_MAX 16                             /* program headers read: a page holds them */

static uint64_t elf_load(struct load *L, struct vnode *img)
{
    uint64_t len = img->size;
    struct elf64_ehdr eh;
    if (len < sizeof eh || !image_read(img, 0, &eh, sizeof eh))
        return ERR(ENOEXEC);
    if (eh.e_ident[0] != 0x7f || eh.e_ident[1] != 'E' || eh.e_ident[2] != 'L' || eh.e_ident[3] != 'F')
        return ERR(ENOEXEC);
    if (eh.e_ident[EI_CLASS] != ELFCLASS64 || eh.e_ident[EI_DATA] != ELFDATA2LSB)
        return ERR(ENOEXEC);
    if (eh.e_type != ET_EXEC || eh.e_machine != EM_X86_64 || eh.e_phentsize != sizeof(struct elf64_phdr))
        return ERR(ENOEXEC);
    if (eh.e_phnum > ELF_PHNUM_MAX || eh.e_phoff > len ||
        (uint64_t)eh.e_phnum * sizeof(struct elf64_phdr) > len - eh.e_phoff)
        return ERR(ENOEXEC);
    struct elf64_phdr *ph = kmalloc(ELF_PHNUM_MAX * sizeof *ph);
    if (ph == NULL)
        return ERR(ENOMEM);
    if (!image_read(img, eh.e_phoff, ph, (uint64_t)eh.e_phnum * sizeof *ph)) {
        kfree(ph);
        return ERR(ENOEXEC);
    }
    L->entry = eh.e_entry;
    L->phnum = eh.e_phnum;
    L->phent = eh.e_phentsize;
    uint64_t r = 0;
    for (unsigned i = 0; i < eh.e_phnum && r == 0; i++) {
        if (ph[i].p_type != PT_LOAD)
            continue;
        if ((ph[i].p_flags & PF_W) && (ph[i].p_flags & PF_X)) {
            r = ERR(ENOEXEC);                        /* W^X */
            break;
        }
        if (ph[i].p_filesz > ph[i].p_memsz || ph[i].p_offset > len || ph[i].p_filesz > len - ph[i].p_offset) {
            r = ERR(ENOEXEC);
            break;
        }
        if (ph[i].p_vaddr >= USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE ||
            ph[i].p_memsz > USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE - ph[i].p_vaddr) {
            r = ERR(ENOEXEC);
            break;
        }
        uint64_t prot = prot_of(ph[i].p_flags);
        if (ph[i].p_vaddr + ph[i].p_memsz > L->end)
            L->end = ph[i].p_vaddr + ph[i].p_memsz;
        if (!load_bytes(L, ph[i].p_vaddr, img, ph[i].p_offset, ph[i].p_filesz, prot) ||
            !load_bytes(L, ph[i].p_vaddr + ph[i].p_filesz, NULL, 0, ph[i].p_memsz - ph[i].p_filesz, prot)) {
            r = ERR(ENOMEM);
            break;
        }
        if (eh.e_phoff >= ph[i].p_offset && eh.e_phoff < ph[i].p_offset + ph[i].p_filesz)
            L->phdr = ph[i].p_vaddr + (eh.e_phoff - ph[i].p_offset);
    }
    kfree(ph);
    if (r != 0)
        return r;
    if (L->entry == 0 || L->entry >= USER_TOP)
        return ERR(ENOEXEC);                         /* ring 3 could not be entered there */
    return 0;
}

/* The initial stack: strings at the top, then the vectors, as the
 * SysV x86-64 ABI lays them out; rsp at argc, 16-byte aligned. */
struct stack_build {
    struct load *L;
    struct frame *frames[EXEC_STACK_PAGES];
    uintptr_t base;
};

static bool stack_write(struct stack_build *sb, uintptr_t va, const void *src, uint64_t len)
{
    while (len > 0) {
        if (va < sb->base || va >= USER_STACK_TOP)
            return false;
        uint64_t idx = (va - sb->base) >> PAGE_SHIFT;
        uint64_t off = va & (PAGE_SIZE - 1);
        uint64_t n = PAGE_SIZE - off;
        if (n > len)
            n = len;
        memcpy((uint8_t *)frame_virt(sb->frames[idx]) + off, src, n);
        va += n;
        src = (const uint8_t *)src + n;
        len -= n;
    }
    return true;
}

static bool stack_word(struct stack_build *sb, uintptr_t va, uint64_t w)
{
    return stack_write(sb, va, &w, sizeof w);
}

static uint64_t build_stack(struct load *L, struct exec_buf *b, uint64_t argc, uint64_t envc, uint64_t *rsp)
{
    struct stack_build sb = { .L = L, .base = USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE };
    for (unsigned i = 0; i < EXEC_STACK_PAGES; i++) {
        sb.frames[i] = page_frame(L, sb.base + i * PAGE_SIZE, SPACE_PROT_W);
        if (sb.frames[i] == NULL)
            return ERR(ENOMEM);
    }
    /* Strings, top down: the packed args and envs, then 16 random bytes. */
    uintptr_t sp = USER_STACK_TOP;
    uint64_t argp[EXEC_ARGV_MAX], envp[EXEC_ARGV_MAX];
    for (uint64_t i = 0; i < argc; i++) {
        const char *s = &b->pack[b->off[i]];
        uint64_t n = strlen(s) + 1;
        sp -= n;
        if (!stack_write(&sb, sp, s, n))
            return ERR(E2BIG);
        argp[i] = sp;
    }
    for (uint64_t i = 0; i < envc; i++) {
        const char *s = &b->pack[b->off[EXEC_ARGV_MAX + i]];
        uint64_t n = strlen(s) + 1;
        sp -= n;
        if (!stack_write(&sb, sp, s, n))
            return ERR(E2BIG);
        envp[i] = sp;
    }
    static const uint8_t random[16] = { 0x50, 0x65, 0x62, 0x62, 0x6c, 0x65, 0x62, 0x65,
                                        0x64, 0x20, 0x55, 0x4e, 0x49, 0x58, 0x21, 0x00 };
    sp -= 16;
    if (!stack_write(&sb, sp, random, 16))
        return ERR(E2BIG);
    uint64_t at_random = sp;
    /* The vectors: argc, argv[argc + 1], envp[envc + 1], auxv pairs. */
    uint64_t auxv[][2] = {
        { AT_PHDR, L->phdr }, { AT_PHENT, L->phent }, { AT_PHNUM, L->phnum },
        { AT_PAGESZ, PAGE_SIZE }, { AT_ENTRY, L->entry }, { AT_RANDOM, at_random },
        { AT_NULL, 0 },
    };
    uint64_t nauxv = sizeof auxv / sizeof auxv[0];
    uint64_t words = 1 + (argc + 1) + (envc + 1) + 2 * nauxv;
    sp &= ~(uintptr_t)15;
    if ((words & 1) != 0)
        sp -= 8;                                     /* argc lands 16-byte aligned */
    sp -= words * 8;
    uintptr_t at = sp;
    bool ok = stack_word(&sb, at, argc);
    at += 8;
    for (uint64_t i = 0; i < argc; i++, at += 8)
        ok = ok && stack_word(&sb, at, argp[i]);
    ok = ok && stack_word(&sb, at, 0);
    at += 8;
    for (uint64_t i = 0; i < envc; i++, at += 8)
        ok = ok && stack_word(&sb, at, envp[i]);
    ok = ok && stack_word(&sb, at, 0);
    at += 8;
    for (uint64_t i = 0; i < nauxv; i++, at += 16) {
        ok = ok && stack_word(&sb, at, auxv[i][0]);
        ok = ok && stack_word(&sb, at + 8, auxv[i][1]);
    }
    if (!ok)
        return ERR(E2BIG);
    *rsp = sp;
    return 0;
}

/* Build the buffer's image in a fresh space and make it the calling
 * thread's: the one place a thread's space changes after creation
 * besides the HAL's install (threads/INVARIANTS.md). The frame the
 * thread will enter ring 3 through is f: the syscall's frame at the
 * stack top for an execve, a local of init's first thread. */
static uint64_t exec_into(uint64_t argc, uint64_t envc, struct trap_frame *f)
{
    struct thread *t = this_ccb()->current;
    struct proc *p = t->proc;
    struct exec_buf *b = buf();
    if (p == NULL)
        return ERR(EPERM);
    struct vnode *img = NULL;
    uint64_t r = image_open(b->path, &img);
    if (IS_ERR(r))
        return r;
    struct load L = { 0 };
    L.S = space_create();
    if (L.S == NULL) {
        vnode_put(img);
        return ERR(ENOMEM);
    }
    r = elf_load(&L, img);
    vnode_put(img);
    uint64_t rsp = 0;
    if (r == 0)
        r = build_stack(&L, b, argc, envc, &rsp);
    if (r != 0) {
        space_put(L.S);
        return r;
    }
    /* The point of no return: the other threads leave, the old space
     * goes, the frame is rewritten. */
    proc_exec_sole_thread(p);
    struct space *old = p->space;
    p->space = L.S;
    t->space = L.S;                                  /* installed on the return to ring 3 */
    space_put(old);                                  /* evicts this CPU's lazy root; we stay in the kernel */
    p->brk_start = p->brk = (L.end + PAGE_SIZE - 1) & ~(uint64_t)(PAGE_SIZE - 1);
    p->mmap_next = USER_MMAP_TOP;
    p->mmap_pages = 0;
    p->nreserve = 0;
    adaptive_acquire(&proc_lock);                    /* dispositions back to the default, SIG_IGN kept */
    p->did_exec = 1;                                 /* setpgid on this group is its own affair now */
    for (unsigned i = 0; i < NSIG; i++) {
        if (p->sig[i].handler != SIG_IGN)
            p->sig[i].handler = SIG_DFL;
        p->sig[i].flags = p->sig[i].restorer = p->sig[i].mask = 0;
    }
    adaptive_release(&proc_lock);
    t->fs_base = 0;
    t->clear_child_tid = 0;
    t->alt_sp = t->alt_size = 0;
    fdtable_close_exec(p->files);                    /* the descriptors marked close-on-exec go */
    fpu_area_init(t->fpu);                           /* the image starts with the reset state */
    memset(f, 0, sizeof *f);
    f->rip = L.entry;
    f->rsp = rsp;
    f->cs = USER_CS;
    f->ss = USER_SS;
    f->rflags = RFLAGS_USER;
    proc_vfork_release(p);
    return 0;
}

uint64_t sys_exec_image(uint64_t argc, uint64_t envc)
{
    return exec_into(argc, envc, user_frame(this_ccb()->current));
}

/* The kernel's exec for init: the buffer filled by the kernel with
 * argv {name} and the environment the reference kernel gives its
 * init, HOME=/ and TERM=linux, then the same path into the caller's
 * frame f (a local: the thread is running on its stack, so the top
 * is not free), which the caller enters ring 3 through
 * (user_return_to). */
uint64_t exec_image_kernel(const char *name, struct trap_frame *f)
{
    static const char *const env[] = { "HOME=/", "TERM=linux" };
    struct exec_buf *b = buf();
    exec_begin();
    uint64_t n = strlen(name) + 1;
    if (n > EXEC_STR_MAX)
        return ERR(E2BIG);
    memcpy(b->path, name, n);
    memcpy(b->pack, name, n);
    b->off[0] = 0;
    b->used = n;
    for (unsigned i = 0; i < 2; i++) {
        uint64_t len = strlen(env[i]) + 1;
        memcpy(&b->pack[b->used], env[i], len);
        b->off[EXEC_ARGV_MAX + i] = (uint16_t)b->used;
        b->used += len;
    }
    return exec_into(1, 2, f);
}
