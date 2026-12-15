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
 * Loading. The walk of the image, every check of what it says and
 * all the arithmetic on its fields are exec_elf_load (exec_load.c,
 * emitted from exec_load.lean, where they are proved for every
 * image); this file has its primitives, which read the image and
 * make the pages. ET_EXEC for x86-64 with PT_LOAD segments only,
 * placed as Linux's mappings place them: each segment's file pages
 * are whole pages of the file (zero past its end), then zero pages
 * to its memory size, with the segment's permission, readable
 * always, writable or executable but not both; a later segment's
 * pages replace an earlier one's. The zero pages (the .bss) take no
 * frame at exec: each maps the one zero frame, copy-on-write if the
 * segment is writable, so a page's first write gives it a frame of
 * its own (vm/space.c, space_fault) and a read shares the zeros. An image whose segments cannot be
 * placed kills the caller with SIGSEGV, as there. The stack is EXEC_STACK_PAGES pages below USER_STACK_TOP,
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
#include "proc/exec_load_prims.h"
#include "proc/exec_stack_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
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
#include "files/wcount.h"
#include "files/fd.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

/* An image's two page bounds (proc/exec_load.lean's header). The
 * frames exec makes: the pages filled from the file, the tails and
 * the stack. The zero pages, which take no frame until written but a
 * page table's entry each: what bounds the tables an image's .bss
 * takes, as Linux's overcommit bounds a private writable mapping.
 *
 * EXEC_MAX_PAGES is 8192 (PLAN.md, n1k2; it was 4096): a Go program
 * of a network stack and Nebula (user/go/netd) is 4382 file pages as
 * Go builds it and the judge (user/t_bigro.c) 5129, so twice the
 * first. The file's pages are copied, not mapped from the initramfs
 * in place (newc aligns a file's data to four bytes, not a page, and
 * the archive's frames are in no allocator's hands), so the bound is
 * on what one exec may hold before the old image goes: both are
 * alive until the switch, and the frames are the frame pool's. The
 * copy is EXEC_MAX_PAGES page steps, each a frame_alloc, a lookup
 * and a map under the new space's lock, and a fill by the file's
 * read with no lock; nothing is held from one page to the next and
 * the thread may be preempted throughout, so no section and no
 * masked stretch grows with it (arch/x86_64/INVARIANTS.md,
 * Constants), only the execve's own time. */
#define EXEC_MAX_PAGES       8192                    /* 32 MB of frames */
#define EXEC_ZERO_MAX_PAGES  65536                   /* 256 MB of zero pages: 128 page tables */

/* --- The exec buffer (threads/thread.h, thread->exec) --------------- */

static struct exec_buf *buf(void)
{
    struct exec_buf *b = thread_self()->exec;
    if (b == NULL)
        panic("exec: thread %lu has no exec buffer", thread_tid(thread_self()));
    return b;
}

void exec_begin(void)
{
    struct exec_buf *b = buf();
    b->used = 0;
    b->path[0] = 0;
}

/* The string copy (copy_in_str: a NUL-terminated user string of at
 * most max bytes, a byte at a time, so no byte past the NUL is
 * touched; 0, ERR(EFAULT), or ERR(E2BIG) without a NUL within max),
 * exec_path and the word copies copy_in_word and copy_out_word are
 * emitted (syscall/ucopy.c, from syscall/ucopy.lean). pack_str hands
 * copy_in_str the pointer the dispatcher checked, unchanged, with
 * EXEC_STR_MAX and that many bytes of the pack. */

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

/* --- The image ------------------------------------------------------ */

/* The executable a path names: a regular file with an execute bit
 * (files/vfs.h), with a reference and deny-write hold for the caller. */
static uint64_t image_open(const char *path, struct vnode **out)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup(NULL, path, true, &v);
    if (IS_ERR(r))
        return r;
    if (!S_ISREG(v->mode) || (v->mode & 0111) == 0 || v->ops->read == NULL) {
        vnode_put(v);
        return ERR(EACCES);
    }
    if (!vnode_access_try(v, false)) {
        vnode_put(v);
        return ERR(ETXTBSY);
    }
    *out = v;
    return 0;
}

/* Read exactly n bytes at off of the image, or fail. */
static bool image_read(struct vnode *v, uint64_t off, void *buf, uint64_t n)
{
    if (v->ops->lock != NULL)                        /* a file that can change: its data lock around
                                                        the read (files/vfs.h, vnode_ops.lock) */
        v->ops->lock(v);
    uint64_t got = v->ops->read(v, off, buf, n);
    if (v->ops->unlock != NULL)
        v->ops->unlock(v);
    return !IS_ERR(got) && got == n;
}

/* --- The loader's primitives (proc/exec_load_prims.h) ---------------- */

uint64_t exec_image_size(struct vnode *img)
{
    return img->size;
}

uint64_t exec_read_ehdr(struct vnode *img, struct elf64_ehdr *eh)
{
    return image_read(img, 0, eh, sizeof *eh);
}

uint64_t exec_read_phdrs(struct vnode *img, struct elf64_phdr *ph, uint64_t phoff, uint64_t phnum)
{
    return image_read(img, phoff, ph, phnum * sizeof *ph);
}

/* The zero frame is vm's (vm/space.h, space_zero_frame): one frame
 * of zeros no mapping of which is ever sole, shared with private
 * anonymous memory since PLAN.md's m5. Nothing in this file writes
 * it: exec_page_frame does not return it. */

/* The frame of the image's own mapped at page va of L->S with prot:
 * made and mapped if absent, given prot if it had another; NULL if
 * memory is short or the image has its EXEC_MAX_PAGES frames. A page
 * that holds the zero frame (an earlier segment's .bss under this
 * one's file page or tail) is unmapped first and given a frame, so
 * the caller's fill never writes the zero frame. The space is not yet
 * any thread's, so the change of permission and the unmap reach no
 * CPU. */
struct frame *exec_page_frame(struct load *L, uint64_t va, uint64_t prot)
{
    uint64_t have;
    struct frame *f = space_lookup(L->S, va, &have);
    if (f != FRAME_NONE && f == space_zero_frame_made()) {
        space_unmap_pages(L->S, va, 1);              /* this mapping's reference to the zero frame */
        f = FRAME_NONE;
    }
    if (f != FRAME_NONE) {
        if (have != prot)
            space_protect(L->S, va, prot);
        return f;
    }
    if (L->pages >= EXEC_MAX_PAGES || !space_reserve(L->S, va, 1))
        return NULL;                                 /* the page's tables before its frame (PLAN.md, m3) */
    f = frame_alloc(FRAME_OWNER_USER);
    if (f == FRAME_NONE)
        return NULL;
    memset(frame_virt(f), 0, FRAME_SIZE);
    space_map(L->S, va, f, prot);
    L->pages++;
    return f;
}

/* Page va of L->S a zero page with prot: the zero frame mapped there,
 * copy-on-write if prot is writable; 0 if the zero frame cannot be
 * made or the image has its EXEC_ZERO_MAX_PAGES zero pages. A page
 * that already holds the zero frame is given prot; one that holds a
 * frame of the image's own (an earlier segment's file page) keeps it,
 * zeroed, with prot, as a later mapping's zero page replaces an
 * earlier one's contents. */
uint64_t exec_zero_page(struct load *L, uint64_t va, uint64_t prot)
{
    struct frame *z = space_zero_frame();
    if (z == FRAME_NONE)
        return 0;
    uint64_t have;
    struct frame *f = space_lookup(L->S, va, &have);
    if (f == z) {
        if (have != prot)
            space_protect_user(L->S, va, prot);      /* writable on a shared frame: copy-on-write */
        return 1;
    }
    if (f != FRAME_NONE) {
        memset(frame_virt(f), 0, FRAME_SIZE);
        if (have != prot)
            space_protect(L->S, va, prot);
        return 1;
    }
    if (L->zero_pages >= EXEC_ZERO_MAX_PAGES || !space_reserve(L->S, va, 1))
        return 0;                                    /* no frame for the page's tables: as no zero frame */
    space_map_zero(L->S, va, 1, prot);               /* true: the zero frame is made */
    L->zero_pages++;
    return 1;
}

uint64_t exec_page_fill(struct vnode *img, uint64_t fo, struct frame *fr, uint64_t nb)
{
    memset(frame_virt(fr), 0, FRAME_SIZE);
    return nb == 0 || image_read(img, fo, frame_virt(fr), nb);
}

void exec_frame_zero(struct frame *fr, uint64_t from)
{
    memset((uint8_t *)frame_virt(fr) + from, 0, FRAME_SIZE - from);
}

void exec_load_set(struct load *L, uint64_t entry, uint64_t phdr, uint64_t end, uint64_t phnum)
{
    L->entry = entry;
    L->phdr = phdr;
    L->end = end;
    L->phnum = phnum;
    L->phent = ELF_PHDR_SIZE;
}

/* The image into L's space: the emitted walk, with its two buffers. */
static uint64_t elf_load(struct load *L, struct vnode *img)
{
    struct elf64_ehdr eh;
    struct frame *pf = frame_alloc(FRAME_OWNER_EXEC);   /* ELF_PHNUM_MAX program headers: a page holds them */
    if (pf == FRAME_NONE)
        return ERR(ENOMEM);
    uint64_t r = exec_elf_load(L, img, &eh, frame_virt(pf));
    frame_free(pf);
    return r;
}

/* --- The stack's primitives (proc/exec_stack_prims.h) ---------------- */

/* The layout itself, its limits and all its arithmetic are
 * exec_stack_build (exec_stack.c, emitted from exec_stack.lean):
 * strings at the top, then the vectors, as the SysV x86-64 ABI lays
 * them out; rsp at argc, 16-byte aligned. Every address these are
 * given is proved inside the stack; a write outside it is a broken
 * proof, and panics. */
static void stack_write(struct stack_build *sb, uintptr_t va, const void *src, uint64_t len)
{
    while (len > 0) {
        if (va < EXEC_STACK_BASE || va >= USER_STACK_TOP)
            panic("exec: a stack write at %lx", (unsigned long)va);
        uint64_t idx = (va - EXEC_STACK_BASE) >> PAGE_SHIFT;
        uint64_t off = va & (PAGE_SIZE - 1);
        uint64_t n = PAGE_SIZE - off;
        if (n > len)
            n = len;
        memcpy((uint8_t *)frame_virt(sb->frames[idx]) + off, src, n);
        va += n;
        src = (const uint8_t *)src + n;
        len -= n;
    }
}

uint64_t exec_stack_frame(struct stack_build *sb, uint64_t i, uint64_t page)
{
    sb->frames[i] = exec_page_frame(sb->L, page, SPACE_PROT_W);
    return sb->frames[i] != NULL;
}

uint64_t exec_str_size(struct exec_buf *b, uint64_t slot)
{
    return strlen(&b->pack[b->off[slot]]) + 1;
}

void exec_stack_put(struct stack_build *sb, uint64_t sp, struct exec_buf *b, uint64_t slot, uint64_t n)
{
    stack_write(sb, sp, &b->pack[b->off[slot]], n);
}

void exec_stack_note(struct stack_build *sb, uint64_t slot, uint64_t sp)
{
    sb->noted[slot] = sp;
}

uint64_t exec_stack_noted(struct stack_build *sb, uint64_t slot)
{
    return sb->noted[slot];
}

void exec_stack_random(struct stack_build *sb, uint64_t sp)
{
    static const uint8_t random[16] = { 0x50, 0x65, 0x62, 0x62, 0x6c, 0x65, 0x62, 0x65,
                                        0x64, 0x20, 0x55, 0x4e, 0x49, 0x58, 0x21, 0x00 };
    stack_write(sb, sp, random, 16);
}

void exec_stack_word(struct stack_build *sb, uint64_t at, uint64_t w)
{
    stack_write(sb, at, &w, sizeof w);
}

void exec_stack_auxv(struct stack_build *sb, uint64_t at, uint64_t rnd)
{
    struct load *L = sb->L;
    uint64_t auxv[EXEC_AUXV_PAIRS][2] = {
        { AT_PHDR, L->phdr }, { AT_PHENT, L->phent }, { AT_PHNUM, L->phnum },
        { AT_PAGESZ, PAGE_SIZE }, { AT_ENTRY, L->entry }, { AT_RANDOM, rnd },
        { AT_NULL, 0 },
    };
    stack_write(sb, at, auxv, sizeof auxv);
}

void exec_stack_done(struct stack_build *sb, uint64_t sp)
{
    sb->rsp = sp;
}

static uint64_t build_stack(struct load *L, struct exec_buf *b, uint64_t argc, uint64_t envc, uint64_t *rsp)
{
    struct stack_build sb = { .L = L };
    uint64_t r = exec_stack_build(&sb, b, argc, envc);
    if (r == 0)
        *rsp = sb.rsp;
    return r;
}

/* Build the buffer's image in a fresh space and make it the calling
 * thread's: the one place a thread's space changes after creation
 * besides the HAL's install (threads/INVARIANTS.md). The frame the
 * thread will enter ring 3 through is f: the syscall's frame at the
 * stack top for an execve, a local of init's first thread. */
static uint64_t exec_into(uint64_t argc, uint64_t envc, struct trap_frame *f)
{
    struct thread *t = thread_self();
    struct proc *p = t->proc;
    struct exec_buf *b = buf();
    if (p == NULL)
        return ERR(EPERM);
    if (proc_leaving(p))                             /* killed already, by another thread's exec past its
                                                        mark, an exit_group or a fatal signal: nothing made */
        proc_thread_exit(0);
    struct vnode *img = NULL;
    uint64_t r = image_open(b->path, &img);
    if (IS_ERR(r))
        return r;
    struct load L = { 0 };
    L.S = space_create();
    if (L.S == NULL) {
        vnode_image_put(img);
        return ERR(ENOMEM);
    }
    r = elf_load(&L, img);
    if (r == ERR(EINVAL)) {
        /* An executable that cannot be placed. Linux finds this out
         * past its point of no return and the caller dies of SIGSEGV;
         * so here: the group's other threads leave, and this one
         * takes the signal. Nothing of the old image is observed
         * after. */
        space_put(L.S);
        vnode_image_put(img);
        if (!proc_exec_sole_thread(p))
            proc_thread_exit(0);                     /* the group is leaving already: not this thread's signal */
        proc_fault_exit(SIGSEGV);
    }
    uint64_t rsp = 0;
    if (r == 0)
        r = build_stack(&L, b, argc, envc, &rsp);
    if (r != 0) {
        space_put(L.S);
        vnode_image_put(img);
        return r;
    }
    /* The image's mm, before anything of the old one goes: a fresh
     * account of the new space (no mapping given, no reservation),
     * holding the image vnode's reference until the address space is
     * freed, the heap from the page above the image. */
    struct mm *m = mm_new(L.S, img);
    if (m == NULL) {
        space_put(L.S);
        vnode_image_put(img);
        return ERR(ENOMEM);
    }
    m->brk_start = m->brk = (L.end + PAGE_SIZE - 1) & ~(uint64_t)(PAGE_SIZE - 1);
    m->mmap_next = USER_MMAP_TOP;
    if (!mm_seed(m, EXEC_STACK_BASE)) {
        mm_put(m);
        return ERR(ENOMEM);
    }
    /* The point of no return: the other threads leave, the old mm
     * goes (and its space with it, unless another group shares it:
     * a vfork's parent, a CLONE_VM sibling), the frame is rewritten.
     * One thread of a group gets past here (proc_exec_sole_thread's
     * mark, decided under proc_lock). A thread that finds the group
     * leaving, for another thread's exec or for its end, puts the mm
     * it made, and the space with it, and exits: it never returns to
     * ring 3, as on the reference kernel. */
    if (!proc_exec_sole_thread(p)) {
        mm_put(m);
        proc_thread_exit(0);
    }
    struct mm *old = p->mm;
    p->mm = m;
    p->space = L.S;
    t->space = L.S;                                  /* installed on the return to ring 3 */
    mm_put(old);                                     /* the last group's: the space's put evicts this CPU's
                                                        lazy root; we stay in the kernel */
    adaptive_acquire(&proc_lock);                    /* dispositions back to the default, SIG_IGN kept */
    p->did_exec = 1;                                 /* setpgid on this group is its own affair now */
    t->utid = p->pid;                                /* the image's one thread is the group's first, whichever
                                                        thread exec'd (the lookups by id hold proc_lock) */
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
    return exec_into(argc, envc, user_frame(thread_self()));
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
