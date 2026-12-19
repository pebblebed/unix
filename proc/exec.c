/* Copyright 2026 Pebblebed Management Company, LLC. */
/* exec: the thread's exec buffer the dispatcher's sites fill, the
 * ELF loader and switch to the new image. Trusted C.
 *
 * The emitted exec_elf_load checks hostile headers and requests
 * private intervals in header order. Only the initial stack has
 * PTEs before publication. File contents (including a clipped tail)
 * and anonymous bss arrive through proc_fault. The stack grows
 * on demand below the initial layout at USER_STACK_TOP,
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

/* --- The exec buffer (threads/thread.h, thread->exec) --------------- */

static struct exec_buf *buf(void)
{
    struct exec_buf *b = thread_self()->exec;
    if (b == NULL)
        panic("exec: thread %lu has no exec buffer", thread_tid(thread_self()));
    return b;
}

/* Each vector gets a frame of slots. Once a string is on the
 * new stack its slot can hold its user address instead. */
union exec_slot {
    struct { uint32_t off, len; } str;
    uint64_t addr;
};

_Static_assert(EXEC_ARGV_MAX * sizeof(union exec_slot) <= FRAME_SIZE, "one frame per vector");
_Static_assert(EXEC_ARG_STR_MAX <= FRAME_SIZE, "one input frame");
_Static_assert(sizeof(((struct exec_buf *)0)->args.pages) / sizeof(struct frame *) *
               FRAME_SIZE == EXEC_ARG_MAX, "staging capacity");

void exec_begin(void)
{
    struct exec_buf *b = buf();
    memset(&b->args, 0, sizeof b->args);
    b->path[0] = 0;
}

void exec_end(void)
{
    struct exec_buf *b = buf();
    if (b->args.input)
        frame_free(b->args.input);
    for (unsigned i = 0; i < 2; i++)
        if (b->args.slots[i])
            frame_free(b->args.slots[i]);
    for (unsigned i = 0; i < (b->args.used + PAGE_SIZE - 1) / PAGE_SIZE; i++)
        frame_free(b->args.pages[i]);
}

static union exec_slot *arg_slot(struct exec_buf *b, uint64_t slot)
{
    union exec_slot *v = frame_virt(b->args.slots[slot / EXEC_ARGV_MAX]);
    return &v[slot % EXEC_ARGV_MAX];
}

/* Staging and the initial stack can together exceed the reserve.
 * Try one unlocked batch before drawing on it. */
static void exec_make_room(void)
{
    if (__atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) <= USER_FRAME_RESERVE)
        frame_reclaim(USER_FRAME_RESERVE, NULL);
}

/* Account for every byte as it is appended, including the NUL.
 * Even after a partial append, used covers every allocated page. */
static uint64_t append_str(struct exec_buf *b, uint64_t slot, const char *str)
{
    uint64_t len = strlen(str) + 1;
    if (len > EXEC_ARG_MAX - b->args.used)
        return ERR(E2BIG);
    struct frame **v = &b->args.slots[slot / EXEC_ARGV_MAX];
    if (!*v) {
        exec_make_room();
        *v = frame_alloc(FRAME_OWNER_EXEC);
        if (!*v)
            return ERR(ENOMEM);
    }
    union exec_slot *entry = arg_slot(b, slot);
    entry->str.off = b->args.used;
    entry->str.len = len;
    while (len) {
        uint64_t i = b->args.used / PAGE_SIZE, off = b->args.used % PAGE_SIZE;
        if (!off) {
            exec_make_room();
            b->args.pages[i] = frame_alloc(FRAME_OWNER_EXEC);
            if (!b->args.pages[i])
                return ERR(ENOMEM);
        }
        uint64_t n = PAGE_SIZE - off;
        if (n > len)
            n = len;
        memcpy((char *)frame_virt(b->args.pages[i]) + off, str, n);
        b->args.used += n;
        str += n;
        len -= n;
    }
    return 0;
}

/* Keep the checked user pointer and bound unchanged. The input
 * frame lets a string cross staging pages without a second user read. */
static uint64_t pack_str(uint64_t slot, uint64_t w)
{
    struct exec_buf *b = buf();
    if (!b->args.input) {
        exec_make_room();
        b->args.input = frame_alloc(FRAME_OWNER_EXEC);
        if (!b->args.input)
            return ERR(ENOMEM);
    }
    char *str = frame_virt(b->args.input);
    uint64_t r = copy_in_str(str, w, EXEC_ARG_STR_MAX);
    return r ? r : append_str(b, slot, str);
}

/* The dispatcher reads words only from argv and envp during
 * execve. Their checked index arithmetic cannot wrap to zero. */
uint64_t ucopy_word_in(uint64_t *w, const void *src, uint64_t len)
{
    if (!src && user_frame(thread_self())->rax == SYS_execve) {
        *w = 0;
        return 0;
    }
    return uaccess_copy_in(w, src, len);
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

/* The caller gets a reference and deny-write hold. A filesystem
 * with a separate handle checks execute bits in image_handle. */
static uint64_t image_open(const char *path, struct vnode **out)
{
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup(NULL, path, true, &v);
    if (IS_ERR(r))
        return r;
    if (!S_ISREG(v->mode) || !v->ops->page_read ||
        (!v->ops->page_handle && (!v->ops->read || vfs_may(v, X_OK, false)))) {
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

/* FUSE can reuse a live vnode on lookup. Its original attributes
 * may predate the last chmod or write. Sample under the image hold
 * and use the same open description for headers and page faults. */
static uint64_t image_handle(struct load *L)
{
    struct vnode *v = L->image;
    if (!v->ops->page_handle)
        return 0;
    struct kstat st;
    uint64_t r = vfs_getattr(v, &st);
    if (r)
        return r;
    struct credentials c = cred_current();
    if (!S_ISREG(st.mode) || vfs_dac(&c, &st, X_OK))
        return ERR(EACCES);
    L->handle_size = st.size;
    return file_open_vnode(v, O_RDONLY, &L->handle);
}

/* Read exactly n bytes at off of the image, or fail. */
static bool image_read(struct load *L, uint64_t off, void *buf, uint64_t n)
{
    struct vnode *v = L->image;
    if (L->handle) {
        /* This description is private until the header walk ends.
         * Faults use page_read with an explicit offset. */
        struct file *f = L->handle;
        adaptive_acquire(&f->pos_lock);
        f->pos = off;
        uint64_t got = f->ops->read(f, buf, n);
        adaptive_release(&f->pos_lock);
        return got == n;
    }
    if (v->ops->lock != NULL)                        /* a file that can change: its data lock around
                                                        the read (files/vfs.h, vnode_ops.lock) */
        v->ops->lock(v);
    uint64_t got = v->ops->read(v, off, buf, n, false);
    if (v->ops->unlock != NULL)
        v->ops->unlock(v);
    return !IS_ERR(got) && got == n;
}

/* --- The loader's primitives (proc/exec_load_prims.h) ---------------- */

uint64_t exec_image_size(struct load *L)
{
    return L->handle ? L->handle_size : L->image->size;
}

#define EXEC_SHEBANG_MAX 5
#define SHEBANG_SIZE 256

static bool blank(char c)
{
    return c == ' ' || c == '\t';
}

/* The caller zero pads short reads. Without a newline, Linux
 * requires a complete path but may cut the argument at byte 255. */
static uint64_t parse_script(char *line, char **path, char **arg)
{
    char *last = line + SHEBANG_SIZE - 1;
    char *end = line + 2;
    while (end < last && *end && *end != '\n')
        end++;
    if (*end != '\n') {
        char *p = line + 2;
        while (p < last && blank(*p))
            p++;
        while (p < last && *p && !blank(*p))
            p++;
        if (p == last && *p && !blank(*p))
            return ERR(ENOEXEC);
        end = last;
    }
    while (end > line + 2 && blank(end[-1]))
        end--;
    *end = 0;
    char *p = line + 2;
    while (blank(*p))
        p++;
    if (p == end)
        return ERR(ENOEXEC);
    if (!*p)
        return ERR(EACCES);
    *path = p;
    while (*p && !blank(*p))
        p++;
    if (*p)
        *p++ = 0;
    while (blank(*p))
        p++;
    *arg = *p ? p : NULL;
    return 0;
}

/* argv[0] was staged first. Slide the rest down once, including
 * envp, so the discarded string does not count against ARG_MAX. */
static void discard_first(struct exec_buf *b, uint64_t argc, uint64_t envc)
{
    uint64_t skip = arg_slot(b, 0)->str.len;
    uint64_t old = b->args.used;
    b->args.used -= skip;
    for (uint64_t i = 0; i < b->args.used; i++) {
        char *dst = frame_virt(b->args.pages[i / PAGE_SIZE]);
        char *src = frame_virt(b->args.pages[(i + skip) / PAGE_SIZE]);
        dst[i % PAGE_SIZE] = src[(i + skip) % PAGE_SIZE];
    }
    for (uint64_t i = (b->args.used + PAGE_SIZE - 1) / PAGE_SIZE; i * PAGE_SIZE < old; i++)
        frame_free(b->args.pages[i]);
    for (uint64_t i = 1; i < argc; i++)
        arg_slot(b, i)->str.off -= skip;
    for (uint64_t i = 0; i < envc; i++)
        arg_slot(b, EXEC_ARGV_MAX + i)->str.off -= skip;
}

/* At later hops the previous interpreter already occupies slot
 * zero and becomes the script operand. Only move slot records. */
static uint64_t prepend_script(uint64_t *argc, uint64_t envc, bool first,
                               const char *path, const char *arg)
{
    struct exec_buf *b = buf();
    uint64_t extra = arg ? 2 : 1;
    if (*argc + extra >= EXEC_ARGV_MAX)
        return ERR(E2BIG);
    if (first) {
        if (*argc)
            discard_first(b, *argc, envc);
        else
            *argc = 1;
        uint64_t r = append_str(b, 0, b->path);
        if (r)
            return r;
    }
    for (uint64_t i = *argc; i; i--)
        *arg_slot(b, i - 1 + extra) = *arg_slot(b, i - 1);
    *argc += extra;
    uint64_t r = append_str(b, 0, path);
    return r || !arg ? r : append_str(b, 1, arg);
}

/* Transfer only the final image and its private open to the loader.
 * The scratch page keeps the next pathname live across lookup. */
static uint64_t resolve_scripts(struct load *L, char *line, uint64_t *argc, uint64_t envc)
{
    char *path = buf()->path;
    for (unsigned depth = 0; ; depth++) {
        uint64_t r = image_open(path, &L->image);
        if (r)
            return r;
        if (depth > EXEC_SHEBANG_MAX) {
            vnode_image_put(L->image);
            return ERR(ELOOP);
        }
        r = image_handle(L);
        if (!r) {
            uint64_t n = exec_image_size(L);
            if (n > SHEBANG_SIZE)
                n = SHEBANG_SIZE;
            memset(line, 0, SHEBANG_SIZE);
            if (n < 2)
                return 0;
            if (!image_read(L, 0, line, n))
                r = ERR(EIO);
            else if (line[0] != '#' || line[1] != '!')
                return 0;
        }
        if (L->handle) {
            file_put(L->handle);
            L->handle = NULL;
        }
        vnode_image_put(L->image);
        if (r)
            return r;
        char *arg;
        r = parse_script(line, &path, &arg);
        if (!r)
            r = prepend_script(argc, envc, depth == 0, path, arg);
        if (r)
            return r;
    }
}

uint64_t exec_read_ehdr(struct load *L, struct elf64_ehdr *eh)
{
    if (!image_read(L, 0, eh, sizeof *eh))
        return 0;
    if (eh->e_type == ET_EXEC)
        L->base = 0;
    return 1;
}

/* Match USER_BRK_MAX, private to proc/sys.c. */
#define EXEC_HEAP_RESERVE (64ull << 20)

uint64_t exec_read_phdrs(struct load *L, struct elf64_phdr *ph, uint64_t phoff, uint64_t phnum)
{
    if (!image_read(L, phoff, ph, phnum * sizeof *ph))
        return 0;
    if (!L->interpreter)
        return 1;

    /* Size the interpreter from the very snapshot the walk uses.
     * Reserve its full extent below the mmap cursor. For a fixed
     * interpreter the lowest page itself becomes the cursor. */
    uint64_t low = USER_MMAP_TOP, high = 0;
    for (uint64_t i = 0; i < phnum; i++) {
        if (ph[i].p_type != PT_LOAD || !ph[i].p_memsz)
            continue;
        uint64_t va = ph[i].p_vaddr;
        if (va >= USER_MMAP_TOP || ph[i].p_memsz > USER_MMAP_TOP - va)
            return 0;
        if (va < low)
            low = va;
        if (va + ph[i].p_memsz > high)
            high = va + ph[i].p_memsz;
    }
    if (!high)
        return 0;
    if (L->base) {  /* ET_DYN */
        L->base = (USER_MMAP_TOP - high) & ~(PAGE_SIZE - 1ull);
        low = L->base;
    }
    low &= ~(PAGE_SIZE - 1ull);
    if (low < L->mm->brk_start + EXEC_HEAP_RESERVE)
        return 0;
    L->mm->mmap_next = low;
    return 1;
}

uint64_t exec_interp(struct load *L, uint64_t off, uint64_t len)
{
    if (L->interpreter || L->interp_len)
        return 0;
    L->interp_off = off;
    L->interp_len = len;
    return 1;
}

/* No segment has resident pages yet. Each splice replaces all
 * overlapping pages, with slice() preserving the right offset. */
uint64_t exec_segment(struct load *L, uint64_t page, uint64_t split, uint64_t stop,
                      uint64_t fo, uint64_t limit, uint64_t prot)
{
    uint64_t access = PROT_READ | (prot == SPACE_PROT_W ? PROT_WRITE :
                                   prot == SPACE_PROT_X ? PROT_EXEC : 0);
    uint64_t flags = MAP_PRIVATE | VMA_IMAGE | VMA_MAYWRITE;
    struct vma file = {
        .va = page, .end = split, .prot = access, .flags = flags,
        .vn = L->image, .handle = L->handle, .file_off = fo, .file_end = limit
    };
    struct vma zero = {
        .va = split, .end = stop, .prot = access, .flags = flags | MAP_ANONYMOUS
    };
    return (page == split || mm_image_insert(L->mm, &file)) &&
           (split == stop || mm_image_insert(L->mm, &zero));
}

void exec_load_set(struct load *L, uint64_t entry, uint64_t phdr, uint64_t end, uint64_t phnum)
{
    L->entry = entry;
    L->phdr = phdr;
    L->end = end;
    L->phnum = phnum;
    L->phent = ELF_PHDR_SIZE;
}

#define EXEC_PIE_BASE UINT64_C(0x555555554000)
#define ELIBBAD 80

/* Both images use the same buffers, one at a time. Each surviving
 * file mapping owns its pins even if a later header fails. */
static uint64_t load_one(struct load *L, char *scratch)
{
    struct elf64_ehdr eh = {0};
    uint64_t r = L->interpreter ? image_handle(L) : 0;
    if (r)
        return r;
    r = exec_elf_load(L, &eh, (void *)scratch);
    /* An EINVAL from lookup or open remains an ordinary error. */
    L->fatal = r == ERR(EINVAL);
    /* The table is dead. Read the name into its page before
     * dropping the temporary handle. */
    if (!r && L->interp_len) {
        if (!image_read(L, L->interp_off, scratch, L->interp_len))
            r = ERR(EIO);
        else if (!scratch[0] || scratch[L->interp_len - 1])
            r = ERR(ENOEXEC);
    }
    if (L->interpreter && r == ERR(ENOEXEC)) {
        if (exec_image_size(L) < sizeof eh)
            r = ERR(EIO);
        else if (!elf_ehdr_valid(&eh))
            r = ERR(ELIBBAD);
    }
    if (L->handle)
        file_put(L->handle);
    return r;
}

static uint64_t elf_load(struct load *L, char *scratch)
{
    struct mm *m = L->mm;
    uint64_t r = load_one(L, scratch);
    if (r)
        return r;
    m->brk_start = m->brk = (L->end + PAGE_SIZE - 1) & ~(PAGE_SIZE - 1ull);
    m->mmap_next = USER_MMAP_TOP;
    L->start = L->entry;
    if (!L->interp_len)
        return 0;

    struct load ld = { .mm = m, .interpreter = true, .base = USER_MMAP_TOP };
    r = image_open(scratch, &ld.image);
    if (r)
        return r;
    r = load_one(&ld, scratch);
    L->fatal = ld.fatal;
    vnode_image_put(ld.image);
    if (!r) {
        L->at_base = ld.base;
        L->start = ld.entry;
    }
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
        if (va < EXEC_STACK_BASE || va < sb->lowest || va >= USER_STACK_TOP)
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
    if (page + PAGE_SIZE <= sb->lowest)
        return 1;
    struct space *s = sb->L->mm->space;
    exec_make_room();
    if (!space_reserve(s, page, 1))
        return 0;
    struct frame *f = frame_alloc(FRAME_OWNER_USER);
    if (f == FRAME_NONE)
        return 0;
    memset(frame_virt(f), 0, FRAME_SIZE);
    space_map(s, page, f, SPACE_PROT_W);
    sb->frames[i] = f;
    return 1;
}

uint64_t exec_str_size(struct exec_buf *b, uint64_t slot)
{
    return arg_slot(b, slot)->str.len;
}

void exec_stack_put(struct stack_build *sb, uint64_t sp, struct exec_buf *b, uint64_t slot, uint64_t n)
{
    uint64_t pos = arg_slot(b, slot)->str.off;
    while (n) {
        uint64_t off = pos % PAGE_SIZE, part = PAGE_SIZE - off;
        if (part > n)
            part = n;
        const char *page = frame_virt(b->args.pages[pos / PAGE_SIZE]);
        stack_write(sb, sp, page + off, part);
        pos += part;
        sp += part;
        n -= part;
    }
}

void exec_stack_note(struct stack_build *sb, uint64_t slot, uint64_t sp)
{
    arg_slot(sb->args, slot)->addr = sp;
}

uint64_t exec_stack_noted(struct stack_build *sb, uint64_t slot)
{
    return arg_slot(sb->args, slot)->addr;
}

void exec_stack_random(struct stack_build *sb, uint64_t sp)
{
    static const uint8_t random[16] = { 0x50, 0x65, 0x62, 0x62, 0x6c, 0x65, 0x62, 0x65,
                                        0x64, 0x20, 0x55, 0x4e, 0x49, 0x58, 0x21, 0x00 };
    stack_write(sb, sp, random, 16);
}

/* Keep the emitted seven-pair layout as the reference. Lower
 * the entire vector block, leaving strings and AT_RANDOM in place.
 * The extra space holds seven pairs and a separate exec filename. */
#define VECTOR_SHIFT (7 * 16 + EXEC_STR_MAX)
_Static_assert(VECTOR_SHIFT % 16 == 0 &&
               VECTOR_SHIFT + EXEC_ARG_MAX + 16 + 15 + 8 +
               (EXEC_STACK_FIXED_WORDS + 2 * EXEC_ARGV_MAX) * 8 <= EXEC_STACK_PAGES * PAGE_SIZE,
               "expanded vectors fit even with maximal strings and padding");

#define AT_BASE   7
#define AT_UID    11
#define AT_EUID   12
#define AT_GID    13
#define AT_EGID   14
#define AT_SECURE 23
#define AT_EXECFN 31

void exec_stack_word(struct stack_build *sb, uint64_t at, uint64_t w)
{
    stack_write(sb, at - VECTOR_SHIFT, &w, sizeof w);
}

void exec_stack_auxv(struct stack_build *sb, uint64_t at, uint64_t rnd)
{
    struct load *L = sb->L;
    uint64_t name = at + EXEC_AUXV_BYTES - EXEC_STR_MAX;
    struct credentials c = cred_current();
    uint64_t auxv[][2] = {
        { AT_PHDR, L->phdr }, { AT_PHENT, L->phent }, { AT_PHNUM, L->phnum },
        { AT_PAGESZ, PAGE_SIZE }, { AT_ENTRY, L->entry }, { AT_RANDOM, rnd },
        { AT_BASE, L->at_base }, { AT_UID, c.ruid }, { AT_EUID, c.euid },
        { AT_GID, c.rgid }, { AT_EGID, c.egid }, { AT_SECURE, 0 }, { AT_EXECFN, name },
        { AT_NULL, 0 },
    };
    _Static_assert(sizeof auxv + EXEC_STR_MAX == EXEC_AUXV_BYTES + VECTOR_SHIFT,
                   "expanded auxv size");
    stack_write(sb, at - VECTOR_SHIFT, auxv, sizeof auxv);
    stack_write(sb, name, buf()->path, strlen(buf()->path) + 1);
}

void exec_stack_done(struct stack_build *sb, uint64_t sp)
{
    sb->rsp = sp - VECTOR_SHIFT;
}

static uint64_t build_stack(struct load *L, struct exec_buf *b, uint64_t argc, uint64_t envc, uint64_t *rsp)
{
    /* The pack counts terminators. The emitted layout rounds the
     * strings plus AT_RANDOM and the vector block separately to
     * 16 bytes. Include the trusted extension before mapping pages. */
    uint64_t strings = (b->args.used + 16 + 15) & ~15ull;
    uint64_t vectors = ((argc + envc + EXEC_STACK_FIXED_WORDS) * 8 + 15) & ~15ull;
    struct stack_build sb = {
        .L = L, .args = b, .lowest = USER_STACK_TOP - strings - vectors - VECTOR_SHIFT
    };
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
    if (proc_leaving(p)) {
        exec_end();
        proc_thread_exit(0);
    }
    struct load L = { .base = EXEC_PIE_BASE };
    exec_make_room();
    struct frame *pf = frame_alloc(FRAME_OWNER_EXEC);
    if (pf == FRAME_NONE)
        return ERR(ENOMEM);
    uint64_t r = resolve_scripts(&L, frame_virt(pf), &argc, envc);
    if (r) {
        frame_free(pf);
        return r;
    }
    exec_make_room();
    struct space *space = space_create();
    struct mm *m = space ? mm_new(space, L.image) : NULL;
    if (!m) {
        if (space)
            space_put(space);
        if (L.handle)
            file_put(L.handle);
        vnode_image_put(L.image);
        frame_free(pf);
        return ERR(ENOMEM);
    }
    L.mm = m;
    r = elf_load(&L, frame_virt(pf));
    frame_free(pf);
    if (L.fatal) {
        /* Linux discovers impossible placements past de_thread. */
        mm_put(m);
        exec_end();
        if (!proc_exec_sole_thread(p))
            proc_thread_exit(0);                     /* the group is leaving already: not this thread's signal */
        proc_fault_exit(SIGSEGV);
    }
    struct vma stack = {
        .va = USER_STACK_BASE, .end = USER_STACK_TOP, .prot = PROT_READ | PROT_WRITE,
        .flags = MAP_PRIVATE | MAP_ANONYMOUS | VMA_STACK | VMA_MAYWRITE
    };
    uint64_t rsp = 0;
    if (!r && !mm_image_insert(m, &stack))
        r = ERR(ENOMEM);
    if (!r)
        r = build_stack(&L, b, argc, envc, &rsp);
    if (r) {
        mm_put(m);
        return r;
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
        exec_end();
        proc_thread_exit(0);
    }
    struct mm *old = p->mm;
    p->mm = m;
    p->space = space;
    t->space = space;                                  /* installed on the return to ring 3 */
    mm_put(old);                                     /* the last group's: the space's put evicts this CPU's
                                                        lazy root; we stay in the kernel */
    adaptive_acquire(&proc_lock);                    /* dispositions back to the default, SIG_IGN kept */
    const char *base = b->path;
    for (const char *s = base; *s; s++)
        if (*s == '/')
            base = s + 1;
    memset(t->comm, 0, sizeof t->comm);
    for (size_t i = 0; i < sizeof t->comm - 1 && base[i]; i++)
        t->comm[i] = base[i];
    memcpy(p->comm, t->comm, sizeof p->comm);
    p->cred.suid = p->cred.euid;
    p->cred.sgid = p->cred.egid;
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
    f->rip = L.start;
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
    uint64_t r = append_str(b, 0, name);
    for (unsigned i = 0; !r && i < 2; i++)
        r = append_str(b, EXEC_ARGV_MAX + i, env[i]);
    if (!r)
        r = exec_into(1, 2, f);
    exec_end();
    return r;
}
