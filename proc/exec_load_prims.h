/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted proc/exec_load.c
 * (proc/exec_load.lean names each by the text of its call), and the
 * constants the model holds as numbers, each checked here against the
 * C's. The emitted walk checks the fields and bounds. These
 * primitives also select the placement and enforce one interpreter.
 *
 *   exec_image_size     the file's length.
 *   exec_read_ehdr      the header's ELF_EHDR_SIZE bytes at 0 into
 *                       *eh, or 0. Called with that many in the file
 *                       (ehdr_within).
 *   elf_ehdr_valid      whether *eh has the ELF magic and is an x86-64
 *                       ET_EXEC or ET_DYN with headers of
 *                       ELF_PHDR_SIZE bytes: comparisons with
 *                       constants, and the ones Linux makes (it
 *                       reads EI_CLASS and EI_DATA nowhere).
 *   elf_eh_*            the header's e_phoff, e_phnum, e_entry.
 *   exec_read_phdrs     phnum program headers at phoff into ph, or 0.
 *                       Called with phnum at most ELF_PHNUM_MAX, the
 *                       buffer's size, and the range inside the file
 *                       (phdrs_within). Also sizes and places the
 *                       interpreter from this snapshot.
 *   elf_ph_*            program header i's fields; _w and _x are the
 *                       PF_W and PF_X bits of p_flags as 0 or 1.
 *                       Called with i below the count read
 *                       (field_index).
 *   elf_bias            zero for ET_EXEC, chosen bias for ET_DYN.
 *   exec_interp         save a unique main-image pathname range
 *                       for reading after the walk (interp_within).
 *   exec_segment        replace [page, split) with private file
 *                       pages at fo clipped at limit and [split,
 *                       stop) with anonymous zeros, both with prot.
 *                       Failure discards the entire unpublished mm.
 *   exec_load_set       record a load that succeeded (set_result).
 */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "proc/elf.h"
#include "syscall/syscall.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"
#include "vm/space.h"

struct file;

/* A load in progress: the new space and what the image said. */
struct load {
    struct mm *mm;
    struct vnode *image;
    uint64_t base;                /* requested ET_DYN bias */
    uint64_t interp_off, interp_len;
    uint64_t at_base, start;      /* interpreter bias and initial RIP */
    bool interpreter, fatal;
    struct file *handle;           /* temporary FUSE open */
    uint64_t handle_size;           /* fresh GETATTR for that open */
    uint64_t entry;
    uint64_t phdr;                                   /* AT_PHDR, 0 if the headers are not mapped */
    uint64_t phnum, phent;
    uint64_t end;                                    /* the highest address of a segment: the heap starts
                                                        at the page above */
};

#define ET_DYN          3
#define PT_INTERP       3
#define EXEC_PATH_MAX   4096
#define ELF_PHNUM_MAX   73                           /* program headers read: a page holds them, Linux's bound */
#define ELF_EHDR_SIZE   64
#define ELF_PHDR_SIZE   56
#define EXEC_STACK_BASE (USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE)
#define EXEC_MIN_ADDR   UINT64_C(65536)              /* no segment below it: Linux's mmap_min_addr */
#define EXEC_OFF_MAX    (UINT64_C(1) << 63)          /* file offsets are below it: Linux's loff_t is signed */

/* The model's numbers are the C's. */
_Static_assert(PT_INTERP == 3 && EXEC_PATH_MAX == 4096 && EXEC_PATH_MAX <= PAGE_SIZE &&
               ERR(EIO) == 18446744073709551611u, "exec_load.lean: interpreter");
_Static_assert(sizeof(struct elf64_ehdr) == ELF_EHDR_SIZE, "exec_load.lean: the ELF header's size");
_Static_assert(sizeof(struct elf64_phdr) == ELF_PHDR_SIZE, "exec_load.lean: a program header's size");
_Static_assert(PAGE_SIZE == 4096, "exec_load.lean: PAGE_SIZE");
_Static_assert(USER_TOP == 140737488355328, "exec_load.lean: USER_TOP");
_Static_assert(EXEC_STACK_BASE == 140737488285696, "exec_load.lean: EXEC_STACK_BASE");
_Static_assert(EXEC_STACK_BASE % PAGE_SIZE == 0 && EXEC_STACK_BASE < USER_TOP, "exec_load.lean: the stack's base");
_Static_assert(PT_LOAD == 1 && SPACE_PROT_R == 0 && SPACE_PROT_W == 1 && SPACE_PROT_X == 2,
               "exec_load.lean: PT_LOAD and the permissions");
_Static_assert(ERR(ENOEXEC) == 18446744073709551608u && ERR(ENOMEM) == 18446744073709551604u &&
               ERR(EINVAL) == 18446744073709551594u, "exec_load.lean: the errors");
_Static_assert(ELF_PHNUM_MAX * ELF_PHDR_SIZE <= PAGE_SIZE && EXEC_MIN_ADDR % PAGE_SIZE == 0,
               "exec_load.lean: the program headers' buffer and the lowest address");

uint64_t exec_image_size(struct load *L);
uint64_t exec_read_ehdr(struct load *L, struct elf64_ehdr *eh);
uint64_t exec_read_phdrs(struct load *L, struct elf64_phdr *ph, uint64_t phoff, uint64_t phnum);
uint64_t exec_interp(struct load *L, uint64_t off, uint64_t len);
uint64_t exec_segment(struct load *L, uint64_t page, uint64_t split, uint64_t stop,
                      uint64_t fo, uint64_t limit, uint64_t prot);
void exec_load_set(struct load *L, uint64_t entry, uint64_t phdr, uint64_t end, uint64_t phnum);

static inline uint64_t elf_ehdr_valid(const struct elf64_ehdr *eh)
{
    return eh->e_ident[0] == 0x7f && eh->e_ident[1] == 'E' && eh->e_ident[2] == 'L' && eh->e_ident[3] == 'F' &&
           (eh->e_type == ET_EXEC || eh->e_type == ET_DYN) && eh->e_machine == EM_X86_64 && eh->e_phentsize == ELF_PHDR_SIZE;
}

static inline uint64_t elf_bias(const struct load *L, const struct elf64_ehdr *eh)
{
    return eh->e_type == ET_DYN ? L->base : 0;
}

static inline uint64_t elf_eh_phoff(const struct elf64_ehdr *eh) { return eh->e_phoff; }
static inline uint64_t elf_eh_phnum(const struct elf64_ehdr *eh) { return eh->e_phnum; }
static inline uint64_t elf_eh_entry(const struct elf64_ehdr *eh) { return eh->e_entry; }

static inline uint64_t elf_ph_type(const struct elf64_phdr *ph, uint64_t i) { return ph[i].p_type; }
static inline uint64_t elf_ph_w(const struct elf64_phdr *ph, uint64_t i) { return (ph[i].p_flags & PF_W) != 0; }
static inline uint64_t elf_ph_x(const struct elf64_phdr *ph, uint64_t i) { return (ph[i].p_flags & PF_X) != 0; }
static inline uint64_t elf_ph_offset(const struct elf64_phdr *ph, uint64_t i) { return ph[i].p_offset; }
static inline uint64_t elf_ph_vaddr(const struct elf64_phdr *ph, uint64_t i) { return ph[i].p_vaddr; }
static inline uint64_t elf_ph_filesz(const struct elf64_phdr *ph, uint64_t i) { return ph[i].p_filesz; }
static inline uint64_t elf_ph_memsz(const struct elf64_phdr *ph, uint64_t i) { return ph[i].p_memsz; }

/* The emitted loader (exec_load.c): eh is the caller's buffer for
 * the header and ph its buffer for ELF_PHNUM_MAX program headers. 0
 * with L recorded; ERR(ENOEXEC), not an executable this kernel runs;
 * ERR(EINVAL), an executable whose segments cannot be placed or whose
 * entry is outside the user half, which Linux finds past its point
 * of no return and kills the caller for; ERR(ENOMEM), or ERR(EIO) for a short
 * interpreter path read. On an error
 * whatever was mapped in L's space is left for the caller to drop. */
uint64_t exec_elf_load(struct load *L, struct elf64_ehdr *eh, struct elf64_phdr *ph);
