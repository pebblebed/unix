/* Copyright 2026 Pebblebed Management Company, LLC. */
/* x86_64 boot: from the multiboot1 handoff to the first C function.
 *
 * Trusted. The state this file establishes is an axiom listed in
 * arch/x86_64/INVARIANTS.md ("boot.S").
 *
 * Entered by the bootloader in 32-bit protected mode, paging off,
 * eax = multiboot magic, ebx = physical address of the multiboot info.
 * Leaves in 64-bit long mode at the kernel's high virtual address,
 * on the boot stack, with .bss zeroed, interrupts masked, and the
 * first 1GB of physical memory mapped at both 0 and KERNEL_VMA, then
 * calls start_kernel(magic, info_phys).
 */
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"

#define MB_MAGIC     0x1BADB002
#define MB_PAGEALIGN 0x00000001
#define MB_MEMINFO   0x00000002
#define MB_AOUTKLUDGE 0x00010000
#define MB_FLAGS     (MB_PAGEALIGN | MB_MEMINFO | MB_AOUTKLUDGE)

#define PTE_P   0x001
#define PTE_RW  0x002
#define PTE_PS  0x080

#define CR4_PAE   0x20
#define EFER_MSR  0xC0000080
#define EFER_LME  0x100
#define CR0_PE    0x00000001
#define CR0_PG    0x80000000

#define GDT_CODE64 0x08
#define GDT_DATA   0x10

/* --- Multiboot header ----------------------------------------------
 * The a.out kludge fields let QEMU's -kernel load a flat binary: the
 * header is the first thing in the image, at physical KERNEL_LMA.
 * load_end_addr is 0 ("the whole file") because objcopy -O binary
 * stops at the last byte of initialised data, which may be before
 * _edata; bss_end_addr still tells the loader how much to zero. */
    .section .multiboot, "a"
    .align 4
mb_header:
    .long MB_MAGIC
    .long MB_FLAGS
    .long -(MB_MAGIC + MB_FLAGS)
    .long mb_header - KERNEL_VMA        /* header_addr   */
    .long _kernel_start - KERNEL_VMA    /* load_addr     */
    .long 0                             /* load_end_addr: 0 = whole file */
    .long _bss_end - KERNEL_VMA         /* bss_end_addr  */
    .long _start - KERNEL_VMA           /* entry_addr    */

/* --- 32-bit entry --------------------------------------------------- */
    .section .boot.text, "ax"
    .code32
    .globl _start
_start:
    cli
    cld
    movl %eax, %ebp                     /* keep magic; ebp survives below */
                                        /* ebx (info) is untouched below  */
    movl $(boot_stack_top - KERNEL_VMA), %esp

    /* Zero .bss (page tables and stack live there; nothing is on the
     * stack yet, so this is safe). */
    movl $(_bss_start - KERNEL_VMA), %edi
    movl $(_bss_end - KERNEL_VMA), %ecx
    subl %edi, %ecx
    shrl $2, %ecx
    xorl %eax, %eax
    rep stosl

    /* Page tables. PML4[0] and PML4[511] -> pdpt; pdpt[0] and pdpt[510]
     * -> pd; pd[i] = i * 2MB, present, writable, 2MB page. Hence
     * physical 0..1GB appears at 0 and at KERNEL_VMA. */
    movl $(boot_pdpt - KERNEL_VMA + PTE_P + PTE_RW), %eax
    movl %eax, boot_pml4 - KERNEL_VMA
    movl %eax, boot_pml4 - KERNEL_VMA + 511 * 8
    movl $(boot_pd - KERNEL_VMA + PTE_P + PTE_RW), %eax
    movl %eax, boot_pdpt - KERNEL_VMA
    movl %eax, boot_pdpt - KERNEL_VMA + 510 * 8
    movl $(boot_pd - KERNEL_VMA), %edi
    movl $(PTE_P + PTE_RW + PTE_PS), %eax
    movl $512, %ecx
1:  movl %eax, (%edi)
    movl $0, 4(%edi)
    addl $0x200000, %eax
    addl $8, %edi
    loop 1b

    /* Long mode: CR3, PAE, EFER.LME, then paging. */
    movl $(boot_pml4 - KERNEL_VMA), %eax
    movl %eax, %cr3
    movl %cr4, %eax
    orl $CR4_PAE, %eax
    movl %eax, %cr4
    movl $EFER_MSR, %ecx
    rdmsr
    orl $EFER_LME, %eax
    wrmsr
    movl %cr0, %eax
    orl $(CR0_PG | CR0_PE), %eax
    movl %eax, %cr0

    lgdt boot_gdt_ptr - KERNEL_VMA
    ljmp $GDT_CODE64, $(long_mode - KERNEL_VMA)

/* --- 64-bit, still at the identity-mapped low address -------------- */
    .code64
long_mode:
    movw $GDT_DATA, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
    movw %ax, %fs
    movw %ax, %gs

    movl %ebp, %edi                     /* arg 0: magic, zero-extended */
    movl %ebx, %esi                     /* arg 1: info (phys), likewise */
    movabsq $boot_stack_top, %rsp
    movabsq $high_entry, %rax
    jmp *%rax

/* --- GDT: flat 64-bit code and data ---------------------------------
 * Base is physical; the identity map keeps it valid. Reloaded at a
 * virtual address when the IDT is set up (milestone 2). */
    .align 8
boot_gdt:
    .quad 0
    .quad 0x00AF9A000000FFFF            /* code: L=1, P, DPL0, exec/read */
    .quad 0x00CF92000000FFFF            /* data: P, DPL0, read/write     */
boot_gdt_ptr:
    .word boot_gdt_ptr - boot_gdt - 1
    .long boot_gdt - KERNEL_VMA

/* --- 64-bit, at the kernel's virtual address ------------------------ */
    .section .text
high_entry:
    xorl %ebp, %ebp
    call start_kernel
halt:
    cli
    hlt
    jmp halt

/* --- Boot page tables and stack ------------------------------------- */
    .section .bss
    .align PAGE_SIZE
    .globl boot_pml4
boot_pml4: .skip PAGE_SIZE
boot_pdpt: .skip PAGE_SIZE
boot_pd:   .skip PAGE_SIZE
    .align 16
boot_stack: .skip 16384
boot_stack_top:
