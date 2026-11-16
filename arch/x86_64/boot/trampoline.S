/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Application-processor trampoline. Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("boot/trampoline.S").
 *
 * Assembled into the kernel image and copied by smp_start to
 * TRAMPOLINE_BASE, a free page below 1MB, which is where a start-up
 * IPI with vector TRAMPOLINE_BASE >> 12 begins execution: real mode,
 * CS = 0x0700, IP = 0. Every address below is TRAMPOLINE_BASE plus an
 * offset within this block, so the code runs where it is copied.
 *
 * Real mode -> protected mode (own GDT) -> long mode on the boot page
 * tables (identity map still live) -> a 64-bit jump to the kernel's
 * high addresses. Each AP takes an index by one atomic increment of
 * ap_next_index (its claim); an index at or past ap_index_limit
 * (MAX_CPUS, and every claim after smp_start closes its window)
 * parks in ap_park before any stack is touched; any other takes its
 * stack and calls ap_start(index), which does not return. */
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"

#define TRAMPOLINE_BASE 0x7000
#define AT(label) (TRAMPOLINE_BASE + ((label) - trampoline_start))

#define SEL_CODE32 0x08
#define SEL_DATA   0x10
#define SEL_CODE64 0x18

#define CR4_PAE   0x20
#define EFER_MSR  0xC0000080
#define EFER_LME  0x100
#define CR0_PE    0x00000001
#define CR0_PG    0x80000000

#define AP_STACK_SHIFT 14               /* 16KB; must match smp.c */

    .section .rodata
    .align PAGE_SIZE
    .globl trampoline_start, trampoline_end
trampoline_start:
    .code16
    cli
    cld
    xorw %ax, %ax
    movw %ax, %ds
    lgdtl AT(tramp_gdt_ptr)
    movl %cr0, %eax
    orl $CR0_PE, %eax
    movl %eax, %cr0
    ljmpl $SEL_CODE32, $AT(tramp32)

    .code32
tramp32:
    movw $SEL_DATA, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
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
    ljmpl $SEL_CODE64, $AT(tramp64)

    .code64
tramp64:
    movw $SEL_DATA, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
    xorl %eax, %eax
    movw %ax, %fs
    movw %ax, %gs
    movabsq $ap_next_index, %rbx
    movl $1, %eax
    lock xaddq %rax, (%rbx)             /* rax = my index: the claim */
    movabsq $ap_index_limit, %rbx
    cmpq (%rbx), %rax
    jae 1f                              /* no stack for this index */
    movq %rax, %rdi
    leaq 1(%rax), %rcx
    shlq $AP_STACK_SHIFT, %rcx          /* (index + 1) * stack size */
    movabsq $ap_stacks, %rsp
    addq %rcx, %rsp                     /* top of my stack, 16-aligned */
    xorl %ebp, %ebp
    movabsq $ap_start, %rax
    call *%rax
    ud2
1:  movabsq $ap_park, %rax
    jmp *%rax                           /* parked out of this page */

    .align 8
tramp_gdt:
    .quad 0
    .quad 0x00CF9A000000FFFF            /* 32-bit code */
    .quad 0x00CF92000000FFFF            /* data */
    .quad 0x00AF9A000000FFFF            /* 64-bit code */
tramp_gdt_ptr:
    .word tramp_gdt_ptr - tramp_gdt - 1
    .long AT(tramp_gdt)
trampoline_end:

    /* A parked AP: masked, halted for good, on the boot tables; no
     * stack, no per-CPU record, never counted online. In the kernel's
     * text, so it does not run from the trampoline's page. */
    .text
    .globl ap_park
ap_park:
    cli
2:  hlt
    jmp 2b
