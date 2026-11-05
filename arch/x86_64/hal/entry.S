/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Interrupt and exception entry. Trusted; implements the HAL's "entry
 * and exit" guarantee (arch/INVARIANTS.md). Axiom in
 * arch/x86_64/INVARIANTS.md ("hal/entry.S").
 *
 * Every vector has a stub that pushes a dummy error code when the CPU
 * did not, then the vector number, then all general registers, and
 * calls intr_dispatch(frame) with a pointer to the resulting
 * struct trap_frame (hal/trap.h). On return the registers are
 * restored exactly and iretq resumes the interrupted context.
 *
 * Ring 3. An entry from ring 3 (the frame's cs has RPL 3) swaps GS so
 * %gs is this CPU's CCB, and clears AC (SMAP's override) when SMAP is
 * on; the CPU took the stack from the TSS's rsp0, the current
 * thread's stack top (hal/user.c). The return to ring 3, after
 * sched_irq_exit, calls user_return_prepare with the frame and swaps
 * GS back; hal/user_entry.S's user_enter joins at intr_return_user
 * with a frame it built. Interrupts are masked throughout the exit
 * path: the gates are interrupt gates and the dispatcher returns
 * masked (a ring-3 fault's handler unmasks and never returns).
 *
 * Stack alignment: the CPU aligns rsp to 16 before pushing the 5-word
 * interrupt frame; with the error code that is 48 bytes, so rsp is
 * 0 mod 16 here. Vector (8) plus 15 registers (120) make 128, so rsp
 * is 0 mod 16 at the call, as the ABI requires.
 */

    .section .text

/* Vectors on which the CPU pushes an error code. */
.macro STUB vec
    .align 8
stub_\vec:
.if \vec == 8 || \vec == 10 || \vec == 11 || \vec == 12 || \vec == 13 || \vec == 14 || \vec == 17 || \vec == 21 || \vec == 29 || \vec == 30
.else
    pushq $0
.endif
    pushq $\vec
    jmp intr_common
.endm

.irp vec, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31, \
          32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63, \
          64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95, \
          96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127, \
          128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159, \
          160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191, \
          192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223, \
          224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255
    STUB \vec
.endr

intr_common:
    testl $3, 24(%rsp)                  /* cs: from ring 3? */
    jz 1f
    swapgs
    cmpb $0, smap_enabled(%rip)
    je 1f
    clac
1:
    pushq %rax
    pushq %rbx
    pushq %rcx
    pushq %rdx
    pushq %rsi
    pushq %rdi
    pushq %rbp
    pushq %r8
    pushq %r9
    pushq %r10
    pushq %r11
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    cld
    movq %rsp, %rdi
    call intr_dispatch
    call sched_irq_exit                 /* preempt if asked and allowed */
    testl $3, 144(%rsp)                 /* cs: back to ring 3? */
    jz intr_return
    movq %rsp, %rdi
    call user_return_prepare            /* rsp0, kstack_top and the space, for this CPU */
    .globl intr_return_user
intr_return_user:
    swapgs
intr_return:
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %r11
    popq %r10
    popq %r9
    popq %r8
    popq %rbp
    popq %rdi
    popq %rsi
    popq %rdx
    popq %rcx
    popq %rbx
    popq %rax
    addq $16, %rsp                      /* vector, error code */
    iretq

/* Table of stub addresses, indexed by vector; idt.c builds gates from it. */
    .section .rodata
    .align 8
    .globl intr_stubs
intr_stubs:
.irp vec, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31, \
          32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63, \
          64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95, \
          96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127, \
          128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159, \
          160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191, \
          192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223, \
          224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255
    .quad stub_\vec
.endr
