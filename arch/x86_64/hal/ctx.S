/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Context switch for x86_64. Trusted; axiom in arch/x86_64/INVARIANTS.md
 * ("hal/ctx.S").
 *
 * ctx_switch(save_rsp, new_rsp): called from C, so only the callee-
 * saved registers and rsp are context; everything else is dead at a
 * call. Interrupt state is whatever the caller had; the scheduler
 * calls it masked. A thread switched out here resumes here.
 *
 * ctx_entry: where a new thread's first ctx_switch "returns" to. The
 * frame ctx_stack_init built has fn in r12 and arg in r13, and leaves
 * rsp 16-byte aligned, as a call site must. */
    .section .text

    .globl ctx_switch
ctx_switch:
    pushq %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    movq %rsp, (%rdi)
    movq %rsi, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    popq %rbp
    ret

    .globl ctx_entry
ctx_entry:
    movq %r12, %rdi
    movq %r13, %rsi
    call thread_start
    ud2                                 /* thread_start does not return */
