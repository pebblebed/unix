/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The ring-3 crossings that are not interrupts (hal/user.h): the
 * syscall entry and its sysret, the first entry into ring 3, and the
 * copy primitive with its user-access site. Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("hal/user_entry.S").
 *
 * syscall_entry. The CPU arrives with rcx = the user rip, r11 = the
 * user rflags, rflags masked by IA32_FMASK (interrupts off, AC off),
 * and the user's rsp: nothing may be pushed until the stack is the
 * thread's. swapgs makes %gs this CPU's CCB; the user rsp is parked in
 * the CCB, the kernel stack top loaded from it, and a frame of the
 * shape hal/entry.S builds (struct trap_frame) is pushed, so the
 * return path and user_return_prepare are the interrupt's. Then the
 * floating-point registers to the thread's area (fpu_user_entered,
 * hal/fpu.c) while interrupts are still off: once they are on the
 * thread can be preempted, and the registers are then another
 * thread's. Then
 * interrupts on, the dispatcher in thread context, interrupts off,
 * the preemption check, the return preparation, and sysretq with rcx
 * and r11 reloaded from the frame.
 *
 * user_enter(rip, rsp, arg). A frame as an interrupt from ring 3 would
 * have left it, with rdi = arg, rflags = IF, and the user selectors,
 * then the interrupt's return path: swapgs and iretq.
 *
 * user_return_to(f). rsp becomes f, a frame on this thread's stack,
 * then user_return_prepare and the interrupt's return path: how exec
 * and the first process enter ring 3 from C.
 *
 * uaccess_copy_in_raw(dst, src, n) and uaccess_copy_out_raw(dst, src,
 * n), called by hal/user.c with the thread's space installed and
 * preemption off. One rep movsb each between stac and clac when SMAP
 * is on (hal/mmu.c sets smap_enabled). A fault inside one (ring 0, below USER_TOP) is
 * sent by intr_dispatch to the landing named in the fix-up table,
 * where rcx holds the bytes not copied (rep movsb leaves rcx, rsi and
 * rdi at the faulting iteration). These two are the user-access
 * sites.
 *
 * Alignment: CCB_KSTACK_TOP is 16-byte aligned; the syscall frame is
 * 22 words, so rsp is 0 mod 16 at each call, as the ABI requires;
 * user_enter aligns rsp before it pushes the same 22 words. */
#include "arch/x86_64/hal/asm_offsets.h"

#define USER_SS         0x1b
#define USER_CS         0x23
#define RFLAGS_USER     0x202           /* IF and the reserved bit */
#define FRAME_SYSCALL   0x100

    .section .text

    .globl syscall_entry
syscall_entry:
    swapgs
    movq %rsp, %gs:CCB_USER_RSP
    movq %gs:CCB_KSTACK_TOP, %rsp
    pushq $USER_SS                      /* ss */
    pushq %gs:CCB_USER_RSP              /* rsp */
    pushq %r11                          /* rflags */
    pushq $USER_CS                      /* cs */
    pushq %rcx                          /* rip */
    pushq $0                            /* error */
    pushq $FRAME_SYSCALL                /* vector */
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
    call fpu_user_entered               /* masked: before anything can switch this thread out */
    sti
    movq %rsp, %rdi
    call syscall_glue
    cli
    call sched_irq_exit                 /* preempt if asked: the thread may resume elsewhere */
    movq %rsp, %rdi
    call user_return_prepare            /* rsp0, kstack_top and the space, for this CPU */
    cmpq $FRAME_SYSCALL, 120(%rsp)      /* the frame's vector: still a syscall's? */
    jne intr_return_user                /* rewritten (a signal, rt_sigreturn): every register by iretq */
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
    addq $16, %rsp                      /* vector, error */
    movq 0(%rsp), %rcx                  /* rip */
    movq 16(%rsp), %r11                 /* rflags */
    movq 24(%rsp), %rsp                 /* the user rsp; interrupts are masked until sysretq */
    swapgs
    sysretq

    .globl user_enter
user_enter:
    cli
    andq $-16, %rsp
    pushq $USER_SS                      /* ss */
    pushq %rsi                          /* rsp */
    pushq $RFLAGS_USER                  /* rflags */
    pushq $USER_CS                      /* cs */
    pushq %rdi                          /* rip */
    pushq $0                            /* error */
    pushq $0                            /* vector */
    pushq $0                            /* rax */
    pushq $0                            /* rbx */
    pushq $0                            /* rcx */
    pushq $0                            /* rdx */
    pushq $0                            /* rsi */
    pushq %rdx                          /* rdi = arg */
    pushq $0                            /* rbp */
    pushq $0                            /* r8 */
    pushq $0                            /* r9 */
    pushq $0                            /* r10 */
    pushq $0                            /* r11 */
    pushq $0                            /* r12 */
    pushq $0                            /* r13 */
    pushq $0                            /* r14 */
    pushq $0                            /* r15 */
    movq %rsp, %rdi
    call user_return_prepare
    jmp intr_return_user                /* hal/entry.S: swapgs, the pops, iretq */

    .globl user_return_to
user_return_to:
    cli
    movq %rdi, %rsp
    call user_return_prepare
    jmp intr_return_user

    .globl uaccess_copy_in_raw
uaccess_copy_in_raw:
    movq %rdx, %rcx
    cmpb $0, smap_enabled(%rip)
    je 1f
    stac
1:
.Luaccess_in_site:
    rep movsb
.Luaccess_in_landing:
    cmpb $0, smap_enabled(%rip)
    je 2f
    clac
2:
    movq %rcx, %rax                     /* bytes not copied */
    ret

    .globl uaccess_copy_out_raw
uaccess_copy_out_raw:
    movq %rdx, %rcx
    cmpb $0, smap_enabled(%rip)
    je 3f
    stac
3:
.Luaccess_out_site:
    rep movsb
.Luaccess_out_landing:
    cmpb $0, smap_enabled(%rip)
    je 4f
    clac
4:
    movq %rcx, %rax                     /* bytes not copied */
    ret

    .section .uaccess_fixup, "a"
    .balign 8
    .quad .Luaccess_in_site, .Luaccess_in_landing
    .quad .Luaccess_out_site, .Luaccess_out_landing
