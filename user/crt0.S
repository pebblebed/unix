/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The entry of a static program: rsp points at argc, argv and envp
 * follow (SysV x86-64 ABI); call main(argc, argv, envp) and exit the
 * group with its result. clone_thread(fn, stack): the raw clone whose
 * child, on the new stack, calls fn and exits. */
    .section .text
    .globl _start
_start:
    movq (%rsp), %rdi                   /* argc */
    leaq 8(%rsp), %rsi                  /* argv */
    leaq 8(%rsi,%rdi,8), %rdx           /* envp: after argv's NULL */
    andq $-16, %rsp
    call main
    movl %eax, %edi
    movl $231, %eax                     /* exit_group */
    syscall
1:  jmp 1b

/* Where a signal handler returns: rt_sigreturn, on the frame the
 * kernel left (what a libc's restorer does). */
    .globl sig_restorer
sig_restorer:
    movl $15, %eax
    syscall

    .globl clone_thread
clone_thread:
    pushq %r12                          /* callee-saved: the caller's, restored below */
    movq %rdi, %r12                     /* fn, in a register the syscall keeps */
    movq $0x10f00, %rdi                 /* CLONE_VM|FS|FILES|SIGHAND|THREAD */
    movq %rsi, %rsi                     /* the child's stack */
    xorq %rdx, %rdx
    xorq %r10, %r10
    xorq %r8, %r8
    movl $56, %eax                      /* clone */
    syscall
    testq %rax, %rax
    jnz 2f
    call *%r12                          /* the child, on its stack */
    xorq %rdi, %rdi
    movl $60, %eax                      /* exit (this thread) */
    syscall
2:  popq %r12                           /* the parent only: the child never returns */
    ret
