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

    .globl clone_thread
clone_thread:
    movq %rdi, %r12                     /* fn, callee-saved: survives the syscall */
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
2:  ret
