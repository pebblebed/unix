/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The boot exercise's ring-3 program: a position-independent blob the
 * exercise copies into a user page and runs two threads of
 * (boot/start.c, ring3_selftest). It names no kernel symbol; its
 * strings are reached rip-relative within the blob. Linux x86_64
 * convention: rax the number, rdi, rsi, rdx the arguments, syscall,
 * the result in rax (syscall/syscall.h).
 *
 * rdi on entry is the mode. Mode 0: write a greeting; ask write to
 * read from a kernel address (refused by the dispatcher's check) and
 * from an unmapped user address (the copy primitive faults at its
 * site and reports the remainder), checking each answer is -EFAULT
 * and saying so; exit(0), or exit(1) if the kernel answered anything
 * else. Mode 1: write the greeting, then load from an unmapped user
 * address: the page fault ends the thread. */
    .section .rodata
    .balign 16
    .globl user_test_start, user_test_end
user_test_start:
    movq %rdi, %r12
    leaq .Lhello(%rip), %rsi
    movq $.Lhello_len, %rdx
    movq $1, %rdi
    movq $1, %rax                       /* SYS_write */
    syscall
    cmpq $1, %r12
    je .Lfault
    movq $0xffff800000000000, %rsi      /* a kernel address */
    movq $16, %rdx
    movq $1, %rdi
    movq $1, %rax
    syscall
    cmpq $-14, %rax                     /* ERR(EFAULT) */
    jne .Lbad
    leaq .Lrefused(%rip), %rsi
    movq $.Lrefused_len, %rdx
    movq $1, %rdi
    movq $1, %rax
    syscall
    movq $0x10000000, %rsi              /* inside the user half, unmapped */
    movq $16, %rdx
    movq $1, %rdi
    movq $1, %rax
    syscall
    cmpq $-14, %rax                     /* ERR(EFAULT), from the site's fix-up */
    jne .Lbad
    leaq .Lunmapped(%rip), %rsi
    movq $.Lunmapped_len, %rdx
    movq $1, %rdi
    movq $1, %rax
    syscall
    movq $0, %rdi
    movq $60, %rax                      /* SYS_exit(0) */
    syscall
.Lbad:
    movq $1, %rdi
    movq $60, %rax                      /* SYS_exit(1) */
    syscall
.Lfault:
    movq $0x10000000, %rax              /* unmapped in the exercise's space */
    movq (%rax), %rax                   /* #PF: the thread is killed */
    jmp .Lbad
.Lhello:
    .ascii "user: hello from ring 3\n"
    .set .Lhello_len, . - .Lhello
.Lrefused:
    .ascii "user: the kernel refused a kernel pointer\n"
    .set .Lrefused_len, . - .Lrefused
.Lunmapped:
    .ascii "user: the kernel refused an unmapped pointer\n"
    .set .Lunmapped_len, . - .Lunmapped
user_test_end:
