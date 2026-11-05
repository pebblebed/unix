/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The executables the kernel can exec until files exist (PLAN.md,
 * item 13): static ELF files from user/Makefile, assembled into
 * .rodata, and the table proc/exec.c searches by name, ended by a
 * null entry. */
    .section .rodata
    .balign 16
init_start:
    .incbin "user/bin/init.elf"
init_end:
    .balign 16
hello_start:
    .incbin "user/bin/hello.elf"
hello_end:
name_init:  .asciz "init"
name_hello: .asciz "hello"

    .balign 8
    .globl user_images
user_images:
    .quad name_init, init_start, init_end
    .quad name_hello, hello_start, hello_end
    .quad 0, 0, 0
