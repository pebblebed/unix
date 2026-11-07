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
    .balign 16
t_abi_start:
    .incbin "user/bin/t_abi.elf"
t_abi_end:
    .balign 16
t_musl_start:
    .incbin "user/bin/t_musl.elf"
t_musl_end:
    .balign 16
t_thread_start:
    .incbin "user/bin/t_thread.elf"
t_thread_end:
name_init:  .asciz "init"
name_hello: .asciz "hello"
name_t_abi: .asciz "t_abi"
name_t_musl: .asciz "t_musl"
name_t_thread: .asciz "t_thread"

    .balign 8
    .globl user_images
user_images:
    .quad name_init, init_start, init_end
    .quad name_hello, hello_start, hello_end
    .quad name_t_abi, t_abi_start, t_abi_end
    .quad name_t_musl, t_musl_start, t_musl_end
    .quad name_t_thread, t_thread_start, t_thread_end
    .quad 0, 0, 0
