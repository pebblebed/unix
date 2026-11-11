/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Generated from arch/x86_64/hal/uaccess.lean by `lake build
 * uaccess_gen`. Do not edit. The user-access sites: the two raw
 * copies hal/user.c calls with the thread's space installed and
 * preemption off, one rep movsb each between stac and clac when SMAP
 * is on, and the fix-up table that sends a fault at a site (ring 0,
 * CR2 below USER_TOP) to the instruction after it, where rcx holds
 * the bytes not copied. The Lean files hold the model, the proofs
 * (uaccess.lean: a checked copy stays in its range and returns the
 * residue; uaccess_table.lean: the table is complete) and the printer
 * that produced this text (uaccess_gen.lean). */

    .section .text

    .globl uaccess_copy_in_raw
uaccess_copy_in_raw:
    movq %rdx, %rcx
    cmpb $0, smap_enabled(%rip)
    je .Luaccess_3
    stac
.Luaccess_3:
    rep movsb
.Luaccess_4:
    cmpb $0, smap_enabled(%rip)
    je .Luaccess_6
    clac
.Luaccess_6:
    movq %rcx, %rax
    ret

    .globl uaccess_copy_out_raw
uaccess_copy_out_raw:
    movq %rdx, %rcx
    cmpb $0, smap_enabled(%rip)
    je .Luaccess_11
    stac
.Luaccess_11:
    rep movsb
.Luaccess_12:
    cmpb $0, smap_enabled(%rip)
    je .Luaccess_14
    clac
.Luaccess_14:
    movq %rcx, %rax
    ret

    .section .uaccess_fixup, "a"
    .balign 8
    .quad .Luaccess_3, .Luaccess_4
    .quad .Luaccess_11, .Luaccess_12
