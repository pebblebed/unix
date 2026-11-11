/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel link layout. KERNEL_VMA and KERNEL_LMA repeat layout.h. */
ENTRY(_start)

KERNEL_VMA = 0xffffffff80000000;
KERNEL_LMA = 0x100000;

SECTIONS
{
    . = KERNEL_VMA + KERNEL_LMA;
    _kernel_start = .;

    /* The multiboot header must be first: it is the start of the flat
     * image, and the a.out-kludge fields in it describe the image in
     * physical addresses. */
    .boot ALIGN(4K) : AT(ADDR(.boot) - KERNEL_VMA)
    {
        KEEP(*(.multiboot))
        *(.boot.text)
    }

    .text ALIGN(4K) : AT(ADDR(.text) - KERNEL_VMA)
    {
        *(.text .text.*)
    }

    .rodata ALIGN(4K) : AT(ADDR(.rodata) - KERNEL_VMA)
    {
        *(.rodata .rodata.*)
        /* The user-access sites and their landings (hal/uaccess_site.S,
         * emitted from hal/uaccess.lean; read by hal/user.c's
         * uaccess_fixup). */
        . = ALIGN(8);
        uaccess_fixup_start = .;
        KEEP(*(.uaccess_fixup))
        uaccess_fixup_end = .;
    }

    .data ALIGN(4K) : AT(ADDR(.data) - KERNEL_VMA)
    {
        *(.data .data.*)
    }
    _edata = .;

    .bss ALIGN(4K) : AT(ADDR(.bss) - KERNEL_VMA)
    {
        _bss_start = .;
        *(COMMON)
        *(.bss .bss.*)
        _bss_end = .;
    }

    _kernel_end = .;

    /DISCARD/ : { *(.eh_frame) *(.note.*) *(.comment) }
}
