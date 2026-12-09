/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The bytes of a floating-point image and the per-CPU bring-up: what
 * of the user floating-point state is not the switch (hal/fpu.c,
 * generated). Trusted; axiom in arch/x86_64/INVARIANTS.md
 * ("hal/fpu_image.c"). */
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/fpu_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/mmu_prims.h"
#include "arch/x86_64/hal/user.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "lib/string.h"

#define CR0_MP (UINT64_C(1) << 1)
#define CR0_EM (UINT64_C(1) << 2)
#define CR0_TS (UINT64_C(1) << 3)
#define CR0_NE (UINT64_C(1) << 5)
#define CR4_OSFXSR     (UINT64_C(1) << 9)
#define CR4_OSXMMEXCPT (UINT64_C(1) << 10)

#define MXCSR_DEFAULT 0x1f80u           /* every exception masked, round to nearest */

/* The model's owner[c] (hal/fpu_prims.h). */
struct fpu_owner_slot fpu_owner[MAX_CPUS];

/* The reset image, recorded once by the boot CPU. */
static _Alignas(FPU_AREA_ALIGN) uint8_t reset_image[FPU_AREA_SIZE];
static uint8_t reset_recorded;

void fpu_init_cpu(void)
{
    write_cr4(read_cr4() | CR4_OSFXSR | CR4_OSXMMEXCPT);
    write_cr0((read_cr0() & ~(CR0_EM | CR0_TS)) | CR0_MP | CR0_NE);
    uint32_t mxcsr = MXCSR_DEFAULT;
    __asm__ volatile ("fninit\n\tldmxcsr %0" : : "m"(mxcsr) : "memory");
    if (!reset_recorded) {
        fpu_fxsave(reset_image);
        reset_recorded = 1;
    }
}

void fpu_image_reset(void *area)
{
    if (!reset_recorded)
        panic("fpu: no reset image yet");
    memcpy(area, reset_image, FPU_AREA_SIZE);
}

void fpu_image_copy(void *dst, const void *src)
{
    memcpy(dst, src, FPU_AREA_SIZE);
}

/* rt_sigreturn's image (syscall/dispatch_prims.h): FPSTATE_LEN bytes
 * from the user address w, checked by the dispatcher, into the
 * current thread's area, which the return to ring 3 loads: the
 * program's write of a thread's own area (hal/fpu_defer.lean, pcs 32
 * and 33: the forced save, the mark cleared, then the area), with the
 * image for its value, through fpu_area_copy. FXRSTOR faults (#GP) in
 * ring 0 on a reserved MXCSR bit, so an image with any bit set
 * outside the mask the reset image reports (bytes 28..31; 0xFFBF when
 * it reports none) is refused (non-zero return, area untouched,
 * dispatcher calls sys_sigreturn_fail -> SIGSEGV), matching Linux
 * x86_64's #GP fixup in restore_fpregs_from_user without taking a
 * ring-0 fault; nothing else in the image can fault. */
uint64_t copy_in_fpu(uint64_t w)
{
    if (!reset_recorded)
        panic("fpu: no reset image yet");
    _Alignas(FPU_AREA_ALIGN) uint8_t img[FPU_AREA_SIZE];
    _Static_assert(FPU_AREA_SIZE == FPSTATE_LEN, "the image fpu_image_in copies");
    uint64_t left = fpu_image_in(img, w);            /* emitted: syscall/ucopy.c, handed w unchanged */
    if (left != 0)
        return left;
    uint32_t mxcsr, mask;
    memcpy(&mxcsr, img + 24, sizeof mxcsr);
    memcpy(&mask, reset_image + 28, sizeof mask);
    if (mask == 0)
        mask = 0xffbf;
    if ((mxcsr & ~mask) != 0)
        return 1;
    fpu_area_copy(fpu_area_of(thread_self()), img);  /* clears the mark first */
    return 0;
}
