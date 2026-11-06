/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The user floating-point state (hal/fpu.h). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("hal/fpu.c"). */
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/mmu_prims.h"
#include "arch/x86_64/hal/user.h"
#include "syscall/dispatch_prims.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "lib/string.h"
#include "lib/panic.h"

#define CR0_MP (UINT64_C(1) << 1)
#define CR0_EM (UINT64_C(1) << 2)
#define CR0_TS (UINT64_C(1) << 3)
#define CR0_NE (UINT64_C(1) << 5)
#define CR4_OSFXSR     (UINT64_C(1) << 9)
#define CR4_OSXMMEXCPT (UINT64_C(1) << 10)

#define MXCSR_DEFAULT 0x1f80u           /* every exception masked, round to nearest */

/* The reset image, recorded once by the boot CPU. */
static _Alignas(FPU_AREA_ALIGN) uint8_t reset_image[FPU_AREA_SIZE];
static uint8_t reset_recorded;

static inline void fxsave(void *area)
{
    __asm__ volatile ("fxsave64 %0" : "=m"(*(uint8_t (*)[FPU_AREA_SIZE])area) : : "memory");
}

static inline void fxrstor(const void *area)
{
    __asm__ volatile ("fxrstor64 %0" : : "m"(*(const uint8_t (*)[FPU_AREA_SIZE])area) : "memory");
}

void fpu_init_cpu(void)
{
    write_cr4(read_cr4() | CR4_OSFXSR | CR4_OSXMMEXCPT);
    write_cr0((read_cr0() & ~(CR0_EM | CR0_TS)) | CR0_MP | CR0_NE);
    uint32_t mxcsr = MXCSR_DEFAULT;
    __asm__ volatile ("fninit\n\tldmxcsr %0" : : "m"(mxcsr) : "memory");
    if (!reset_recorded) {
        fxsave(reset_image);
        reset_recorded = 1;
    }
}

static void *area_of(struct thread *t)
{
    if (t->fpu == NULL)
        panic("thread %lu crosses to or from ring 3 with no fpu area", thread_tid(t));
    return t->fpu;
}

void fpu_user_entered(void)
{
    fxsave(area_of(this_ccb()->current));
}

void fpu_user_return(struct thread *t)
{
    fxrstor(area_of(t));
}

void fpu_area_init(void *area)
{
    if (!reset_recorded)
        panic("fpu: no reset image yet");
    memcpy(area, reset_image, FPU_AREA_SIZE);
}

void fpu_area_copy(void *dst, const void *src)
{
    memcpy(dst, src, FPU_AREA_SIZE);
}

/* rt_sigreturn's image (syscall/dispatch_prims.h): FPSTATE_LEN bytes
 * from the user address w, checked by the dispatcher, into the
 * current thread's area, which the return to ring 3 loads. FXRSTOR
 * faults in ring 0 on a reserved MXCSR bit, so MXCSR is cut to the
 * mask the reset image reports (bytes 28..31; 0xFFBF when it reports
 * none); nothing else in the image can fault. */
uint64_t copy_in_fpu(uint64_t w)
{
    _Alignas(FPU_AREA_ALIGN) uint8_t img[FPU_AREA_SIZE];
    uint64_t left = uaccess_copy_in(img, (const void *)w, FPU_AREA_SIZE);
    if (left != 0)
        return left;
    uint32_t mxcsr, mask;
    memcpy(&mxcsr, img + 24, sizeof mxcsr);
    memcpy(&mask, reset_image + 28, sizeof mask);
    if (mask == 0)
        mask = 0xffbf;
    mxcsr &= mask;
    memcpy(img + 24, &mxcsr, sizeof mxcsr);
    memcpy(area_of(this_ccb()->current), img, FPU_AREA_SIZE);
    return 0;
}
