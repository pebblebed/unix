/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The x87, SSE and MXCSR state of a user thread: the registers a
 * ring-3 program may use that the kernel never does (the kernel is
 * built -mgeneral-regs-only). The four functions below the bring-up
 * are hal/fpu.c, generated from hal/fpu_entry.lean; the bring-up, the
 * bytes of an image and rt_sigreturn's copy are hal/fpu_image.c,
 * trusted; the instructions are hal/fpu_prims.h
 * (arch/x86_64/INVARIANTS.md, "hal/fpu.c").
 *
 * The rule: a thread's state is the hardware's only while the thread
 * is in ring 3. Every entry from ring 3 saves it into the thread's
 * area (fpu_user_entered, from syscall_entry and intr_dispatch) and
 * every return to ring 3 loads it from there (fpu_user_return, from
 * user_return_prepare), unless the registers are still that thread's:
 * this CPU last loaded this thread's area, the area was last loaded
 * here, and nothing but the save has written it since (a per-CPU
 * owner word and a mark in the area's frame, hal/fpu_prims.h). Both
 * the save and the load or its test run with interrupts
 * off from the crossing to the save and from the load to the
 * crossing, so no switch falls between them and a thread that is
 * switched out, migrated or preempted inside the kernel finds its
 * registers as it left them, and the kernel's own code sees no
 * floating-point state at all. The area is FXSAVE's 512 bytes; a
 * thread's area is a frame of its unit (threads/thread_alloc.c), so
 * XSAVE's larger image fits when AVX is enabled (it is not: CR4.OSXSAVE
 * stays clear, and an AVX instruction in ring 3 is #UD). The rule as
 * a machine is hal/fpu.lean; the code that loads at every return is
 * hal/fpu_entry.lean's program, proved that machine (abs_reach), and
 * this code is hal/fpu_lazy.lean's, proved to refine that one
 * (lazy_refines): a thread in ring 3 always has its own registers
 * (user_registers_lazy; under x86-TSO, hal/fpu_lazy_tso.lean). */
#pragma once
#include <stdint.h>

#define FPU_AREA_SIZE  512              /* FXSAVE64's image */
#define FPU_AREA_ALIGN 16

struct thread;

/* Per CPU, at bring-up: CR4.OSFXSR and CR4.OSXMMEXCPT, CR0.EM and
 * CR0.TS clear, CR0.MP and CR0.NE set, the x87 and MXCSR reset. The
 * boot CPU also records the reset image every new area starts from. */
void fpu_init_cpu(void);

/* The current thread has just entered the kernel from ring 3 (an
 * interrupt or a syscall): its registers go to its area. Masked,
 * and masked since the crossing: a thread preempted before the save
 * would save whatever the CPU it resumed on last loaded. */
void fpu_user_entered(void);

/* The current thread t is about to return to ring 3: its area goes
 * to the registers, unless they hold it already. Masked
 * (user_return_prepare's context). */
void fpu_user_return(struct thread *t);

/* A fresh area: the reset state (what exec gives the new image).
 * Thread context. An area a thread writes is its own or no thread's
 * (a start block, a frame): the calling thread's registers are
 * loaded afresh at its next return. */
void fpu_area_init(void *area);

/* One area to another (what clone gives the child). As above. */
void fpu_area_copy(void *dst, const void *src);
