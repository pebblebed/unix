/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The x87, SSE and MXCSR state of a user thread: the registers a
 * ring-3 program may use that the kernel never does (the kernel is
 * built -mgeneral-regs-only). The four functions below the bring-up
 * are hal/fpu.c, generated from hal/fpu_defer.lean; the bring-up, the
 * bytes of an image and rt_sigreturn's copy are hal/fpu_image.c,
 * trusted; the instructions are hal/fpu_prims.h
 * (arch/x86_64/INVARIANTS.md, "hal/fpu.c").
 *
 * The rule: a thread's state is in the registers of the CPU that
 * holds it, else in its area. A CPU holds a thread when its owner
 * word names the thread and the thread's mark names the CPU (a
 * per-CPU word and a word in the area's frame, hal/fpu_prims.h).
 * Nothing is saved at an entry from ring 3: the registers stay live
 * while the thread is in the kernel. They are saved when someone
 * needs the area or the CPU: schedule saves the thread it switches
 * from (fpu_sync before ctx_switch, scheduler/loop.c), and
 * fpu_area_init and fpu_area_copy save the calling thread before
 * they clear its mark and write or read an area. Every return to
 * ring 3 loads the area (fpu_user_return, from user_return_prepare)
 * unless this CPU still holds the thread. fpu_sync masks interrupts
 * from its test to its save, and the return is masked from its test
 * or its load to the crossing, so no switch falls inside either.
 * The area is FXSAVE's 512 bytes; a thread's area is a frame of its
 * unit (threads/thread_alloc.c), so XSAVE's larger image fits when
 * AVX is enabled (it is not: CR4.OSXSAVE stays clear, and an AVX
 * instruction in ring 3 is #UD). The rule as a machine is
 * hal/fpu.lean; this code is hal/fpu_defer.lean's, in the
 * scheduler's own loop: a thread in ring 3 always has its own
 * registers and the CPU no other thread's (user_registers_defer,
 * no_other_in_ring3), a read of an area reads the thread's state
 * (read_is_state), a thread that is not running has its state in its
 * area (off_cpu_saved); under x86-TSO, hal/fpu_defer_tso.lean. */
#pragma once
#include <stdint.h>

#define FPU_AREA_SIZE  512              /* FXSAVE64's image */
#define FPU_AREA_ALIGN 16

struct thread;

/* Per CPU, at bring-up: CR4.OSFXSR and CR4.OSXMMEXCPT, CR0.EM and
 * CR0.TS clear, CR0.MP and CR0.NE set, the x87 and MXCSR reset. The
 * boot CPU also records the reset image every new area starts from. */
void fpu_init_cpu(void);

/* The forced save: t's registers go to its area if this CPU holds
 * them (its owner word names t and t's mark names this CPU), and
 * nothing happens otherwise (t's area is its state already, or t has
 * no area). schedule calls it for the thread it switches from; the
 * two functions below call it for the calling thread. Any context:
 * it masks interrupts from the test to the save. */
void fpu_sync(struct thread *t);

/* The current thread t is about to return to ring 3: its area goes
 * to the registers, unless this CPU holds it already. Masked
 * (user_return_prepare's context). */
void fpu_user_return(struct thread *t);

/* A fresh area: the reset state (what exec gives the new image).
 * Thread context. The calling thread's live registers are saved to
 * its own area first and its mark cleared, so they are loaded afresh
 * at its next return: an area a thread writes is its own or no
 * thread's (a start block, a frame). */
void fpu_area_init(void *area);

/* One area to another (what clone gives the child, a signal frame's
 * image). As above: when src is the calling thread's own area, the
 * save before the copy is what makes it the thread's registers. */
void fpu_area_copy(void *dst, const void *src);
