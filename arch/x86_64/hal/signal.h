/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The signal frame: what the kernel writes on a user stack to run a
 * handler and reads back at rt_sigreturn, in Linux x86_64's layout
 * (struct rt_sigframe: the return address, a struct ucontext, a
 * struct siginfo, and the FXSAVE image the ucontext points to), and
 * the rewriting of a thread's ring-3 frame on the way in and out.
 * Trusted; axiom in arch/x86_64/INVARIANTS.md ("hal/signal.c"). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct trap_frame;
struct thread;

/* One delivery, as proc/signal.c decided it. */
struct signal_delivery {
    uint64_t sig;
    uint64_t handler;           /* the user function */
    uint64_t restorer;          /* where the handler returns: the frame's return address */
    uint64_t oldmask;           /* the mask to restore: uc_sigmask */
    int32_t code;               /* si_code */
    uint64_t addr;              /* si_addr for a fault; 0 otherwise */
    uint32_t pid, uid;          /* si_pid and si_uid for a sent signal; 0 for a fault */
    uint64_t error, trapno;     /* the fault's error code and vector, 0 otherwise */
    bool on_alt;                /* build the frame on the alternate stack */
    uint64_t alt_sp, alt_size;  /* the thread's alternate stack, size 0 when none */
    bool alt_active;            /* the interrupted context was already on it */
};

/* Deliver: place the frame below the interrupted stack pointer less
 * the red zone, or at the top of the alternate stack, write it and
 * the thread's floating-point image to user memory, and rewrite f to
 * enter the handler (rdi the signal, rsi the siginfo, rdx the
 * ucontext, rsp at the return address) and to leave by the interrupt
 * return. False, with f unchanged, when the handler or the frame's
 * range is outside the user half or the write faults. Thread
 * context, interrupts on. */
bool signal_frame_push(struct trap_frame *f, struct thread *t, const struct signal_delivery *d);

/* rt_sigreturn: the user address of the frame's ucontext, which is
 * where the stack pointer is when the restorer makes the call. */
uint64_t signal_frame_sp(const struct trap_frame *f);

/* The floating-point image's user address named by the ucontext
 * image uc (SIGFRAME_UC_LEN bytes, in kernel memory); 0 for none. */
uint64_t signal_frame_fpstate(const uint8_t *uc);

/* Rewrite f from the ucontext image uc: every register, ring 3's
 * selectors, of the image's RFLAGS the bits Linux's FIX_EFLAGS names
 * (ID stays f's, IF set, IOPL 0), and the frame marked to leave by
 * the interrupt return so rcx and r11 are restored too. *mask
 * receives uc_sigmask. False, with f unchanged, when the context's
 * rip is outside the user half, its cs is not the user selector, or
 * (with UC_STRICT_RESTORE_SS in uc_flags) its ss is not. Emitted
 * (hal/sigreturn.c, from hal/sigreturn.lean). */
bool signal_frame_restore(struct trap_frame *f, const uint8_t *uc, uint64_t *mask);
