/* Copyright 2026 Pebblebed Management Company, LLC. */
/* User mode on x86_64: the crossings between ring 3 and the kernel
 * (syscall/sysret and the interrupt return, hal/user_entry.S), what
 * the kernel does before it returns to ring 3 (user_return_prepare),
 * the copy primitive with its fix-up table (the sites and the table
 * are hal/uaccess_site.S, emitted from hal/uaccess.lean), and the two system-call
 * primitives the proved dispatcher calls (syscall/dispatch_prims.h).
 * Trusted; axioms in arch/x86_64/INVARIANTS.md ("hal/user_entry.S",
 * "hal/user.c"); the contract is arch/INVARIANTS.md, "User memory
 * access" and "Entry and exit". */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct trap_frame;
struct space;

/* The selectors user mode runs with (hal/gdt.c): the user data and
 * code descriptors with RPL 3, in the order sysret wants them. */
#define USER_SS 0x1b
#define USER_CS 0x23

/* The vector field of a frame the syscall entry built: not a vector. */
#define FRAME_SYSCALL 0x100

/* RFLAGS for a fresh ring-3 context: IF and the reserved bit. */
#define RFLAGS_USER 0x202

/* Per CPU, after cpu_set_percpu_base: syscall/sysret on, the entry
 * point and the segment bases in their MSRs, the user GS base zero. */
void syscall_init_cpu(void);

/* This CPU's TSS gets `top` as its ring-0 stack (hal/gdt.c). */
void tss_set_rsp0(uint64_t top);

/* Begin running the current thread in ring 3 at rip with rsp and arg
 * in rdi, interrupts on. Thread context; the thread's space is set.
 * Does not return: the thread's kernel stack above the frame is dead. */
void user_enter(uint64_t rip, uint64_t rsp, uint64_t arg) __attribute__((noreturn));

/* Called by the entry code, interrupts masked, with the frame it is
 * about to return to ring 3 through, after sched_irq_exit: first the
 * group's pending exit, if any (proc/proc.h, proc_return_to_user,
 * which then never returns); then the TSS's rsp0 and the CCB's
 * kstack_top become the current thread's stack top, and the thread's
 * space is loaded if this CPU has another (threads/INVARIANTS.md,
 * "Attachment is explicit"). */
void user_return_prepare(struct trap_frame *f);

/* Return to ring 3 through the frame f, which is on the current
 * thread's kernel stack and 16-byte aligned: rsp becomes f, then the
 * interrupt's return path. Thread context. Does not return. */
void user_return_to(struct trap_frame *f) __attribute__((noreturn));

/* The frame at the top of thread t's kernel stack: where an entry
 * from ring 3 left it (every such entry lands at the top), and where
 * exec builds the one it enters the new image through. */
struct thread;
struct trap_frame *user_frame(struct thread *t);

/* The syscall entry's C: rax = syscall_dispatch(rax, rdi, rsi, rdx,
 * r10, r8), the Linux x86_64 convention. Thread context, interrupts
 * on. */
void syscall_glue(struct trap_frame *f);

/* Copy n bytes from the user range src to the kernel buffer dst
 * through one user-access site (hal/uaccess_site.S). Returns the bytes
 * not copied: 0, or the count left when the site faulted. The caller
 * has checked the range is inside the user half (the dispatcher's
 * proof); thread context, no core lock held, so the fault is the
 * thread's own (root INVARIANTS.md, "Kernel-mode faults"). The copy
 * runs with the calling thread's space installed on this CPU and
 * preemption off: a thread that blocked or was preempted inside a
 * syscall may resume on a CPU holding another root, and the user
 * half it reaches must be its own. */
uint64_t uaccess_file_in(void *dst, const void *src, uint64_t n);
uint64_t uaccess_file_out(void *dst, const void *src, uint64_t n);
uint64_t uaccess_copy_in(void *dst, const void *src, uint64_t n);

/* The same the other way: n bytes from the kernel buffer src to the
 * user range dst, through the second site. */
uint64_t uaccess_copy_out(void *dst, const void *src, uint64_t n);

/* A kernel-mode page fault below USER_TOP at a user-access site: move
 * the frame's rip to the site's landing and report true; false
 * otherwise, and the fault is fatal. Called by intr_dispatch. */
bool uaccess_fixup(struct trap_frame *f);

/* An exception taken in ring 3: the thread's own, in thread context.
 * When its group handles the signal the exception means, the frame is
 * rewritten to enter the handler and this returns, masked, to the
 * entry code; otherwise it reports the fault, counts it in
 * user_killed and ends the thread. Called by intr_dispatch, interrupts
 * masked. */
void user_fault(struct trap_frame *f);

/* The boot exercise's counters: threads that called exit, the status
 * the last one gave, and threads killed by a fault. */
extern uint64_t user_exited, user_exit_status, user_killed;
