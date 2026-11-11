Thread invariants.

A thread is the unit of scheduling, and nothing else. It is not a
process and it does not own an address space. Kernel threads, user
threads, and address spaces are separate entities; the relationships
among them are built by clone (see proc/INVARIANTS.md).


Definitions
-----------

Thread: a kernel stack, a saved register context, a priority, and a
scheduler state (running, runnable, blocked, as in the root file).

Kernel thread: a thread that never returns to user mode. It has no
user context. Interrupt threads are kernel threads.

User thread: a thread that has a user register context and an
attached address space, and that returns to user mode when its kernel
entry ends.

Attached address space: the address space installed in the MMU while a
user thread runs. A thread is attached to at most one address space; an
address space may have any number of threads attached.

Record: the `struct thread` (thread.h), whole cache lines split by
writer. Every record but the idle threads' comes from the thread
cache; a CPU's idle thread is the record embedded in its CCB
(scheduler/ccb.h), the boot context on the boot stack.

Unit: a record together with the turnstile it was born with and a
kernel stack (vm/kstack.h). Units are made from the slab and the
stack cache and live, when free, on the thread cache
(thread_alloc.c), a list under the core lock tcache.

Zombie: a thread that has called thread_exit and not yet been
recycled. It is on the zombie list, a push-only list taken whole by
the reaper, or on the reaper's list (`reaping`), and is RUNNING until
the thread switched to after its final switch-out publishes BLOCKED.

Reaper: the kernel thread that, every REAP_TICKS, calls thread_reap,
and again after a yield while a pass leaves a zombie unpublished. A
pass (thread_life.c, generated from thread_life.lean) takes the flag
thread_reap_busy or returns, takes the zombie list when its own list
is empty, and hands each zombie at the head whose state reads BLOCKED
to thread_free, which returns the unit to the cache with the record
zeroed. A pass never waits.

tid: a thread's number for messages, from one counter, never reused.
The address of a record is reused when its unit is.


Relies
------

The HAL can create a fresh register context that will begin execution
at a given kernel entry point on a given stack, and can switch between
contexts. (arch/INVARIANTS.md)

Kernel stacks come from a dedicated allocator that never hands the
same stack to two live threads and maps an unmapped guard page below
each, and records from the slab, aligned to their size.
(vm/INVARIANTS.md, "Kernel stacks"; memory_management/INVARIANTS.md,
"Slab")

A thread switched away from is published RUNNABLE or BLOCKED only
after the switch has completed, by the thread switched to, so a
thread whose state reads BLOCKED after it called thread_exit is on no
CPU and its stack is dead. (scheduler/INVARIANTS.md, "Switches
publish late"; proved in scheduler/loop.lean)

The scheduler honours thread state and priority as stated in
scheduler/INVARIANTS.md. What the lifetime theorem takes from it is
scheduler/loop.lean's invariant, brought to thread_life.lean's
program by a simulation and not proved again: a thread on a CPU is
RUNNING; a RUNNING worker has one owner; a thread whose wake is in
flight is WAKING; a worker on a run queue is RUNNABLE or in a window
that makes it WAKING or RUNNING. (scheduler/loop_step.lean,
`inv_reach`; of the program with the real queues and wake lists,
scheduler/whole_thm.lean, where a thread on a wake list is WAKING:
`listed_waking`)

No one wakes an exited thread, and a thread a wake is aimed at does
not exit before that wake's compare-and-swap. This is the discipline
the lifetime theorem assumes (thread_life_step.lean, `Allowed`); it
is not a theorem over the programs together. A wake is made by
whoever holds the thread's enrolment, on a sleep queue
(scheduler/INVARIANTS.md), a turnstile (concurrency/INVARIANTS.md;
turnstile_step.lean, `fifos`, `wake_finds_blocked`) or a callout for
itself (time/INVARIANTS.md), and a creation names a record from the
cache; a thread calls thread_exit running, holding no lock, enrolled
nowhere, with no callout armed for it (the discipline of
thread_exit's callers, scheduler/sched.h).


Guarantees
----------

One stack per thread. Every thread has exactly one kernel stack, used
by that thread alone, for its whole life: the unit's stack, laid out
at creation (sched.c, thread_new) and returned with the unit by the
reaper, after the final switch-out is published. The idle thread's is
its CPU's boot stack, never freed.

A thread's kernel stack never overflows into anything else. The
maximum kernel stack depth on any path is bounded; recursion on kernel
entry paths is forbidden. Below every thread's stack is an unmapped
guard page (vm/INVARIANTS.md, "Kernel stacks"), so an overrun is a
fault, fatal and reported on the CPU's reserved stack (root
INVARIANTS.md, "Kernel-mode faults"), not a write into a neighbour.
The idle threads' stacks, the boot CPU's boot stack and the
application processors' static stacks, have no guard.

Thread identity is stable. A thread's identity does not change for its
whole life, and is not reused while any reference to it is live: a tid
is never reused, and a record is recycled only by thread_reap, after
the thread's final switch-out has been published. Proved
(thread_life_thm.lean, of thread_life.lean's program under the
discipline above): at thread_free the zombie's state is BLOCKED, it
is on no run queue, no CPU runs its context, has claimed it or has
switched from it without publishing, no wake of it is in flight, and
one CPU is there (`recycle_published`); it is on neither the zombie
list nor the reaper's (`recycle_unlisted`), so it is freed once; and
from thread_exit's mark to that point it is RUNNING and owned or
BLOCKED, never RUNNABLE and never WAKING (`zombie_states`). BLOCKED
is also "on no wake list" (whole_thm.lean, `listed_waking`). That it
is on no turnstile chain is the discipline, read at
turnstile_step.lean, and is not proved here; thread_free panics on a
turnstile in use.

Creation never blocks. thread_alloc takes the core lock tcache only,
so the idle thread may create threads at bring-up; the cache holds
THREAD_CACHE_BOOT units from boot and is refilled from the slab only
by a creator that is a thread with preemption and interrupts on.

Attachment is explicit. A user thread's address space is set at
creation (sched.c, thread_create_user_frame: `space` in the record)
and changed by exec alone (proc/exec.c, once the new image is
complete and the thread is its group's only one), and installed in
the MMU by the HAL on every return to ring 3 (arch/x86_64/hal/user.c,
user_return_prepare: if the CPU has another root loaded it switches,
with interrupts masked, before the frame is restored) and around
every copy to or from user memory (uaccess_copy_in and
uaccess_copy_out, preemption off), so a thread is in ring 3, and
reaches user memory from the kernel, only with its own space loaded,
on whichever CPU it is on. No other code changes a thread's space. A
CPU may keep a user root loaded while it runs kernel threads (every
root carries the kernel half); vm/space.c's space_evict takes such a
root back before a destroy.

The floating-point state is the thread's. A user thread's x87, SSE
and MXCSR registers are in the hardware only while it is in ring 3:
the HAL saves them into the thread's own area (`fpu`, a frame of the
unit, threads/thread_alloc.c) at every entry from ring 3 and loads
them at every return (arch/x86_64/hal/fpu.h), and no kernel code
touches them, so the state follows the thread across a switch or a
migration. The area is written by the kernel only for a new image
(exec: the reset state) and a new thread (clone: the parent's, as
saved at that entry; the ring-3 selftest's bare threads: the reset
state), both before the thread next returns to ring 3.

The TLS base and the mask are the thread's. `utid` is the id user
space sees (the group's pid for its first thread, a number from the
same counter for the others; `tid` stays the kernel's own, for
messages). `fs_base` is loaded
into the FS base register on every return to ring 3 (arch_prctl
ARCH_SET_FS, clone's CLONE_SETTLS; the user cannot change it
otherwise), `sigmask` is read by the group's signal delivery, and
`clear_child_tid` is the user word the thread zeroes as it leaves
its group (proc/sys.c), and `alt_sp` and `alt_size` name its
alternate signal stack (sigaltstack; size 0 is none); exec resets
all of these but the mask.

Exit is terminal. A thread that has exited never runs again, and its
resources are released exactly once, after its final switch-out, by a
thread other than itself: thread_exit (thread_life.c, generated)
pushes the running thread on the zombie list with interrupts masked
(`exit_marks_running`) and switches away with SCHED_BLOCK, which
always switches (scheduler/loop.c: a non-idle blocker with nothing
runnable switches to idle); no one wakes it (the discipline), so it
is never claimed again (`zombie_states`); thread_reap alone takes the
list, one thread at a time (the flag), and recycles a zombie only
once its state reads BLOCKED (`recycle_published`). That
schedule(SCHED_BLOCK) does not return to thread_exit is not among the
theorems: the model puts a thread_exit that returned in a loop,
exited and never recycled, and the C panics there.
