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


Relies
------

The HAL can create a fresh register context that will begin execution
at a given kernel entry point on a given stack, and can switch between
contexts. (arch/INVARIANTS.md)

Kernel stacks come from a dedicated allocator that never hands the
same stack to two live threads. (memory_management/INVARIANTS.md)

The scheduler honours thread state and priority as stated in
scheduler/INVARIANTS.md.


Guarantees
----------

One stack per thread. Every thread has exactly one kernel stack, used
by that thread alone, for its whole life. The stack is not freed until
the thread can no longer run, which is after its final switch-out.

A thread's kernel stack never overflows into anything else. Stacks
have a guard region, and the maximum kernel stack depth on any path is
bounded; recursion on kernel entry paths is forbidden.

Thread identity is stable. A thread's identity does not change for its
whole life, and is not reused while any reference to it is live.

Attachment is explicit. A user thread's address space changes only by
an operation in this directory that also updates the MMU on the CPU
the thread runs on. No other code switches address spaces.

Exit is terminal. A thread that has exited never runs again, and its
resources are released exactly once, after its final switch-out, by a
thread other than itself.
