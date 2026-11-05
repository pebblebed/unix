System call invariants.

This directory owns the dispatch table, argument fetching, and the
Linux ABI contract. It is the only place that knows syscall numbers.
The architecture provides the entry trap; everything after the
registers are saved is here.

The dispatcher is emitted from dispatch.lean (dispatch.c, through
dispatch_gen.lean; syscall.h is the numbers, the bound SYS_WRITE_MAX
and the error convention; dispatch_prims.h the two trusted
primitives). Two calls so far, write and exit; the surface grows at
PLAN.md's item 12.


Definitions
-----------

Syscall: a kernel entry initiated by the user-mode trap instruction,
carrying a number and up to six word-sized arguments in registers.

ABI target: the Linux syscall numbers, argument layouts, struct
layouts, and errno values for the architecture, as of the Linux
version named in this directory's ABI file. Behaviour not documented
there and not observable by a conforming static binary is
unconstrained.

User pointer: an argument that is to be interpreted as an address in
the calling thread's user half. It is data until checked; see the root
privilege guarantee.


Relies
------

The architecture saves the full user register context on entry, calls
one dispatch function with it, and restores it on return.
(arch/INVARIANTS.md)

The architecture provides copy-in and copy-out primitives that fail
cleanly on an unmapped or non-user address rather than faulting the
kernel. (arch/INVARIANTS.md)


Guarantees
----------

Every syscall number maps to exactly one handler, or to ENOSYS. The
table is total; there is no undefined entry.

Arguments are checked before use. Every user pointer is bounds-checked
against the user half before any dereference, and every dereference
goes through copy-in or copy-out. Kernel code never dereferences a
user pointer directly. Proved for the dispatcher (dispatch.lean,
`site_checked`): in every reachable state of any number of CPUs
running the dispatcher on any numbers and arguments, a CPU at the one
statement that calls the copy primitive, `left = sys_write_user(p,
n)`, holds `n <= SYS_WRITE_MAX` and `p + n <= USER_TOP`, so the range
lies inside the user half and is bounded; `calls_eq` and `prims_eq`
say that call is the dispatcher's only call and sys_exit its only
primitive, so no other statement of the emitted C reaches memory the
dispatcher does not own. The primitive is trusted to touch user
memory only at a user-access site in the architecture's table
(arch/x86_64/INVARIANTS.md, "hal/user_entry.S"); whether the range is
mapped is its answer, which the dispatcher turns into EFAULT. The
check is written `n < SYS_WRITE_MAX + 1 && p < USER_TOP - n + 1`, the
subtraction reached only when the first conjunct holds, so it does
not wrap in C.

Every syscall terminates, in steps bounded by a constant plus the
sizes of its arguments, excluding named waits. This is the root
"kernel entries terminate" guarantee, restated for the entry type that
accepts user-chosen arguments.

Errors are Linux's. A syscall that fails returns a negative errno from
the set Linux would return for the same situation, as documented in
the ABI file. A syscall that succeeds returns what Linux would return.

Interruption is honest. A syscall that blocks in a named wait and is
interrupted by a signal either completes, or returns EINTR (or
restarts, per the Linux rules for that call), with the kernel state
consistent in each case.
