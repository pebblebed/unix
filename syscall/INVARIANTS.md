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
`sites_checked`): in every reachable state of any number of CPUs
running the dispatcher on any numbers and arguments, a CPU at any of
the seven calls that pass a user pointer to a primitive holds that
pointer's range bounded and inside the user half: write's `[p, p +
n)` with `n <= SYS_WRITE_MAX`; execve's path, each argv and envp
pointer read (`v + 8 * i` with `i < EXEC_ARGV_MAX` from the vector's
check) and each string pointer so read, each with EXEC_STR_MAX or
eight bytes; wait4's status word, four bytes and not NULL. The
invariant carries a checked pointer across the block that uses it
(execve's, wait4's) by pc range, since the pointers are not written
there. `calls_eq` lists every call of the dispatcher and `prims_eq`
every primitive, so a reader sees that the seven are the only calls
given a pointer and the rest take numbers. The primitives are
trusted to touch user memory only at the user-access sites in the
architecture's table (arch/x86_64/INVARIANTS.md, "hal/user_entry.S");
whether a range is mapped is their answer, which the dispatcher
returns as EFAULT. Each check is written `p < USER_TOP - bound + 1`
with the bound a constant, or `n < SYS_WRITE_MAX + 1 && p < USER_TOP
- n + 1` with the subtraction reached only when the first conjunct
holds, so none wraps in C. What the proof does not cover: the
primitives' bodies (the exec copies stop at a NUL within the bound,
byte by byte, so no byte past it is touched; that is inspection),
and pointers the primitives read from user memory and follow on
their own, of which there are none: every pointer execve follows is
read by a site and checked by the dispatcher before the next site.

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
