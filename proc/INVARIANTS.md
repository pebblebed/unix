Process invariants.

There is one creation primitive: clone. A process, in the UNIX sense,
is a particular pattern of sharing among threads, address spaces, and
the other resources listed below; it is not a kernel object of its own.
fork, vfork and pthread_create are all clone with particular flags, and
nothing in the kernel treats them as distinct beyond their flags.


Definitions
-----------

clone: create a new thread, choosing for each shareable resource
whether the new thread shares the caller's or receives a copy (or a
fresh one). The choice is made independently per resource, by flag.

Shareable resources: the address space; the file descriptor table; the
filesystem context (root, cwd, umask); the signal handler table; the
thread group; the credentials. This list is the list of things that
have a clone flag. Nothing else is shared or copied by clone.

Thread group: the set of threads that share a thread-group identity,
which is what user space sees as a PID. Signals addressed to a process
are addressed to its thread group. One thread in the group is its
leader.

fork: clone with no sharing: every resource is copied.

vfork: clone sharing the address space, with the caller suspended
until the child execs or exits.

pthread_create: clone sharing everything, in the same thread group.

exec: replace the calling thread's address space with one built from an
executable file, by a binfmt handler. The set of handlers (ELF, a.out,
shebang, and so on) is open, and each is chosen by inspecting the file.


Relies
------

Threads behave as stated in threads/INVARIANTS.md; in particular,
attachment of a thread to an address space is explicit.

Address spaces can be created empty, copied with copy-on-write, and
destroyed, as stated in vm/INVARIANTS.md.

File descriptor tables and filesystem contexts can be shared by
reference count or copied, as stated in files/INVARIANTS.md.


Guarantees
----------

Each shareable resource is reached only through a reference. Every
reference is counted; a resource is destroyed exactly when its count
reaches zero, and by the thread that dropped the last reference.

Clone is all-or-nothing. If clone fails, no new thread exists and no
resource's reference count has changed.

A thread group has a leader until it is empty. The leader's identity
is the group's identity, visible as the PID, for the group's whole
life. The group is reaped exactly once, after its last thread exits.

Parentage is a tree. Every thread group except the first has exactly
one parent group. A group whose parent exits is reparented, so the
tree is never broken, and every group is eventually waited for.

exec is atomic from user space. Either the calling thread returns to
user mode in the new image with the old image entirely gone, or it
returns an error in the old image with nothing changed. Nothing in
between is observable from user space, including by other threads in
the group, which are terminated before the switch.

vfork suspends the caller until the child's address space is no longer
the caller's. The caller cannot run while the child can modify its
memory.
