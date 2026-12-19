Process invariants.

There is one creation primitive: clone. A process, in the UNIX sense,
is a particular pattern of sharing among threads, address spaces, and
the other resources listed below; it is not a kernel object of its own.
fork, vfork and pthread_create are all clone with particular flags, and
nothing in the kernel treats them as distinct beyond their flags.
The trusted C left in this directory is 2636 lines (proc.c, sys.c,
signal.c and exec.c, 2026-11-12, after P2's p9).


Process controls
----------------

Each thread owns a zero-padded 16-byte comm and a sticky
no_new_privs bit. These fit in the thread record's trailing
padding. The scheduler's name pointer stays separate. clone_make
copies both fields from the caller before the child can run.
A successful exec replaces comm with the basename of the supplied
path and keeps no_new_privs. Only the current thread may change
either field after publication.

Under proc_lock, proc_new copies the caller's comm for the new
group. Exec and a leader's SET_NAME update this snapshot. Procfs
reads it under the same lock, even after the leader has exited.
A worker's SET_NAME changes only its own comm.

Dumpability belongs to the mm. mm_alloc sets it to one, including
on exec. mm_account_copy copies it under the source mm lock on
fork. CLONE_VM shares it. Both prctl accesses take the mm lock.


Definitions
-----------

clone: create a new thread, choosing for each shareable resource
whether the new thread shares the caller's or receives a copy (or a
fresh one). The choice is made independently per resource, by flag.

Shareable resources: the address space; the file descriptor table; the
filesystem context (root, cwd, umask); the signal handler table; the
thread group. Credentials follow the thread group.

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

Process group: a set of thread groups named by a pid (pgid), the
unit a shell's job is and a terminal signals; a group joins one by
setpgid and a fork inherits its parent's. Session: a set of process
groups named by the pid of its leader, the group that called setsid;
a session has at most one controlling terminal and a terminal at
most one session. Foreground group: the one process group of a
terminal's session that may read it; the others are the background,
and a background group that reads is stopped by SIGTTIN.

Orphaned process group: one none of whose members has a parent in
another process group of the same session, init not counting as a
parent (POSIX; Linux). Its members are not stopped by SIGTSTP,
SIGTTIN or SIGTTOU, and an exit that orphans a group with a stopped
member sends the group SIGHUP and SIGCONT.

Table: the list of every thread group that is live or a zombie
(all_procs, through next_all), under proc_lock. A group is on it from
its creation until the wait4 that reaps it, or until its own exit
when it has no parent by then. A pid is looked up there.

ITIMER_REAL belongs to the group. proc_new clears both fields,
exec leaves them alone and the last thread clears them before the
group becomes a zombie. Only the alarm worker expires timers. It
walks all_procs under proc_lock, posts SIGALRM to live groups and
keeps only the earliest deadline and a sequence number across the
wait. A setter advances that number under proc_lock and wakes the
worker after release. The sleep queue compares the number before
blocking, so even a change between scan and wait is seen.

Stopped: a thread group that took a stop signal (SIGSTOP, SIGTSTP,
SIGTTIN, SIGTTOU) by default. None of its threads runs in user mode
until SIGCONT; its parent learns of both by wait4, and by SIGCHLD
unless its action for SIGCHLD has SA_NOCLDSTOP.


What exists (PLAN.md, item 11). proc.c: the group (`struct proc`:
pid, state, the live-thread count, the parent and children, the
group's space as one counted reference, the pending fatal signal,
the group-exit and exec flags, the vfork flag, and a wait channel),
clone with CLONE_THREAD (a thread of the group) or without (a new
group whose space is the parent's by CLONE_VM or shares it
copy-on-write otherwise), vfork, fork, exit, exit_group, wait4 with
WNOHANG and with a rusage (sys_wait4 leaves the child's struct
rusage in the scratch area when it returns a pid, every field zero:
no time or count is kept per thread or per process; the dispatcher
copies it out after the status), getrusage (sys_getrusage, the same
zeros for RUSAGE_SELF, RUSAGE_CHILDREN and RUSAGE_THREAD), kill,
getpid and gettid, the parentage tree with reparenting to init, and
init as pid 1 started by the kernel. exec.c loads ELF images from
the VFS, including PIE and a single optional interpreter, with
argv, envp and the auxiliary vector. A group's wait channel is a
sleep queue keyed by the group (scheduler/sleepq.c) whose word is
the group's wake_seq, counted up under the sleepq lock by every
wake and compared by a waiter with the value it read under
proc_lock when it tested, so a wake between the test and the block
is seen; a signal's sender, exit_group and exec kick the group's
sleeping threads (the list p->threads, under proc_lock) so each
returns from its wait and acts; tkill and tgkill find a thread by
its id on those lists and give it a signal of its own (the
thread's pending set, taken before the group's); sched_getaffinity
(sys.c, trusted) looks a pid up the same way (proc_thread_live) and
answers the online CPUs, nothing being pinned. clone's
CLONE_PARENT_SETTID write is clone_settid, a site of the
dispatcher's proof, which stores the word and then makes the thread
("The tid word before the child"); CLONE_CHILD_CLEARTID's word is
checked by the dispatcher and kept, zeroed and futex-woken at the
thread's exit. sys.c (item 12): the heap
(brk) and the mmap area share one ordered table of at most
USER_VMA_MAX records, including file mappings. MAP_FIXED only
inside the mm's own reservations and mappings, so no address is
handed out twice. Private anonymous memory takes a frame when it is
first written, not when it is mapped (PLAN.md, m5): a page brk, mmap,
mprotect of a reservation or MAP_FIXED gives is an untouched page
of vm's (vm/INVARIANTS.md, "The zero frame and anonymous memory":
an entry no CPU caches, which reads zero and whose first touch
makes no cross-call; PLAN.md, m5b; until then a mapping of the
zero frame), and madvise's DONTNEED makes a written page one again,
its frame given up, in one step to the group's other threads (vm's
space_zero_run, PLAN.md, m5c), as MAP_FIXED's replace of mapped
pages is (vm's space_remap_zero, PLAN.md, m5b); so these calls take
slab records and page table frames up front. A failed allocation
leaves the mappings and break unchanged. One request for more
writable pages than the machine has frames is ENOMEM without
MAP_NORESERVE (the reference kernel's heuristic). A write that finds
no frame ends the group with SIGKILL (arch/x86_64/hal/user.c, on
vm's SPACE_FAULT_NOMEM); the kernel's own write for a call fails the
copy, EFAULT. sys_futex's wait, whose word the sleep queue reads
where a fault cannot be answered, faults the word's page in for a
read when the queue reports a fault and waits again, at most
UACCESS_COW_TRIES times: a word in a page not yet touched reads
zero, as on the reference kernel. The mm lock serializes edits and
fork across all groups sharing the mm (see "One mm a space").
CLONE_VM shares the mm, fork copies it and exec builds a new one.
Other calls manage the
thread's TLS base (arch_prctl, clone's CLONE_SETTLS), the word zeroed
at its exit (set_tid_address), its signal mask (rt_sigprocmask); the
group's signal table (rt_sigaction: copied by fork, shared by a
thread, reset by exec with SIG_IGN kept); limits, the clock, a sleep,
uname, the ids, the no-ops. The descriptor table and the
filesystem context (files/fd.h, item 13) are the group's: shared by
clone with CLONE_FILES and CLONE_FS, copied otherwise, dropped by the
last thread out, the close-on-exec descriptors closed by exec, and
init's made by the kernel with the console on 0, 1 and 2. The
credentials belong to the process. proc_lock protects the six IDs
and the sorted list of up to 64 supplementary gids. A release store
publishes the effective pair in one word for readers under file
locks. Fork copies both under proc_lock. At commit, exec copies
the effective uid and gid to the saved uid and gid under proc_lock.
The effective pair and supplementary groups stay unchanged.
User copies use a thread scratch snapshot outside proc_lock.
A signal is a number with its default action, which is fatal for
every signal but SIGCHLD, SIGURG, SIGWINCH and SIGCONT (ignored) and
the four stop signals (the group stops).
Unix98 controlling terminals. Under proc_lock a session leader
may acquire a slave on open without O_NOCTTY or via TIOCSCTTY.
Fork inherits the pointer under the same lock. Storage is static.
On master release proc_tty_hangup_locked marks the terminal dead,
signals the foreground group and clears every process reference.
TIOCSCTTY rejects a dead terminal. Reuse waits for the master,
all slave files and close wakes to finish. Session exit and
TIOCNOTTY use the existing session teardown without killing the
pair. Setsid drops the caller's pointer.

Job control (item 15): the pgid, sid and controlling terminal of a
group and the terminal's foreground-group and session words, all
under proc_lock; setpgid, getpgid, setsid, getsid; kill and wait4 by
process group; wait4's WUNTRACED and WCONTINUED reports; the stop
signals and SIGCONT (post_signal, proc_stop_group,
proc_park_stopped); the terminal's questions answered here
(proc_tty_check, proc_tty_ioctl): whether a caller may read or
change the terminal, TIOCGPGRP, TIOCSPGRP, TIOCGSID, TIOCSCTTY (a
session leader takes the terminal; /dev/console is not taken by
being opened, as on Linux), TIOCNOTTY, and the hangup at the
leader's exit; a system call interrupted by a
signal restarted or failed with EINTR at the return to ring 3 as the
handler's SA_RESTART says (ERESTARTSYS, ERESTARTNOHAND; signal.c);
pause and rt_sigsuspend; a nanosleep, clock_nanosleep or poll
(files/calls.c) a signal interrupts with no handler run restarted
to the deadline the thread kept (sleep_deadline), not for its whole
time again.
signal.c (item 12): a signal sent to a group is a bit of
its pending set until a thread of the group that does not block it
returns to ring 3 and takes it: dropped if ignored, made the fatal
signal every thread then leaves by, or delivered to its handler on
the frame arch/x86_64/hal/signal.c writes on the thread's stack or
alternate stack, with rt_sigreturn restoring the context and the
mask, the siginfo carrying the sender kept beside the pending bit
(struct sigsender: code, pid and real uid of the first sender while the
signal stays pending); a fault in ring 3 goes to the faulting
thread's handler at once when it has one; wait4 and nanosleep
return EINTR when there is a signal to take; a child's exit sends
SIGCHLD to a parent that handles it (syscall/ABI.md, "Signals").
The trusted C argues its guarantees below in its file comments; the
proofs over it are owed (PLAN.md, proof backlog).
The table is proved and emitted (proc/proc_table.lean ->
proc_table.c: the list of groups, the pids and thread ids, the
lookup; "Pids are unique" below). The tree over it is modelled
(proc/proc_tree.lean: the sections of proc_lock that keep the parent
and children words, a group's thread count and its thread list, as a
program with the table's bodies in its calls) and proved of that
model (proc/proc_tree_thm.lean): the clauses marked "On executions"
below are what its simulator checks of the program
(proc/proc_tree_sim.py), and "Proved of the model" names the theorem
that has them of every reachable state under sequential consistency
and, by proc/proc_tree_tso.lean, of the drained view of every
x86-TSO-reachable one; assumed: the callers holding proc_lock around each
function, the kernel starting init once before any thread exists, and
a thread leaving only its own group. The model's seven functions are
emitted (proc/proc_tree_gen.lean -> proc_tree.c: proc_tree_enter,
_thread_in, _thread_join, _thread_leave, _thread_out, _exit and
_reap), and proc.c writes none of the tree's words itself; what the
emitted exit calls out of the model (the orphaned-group check and the
free of an orphaned zombie, proc/proc_tree_prims.h) is proc.c's and
trusted. The emitted
functions are called with proc_lock held, which proc.c's callers do
and no proof checks.


Relies
------

Threads behave as stated in threads/INVARIANTS.md; in particular,
attachment of a thread to an address space is explicit.

Address spaces can be created empty, copied with copy-on-write, and
destroyed, as stated in vm/INVARIANTS.md ("Copy-on-write":
vm/space.c, space_fork, called under the space's mm lock by
proc/mm.c's mm_fork; a write fault is answered by the space,
arch/x86_64/hal/user.c). The emitted space_unmap_run and
space_protect and the trusted space_map_zero are called on pages
their caller looked up, under one lock from the lookup to the call
(vm/INVARIANTS.md, "The zero frame and anonymous memory"; vm/space.h
states each call's precondition).

The dispatcher hands a primitive a user pointer only after checking
its range (syscall/INVARIANTS.md), and the copy primitives reach the
calling thread's own user half (arch/x86_64/INVARIANTS.md,
"hal/user.c").

File descriptor tables and filesystem contexts can be shared by
reference count or copied, and are freed at the last share's drop,
as stated in files/INVARIANTS.md ("References").

A sleep-queue lock may be taken under proc_lock (it ranks below
proc, concurrency/LOCKORDER), and a wake of a channel under it
touches no record but the woken threads' and the word it counts
(concurrency/INVARIANTS.md, "Sleep queue").


Guarantees
----------

Each shareable resource is reached only through a reference. Every
reference is counted; a resource is destroyed exactly when its count
reaches zero, and by the thread that dropped the last reference.
(The mm: struct mm::refs, one per group, taken by clone with
CLONE_VM, dropped by the last thread out and by exec; proved,
"The mm's count" below. The space:
struct space::refs, one per mm, the mm's from its making, dropped
at the mm's last put; a group reaches its space through its mm, and
struct proc::space is that pointer kept beside it. The group
object itself is freed at its last reference, struct proc::refs: the
table's, dropped by the wait4 that collects it or at once when its
parent is gone, an exiting last thread's own and a vfork parent's,
"A group's record outlives every wake of it" below.)

File mappings (PEB-1207). Each mm owns sorted disjoint intervals. Splits
advance offsets and copy vnode, writer and FUSE pins. The intrusive link
lies outside the value snapshot. Removal zaps PTEs before unlink. A
split inherits visit debt and a merge takes the older visit. New empty
records need no visit. Once an mm has been swept, edits cannot create
new debt in that epoch.

A missing translation snapshots pins under mm. Cache lookup runs with mm
released. Publication takes mm, object and space in order. It checks the
edit sequence, record, extent, epoch and empty PTE. Indexed slots never
change identity within an epoch. A stale result, including an error,
loses its pins and retries. FUSE page_fetch uses the pinned file,
dropping the object lock for daemon IPC and rechecking the epoch
before slot publication. A buffered shared FUSE mapping gains
VMA_MAYWRITE only on a writable description. A read fault or
mprotect upgrade leaves the PTE read-only. A write fault or
copyout checks VMA permissions under mm and marks the canonical
page dirty under the object lock. A reverse walk must take mm
before revoking the PTE, so the mark precedes its sweep.

msync pins one description and its file interval under mm, then
drops mm for sync and restarts at the saved interval end. The
retired VMA list drains outside mm before releasing its handles.
This includes the last space put at exit. Final FUSE writeback
uses timed waits because this thread can no longer be kicked.
After FUSE_EXIT_WRITEBACK_TICKS on the boot CPU the node can
pass to fusewb without retaining the exiting process or its mm.

Fork reserves every object before copying. A conflict drops the prefix
and parent lock before waiting. Success exposes child links only after
initializing the child space and count. Failure destroys provisional
translations before releasing reservations. A walker takes a positive
count by CAS under the object lock, then finds all aliases under mm.
Last put keeps weak links until space retirement. A zero-count lookup
waits for unlink. Releases that may destroy an mm run unlocked.

On user or unlocked prefault allocation failure, proc_fault releases
all locks and snapshot pins before one reclaim batch and retries from
lookup on progress. An archive eviction uses the matching tail operation
at an aligned offset. Its epoch invalidates stale fills even when an
extra pin prevents the final drop.

The group count proof describes the original callers. rmap_model adds
walker lifetimes and coverage. rmap.lean checks neighbour updates, visit
and offset decisions and publication and unwind consequences.
Allocation, lock adapters and correspondence of the C records to these
projections remain trusted.

Futex calls without FUTEX_PRIVATE_FLAG resolve their keys
in one mm section and release mm before any queue lock. Edits bracket
PTE and list changes with odd and even sequence values. The queue
validates a sample against the saved even value.
A fault or stale sample can retry before progress only.
Flagged private resolution skips mm.

sys_futex sets the thread's 32-bit mask before entering the queue.
It stays fixed until return, including across moves. WAIT uses all
bits. WAIT_BITSET uses the nonzero low word of val3. Signal and
timer kicks find the thread by its queue index as for WAIT.

WAIT_BITSET takes an absolute deadline on the boot CPU's monotonic
clock or that clock plus the boot epoch. Each retry computes the
remaining ticks from that same deadline. A local timer can run
ahead, so a timeout is checked against the selected clock. At entry
or after a fault, even an expired wait must compare the word. The
checked requeue with both budgets zero performs that sample without
changing the queue. An unequal word gives EAGAIN before ETIMEDOUT.

One mm a space (PLAN.md, m6). The address space as clone shares
it is the mm (proc/mm.h): the space, one lock (class mm) and the
bookkeeping of the user half (the break, the mmap area's next
address, the mapping list). Every group on a space has the same mm
and no space with a group has two: clone with CLONE_VM, with or
without CLONE_THREAD, shares the caller's; clone without it takes
a copy made in one section of the caller's mm lock (mm_fork: the
space shared copy-on-write and the bookkeeping as it stands); exec
makes a fresh one over the image's new space. Every memory call
(brk, mmap, munmap, mprotect, madvise, mremap; proc/sys.c) holds its
mm's lock from its first lookup to its last vm call, and a fork holds
it across its walk. So what one call looked up no other call of
any group undoes before the vm call that relies on it, an address
is handed out once a space, the break is the space's, and a
reservation one group made is the other's too, as on the reference
kernel. Until m6 the lock and the bookkeeping were a group's:
two groups on one space (CLONE_VM without CLONE_THREAD) ran their
calls side by side, and the emitted space_protect and
space_unmap_run and the trusted space_map_zero panicked on a page
the other group had unmapped or mapped since the lookup, and
space_protect, run on a page the other group had unmapped and made
untouched again, mapped a frame that was nobody's.
Trusted C (sys.c, proc.c's and exec.c's use of the mm), read.
Proved of a model of the callers (proc/mm_calls.lean; any number of
CPUs; an entry none, untouched or mapped; the calls a map, an
unmap, a protect and a MADV_DONTNEED of one page, and the fault
beside them under the space's lock alone): with one mm lock no
call reaches a panic (`one_lock_never_bad`), none runs the emitted
space_unmap_run or space_protect on an untouched entry
(`one_lock_never_untouched`), and from a call's lookup to its vm
call the entry is none exactly if the lookup read none and mapped
if it read mapped (`lookup_stands`); the first two also of the
program with the adaptive lock's real bodies (proc/mm_calls_c.lean,
by model/Refine.lean); with a lock a group a panic is reachable,
and so is space_protect on an untouched entry (proc/
mm_calls_two.lean, `two_locks_bad`, `two_locks_untouched`). Still
read, not proved: that the model is proc/sys.c's calls (it is read
from them, not emitted; its calls are a page where the kernel's
are runs), that no other code changes an entry's kind in a space
with a thread, and the x86-TSO form (the theorems are under
sequential consistency). The bookkeeping is not in the model. On
executions: vm/space_trim_sim.py, two groups on one mm with the
trim and the fork's walk, and its mutant `twomm`, the arrangement
before m6, which reaches each panic. The judge is a program of the
differential test, user/t_vmshare.c.
mremap (PEB-1209; proc/mremap.lean -> proc/mremap.c, vm/mremap.lean
-> vm/mremap.c, and sys_mremap in proc/sys.c). Argument validation
(mremap_validate: flags, alignment, overflow-free rounding, user
bounds, and strict MREMAP_FIXED source/destination disjointness,
`validate_fixed_disjoint`), VMA transition planning (mremap_plan:
NOOP, SHRINK, GROW_INPLACE, MOVE_AUTO, MOVE_FIXED, or exact errno),
file offset calculation (mremap_new_file_off), and reverse-map
sweep-debt inheritance (mremap_rmap_inherit) are proved and emitted
from proc/mremap.lean. For a file-backed VMA move with move_len > 0,
the destination VMA is linked with `rmap_link(m, dst, src)`
(inheriting the source's pending truncate-sweep epoch) before
`rmap_remove(src, NULL)` (`rmap_move_preserves`). When MREMAP_FIXED
overwrites existing destination mappings, destination page tables
are pre-reserved before unmapping the overwritten range so OOM
leaves both source and destination intact; otherwise
`space_move_pages` reserves per batch and rolls back mid-move OOM
with TLB shootdown and empty-table trim.
The mm's count (struct mm::refs; PLAN.md, p7). mm_new, mm_fork,
mm_get and mm_put are proc/mm.c, emitted from proc/mm.lean, whose
program is those four with the callers' events around them (init,
a thread taken up, a memory call, clone of each kind and a clone
that fails after its reference, exec's mark, its wait while the
other threads leave and its switch, the exit). Who takes one:
mm_new (exec, and init's
making) and mm_fork (clone without CLONE_VM) make an mm with one;
mm_get (clone with CLONE_VM and without CLONE_THREAD) takes one
more on the caller's group's mm; a thread of the caller's own group
takes none. Who puts one: the last thread out of a group, of the
reference it took off the group; exec's one remaining thread, of
the group's old mm once the new one is the group's; a clone that
fails after its mm_get or mm_fork. Proved (proc/mm_thm.lean; every
reachable state of any number of CPUs, under sequential consistency
and, the program having no plain store, under x86-TSO, `inv_tso`):
  count   an mm's count is the groups whose mm word names it and the
          references in a hand (`count_is_holders`); mm_get and
          mm_put count a count that is not zero (`get_counts_live`,
          `put_counts_live`);
  once    an mm with a count is allocated (`counted_live`); from the
          count down that found one to the free the count is zero,
          no group names the mm, no hand has it and no other CPU is
          allocating, tearing down or freeing it (`last_put_alone`;
          `fork_free_alone` for a copy that got no space); an mm
          not allocated is no group's, in no hand, and names no
          space (`freed_clean`); the space is put once, then: at
          space_put it has its reference, no mm names it and no
          other hand has it (`space_put_once`, `space_in_hand`);
  held    a thread from its read of its group's mm word to the end
          of its call on that mm, a memory call, mm_get or mm_fork,
          is at an mm that is still its group's, counted and
          allocated (`call_holds_groups`); so every CPU inside a
          call of an mm's lock, holding it or waiting, is at the
          lock of an allocated record (`lock_outlives`,
          concurrency/adaptive_outlive.lean's hypothesis; with
          `lock_mutex` and `fork_excludes_call`: mm_fork's copy and
          a memory call's section are never of one mm at once);
  space   a group's mm has a space and the space has its reference
          (`group_mm_live`); at most one mm names a space, and then
          no hand has it (`one_mm_a_space`);
  exe     an mm holds an optional counted reference to its running
          executable's vnode (`struct mm::exe`, NULL for init's
          bootstrap mm; `[PEB-1121]`): a vnode's count is the mms
          whose `exe` word names it, the references in a hand, and
          external holders' references (`exe_count`, assuming only
          that other holders never take the count below what they
          hold); `mm_fork`'s `vnode_get(ex)` is of a non-NULL vnode
          whose count is at least 1 (`exe_get_live`); `mm_put`'s
          `vnode_put(ex)` is of a non-NULL vnode whose count is at
          least 1 (`exe_put_live`), with `mm->exe` already NULL and
          the caller alone tearing down `mm` (`exe_put_once`, at most
          once per mm freed); an mm not allocated names no executable
          vnode (`exe_freed_clean`);
  exec    a group's mark is its threads between an exec's taking
          of it and its clearing, one at most (`exec_marked`,
          `one_exec`: "One exec a group", below); at exec's switch
          the group's count of threads is one (`sole_thread`).
Of the model. The lock is the adaptive lock's specification, and
`lock_outlives` is of that program, at the pcs the real bodies'
instructions stand at; proc/mm_c.lean carries it and the words'
theorems to the program with the real bodies inlined
(`lock_outlives_c`). Carried to the LENDING bodies too (PEB-1099,
S4b; proc/mm_lend.lean, and proc/mm_calls_lend.lean for "One mm a
space"'s two theorems), sequential consistency only: the x86-TSO
theorems stay of the present bodies (PEB-1125, part 2). SINCE THE
LENDING SWITCH (PEB-1099, S5, 2026-12-04) THE LENDING BODIES ARE
THE KERNEL'S LOCK: `lock_outlives_lend` and the `_lend` forms are
the theorems of what the kernel links (Guarantees.lean cites
them), and `lock_outlives_c` is of the previous lock's bodies, a
model. The mm's own theorems are over the lock's specification
and keep their x86-TSO forms; of the program with the kernel's
lock inlined there is sequential consistency only
(concurrency/INVARIANTS.md, "The adaptive lock's contract", WHAT
THE SWITCH WEAKENS, (1)). The callers are not emitted: the test is read
from them, and what it takes from them is the list below. On
executions: proc/mm_ref_sim.py runs the program's listing as
proc/mm.lean has it and the roles and per-CPU clauses as
proc/mm_inv.lean has them, every clause after every step, and
nineteen mutants of the listing each fail (including `noexefork`,
`noexeput`, `noexeearly`, `doubleexeput` and `keepexe`).
Relies on, of the trusted callers, each read against the C
(2026-11-25) and not proved:
  proc/proc.c, do_clone. With CLONE_THREAD the new thread is
    counted in the caller's group (proc_tree_thread_in) before it
    can run, and no mm function is called. Otherwise the caller's
    p->mm is read by a thread of p and handed to mm_get or mm_fork
    in the same call; the reference that comes back is given to
    exactly one new group (proc_new stores it in a record nobody
    else names, with nthreads 1) or put once (the three mm_put on
    the paths that fail after it), never both and never neither.
  proc/proc.c, proc_thread_exit. A thread leaves its group once;
    p->nthreads goes down by one under proc_lock, and the thread
    that takes it to zero, and no other, takes p->mm off the group
    in the same section (p->mm = NULL) and puts it once after the
    section. A thread that has left makes no memory call and no
    clone.
  proc/exec.c, exec_into. A successful mm_new takes space and img
    immediately. Before that step exec_into returns any references
    on failure. After it every failed build calls mm_put, including
    the EINVAL path before proc_exec_sole_thread and proc_fault_exit.
    mm_thm.lean's exec_abort proves that passing from pc 125 to 134
    without taking the mark preserves Inv. This extra caller edge
    hands the unpublished mm to the same put as a lost exec race.
    p->mm is stored only after proc_exec_sole_thread has returned
    true (p->nthreads read as 1 under proc_lock) and by that thread;
    the old value is put once. A caller it answers false puts the mm
    it made, once (releasing the space and img), changes nothing of the
    group and leaves by proc_thread_exit, as any thread does.
  proc/proc.c, proc_exec_sole_thread. p->exec_pending is written
    here and nowhere else, under proc_lock: set by a caller that
    finds it clear, cleared by that caller in the section that
    reads p->nthreads as 1, and only a caller that set it waits.
    The model's compare-and-swap and exchange of the mark are
    those two sections.
  proc/proc.c, proc_start_init. mm_new(S, NULL) over a fresh space
    with no executable vnode yet; the mm given to the first group.
  Every mm_put call site (proc/exec.c, proc/proc.c) runs in thread
    context with interrupts on, preemption on, and no lock held, so
    the last put's vnode_put may reach a filesystem's release
    (e.g. tmpfs_vnode_release under tf->lock) without violating
    concurrency/LOCKORDER.
  proc/sys.c, mm_lock, mm_unlock and fault handling. The mm is p->mm
    by a thread of p in the same call, and the lock is released
    before the call returns: no thread leaves the kernel, exits or
    execs holding it.
  p->nthreads is written only under proc_lock (proc_tree.c,
    emitted), so its updates are atomic to each other, which is
    all the model has of that lock; p->mm is written at those
    three places and no other, and read by nobody but a thread of
    p. The model's stores of the two words are exchanges; the C's
    are plain stores, each made before the storing thread's next
    locked instruction publishes anything that depends on it (the
    release of proc_lock, or, for exec's, the acquire that follows
    it).
  proc/mm_alloc.c, by contract: mm_alloc gives a record nobody
    names, zeroed, with one reference; mm_free takes back one
    nobody else can reach; mm_account_copy writes only the copy.
  vm/'s space_put (emitted) and space_fork: a reference put is
    gone, and the last destroys the space; space_fork gives a
    space with one reference or NULL. This model abstracts away
    page tables. Mapping pins count as external references.
Not in the model: why a thread leaves when another of its group
execs (the kick, and the test at the return to ring 3); a thread
of the model exits when it chooses to, and the theorems are of
safety. Until x-exec-two-threads the callers had no mark, and two
threads of one group in execve at once each waited in
proc_exec_sole_thread for the other to leave, for ever (PLAN.md,
p7's finding; 32 of the simulator's 300 runs ended so, none does
now, and its mutant `nomark` brings the state back).

A thread off its group names no space. proc_thread_exit (proc.c)
clears t->space under proc_lock, right after proc_tree_thread_leave,
for every leaver, last or not: the group's reference, through its
mm, is the only one the thread had, and the last out may drop it
on another CPU at
once. From then a user copy by the thread (t->proc still set, no
space) is the named panic of uaccess_enter (arch/x86_64/hal/user.c),
never a use of a freed space.

Clone is all-or-nothing. If clone fails, no new thread exists and no
resource's reference count has changed. At the cap on threads
(thread_cap, threads/INVARIANTS.md, "Threads are capped"), or with
no thread unit to be had, clone answers EAGAIN, as the reference
kernel does at its own limit: the record is asked for first
(proc.c, do_clone; trusted), before any resource is shared or
copied, and a record taken and then not used (a later ENOMEM) goes
back by thread_free. The thread's start block (its first frame and
floating-point image, scheduler/sched.c) is asked for next, ENOMEM
with the record given back when the slab has no room, so the making
under proc_lock allocates nothing and cannot fail (PLAN.md, m4:
it panicked there until 2026-11-16). fork and vfork are clone. The
judge is a line of the differential test (user/t_thread.c, "clone
at the limit"), which reaches the real cap; the start block's, the
boot test's case "init=/bin/t_hold reports", which asks for new
processes with every frame held.

A thread group has a leader until it is empty. The leader's identity
is the group's identity, visible as the PID, for the group's whole
life. The group is reaped exactly once, after its last thread exits.
A thread is on its group's list (p->threads) from before it can
first run until its own exit takes it off, once: its creator makes
it and lists it in one section of proc_lock, which its exit takes
(proc.c, argued there).
On executions (the list is in proc/proc_tree.lean's model): a group's
list holds exactly its threads that are runnable or running and have
not left, each once and on no other list; its count of live threads
is the length of the list plus the threads counted and not yet
listed, the group is live
exactly while the count is not 0, and the thread that takes it to 0
is the one that makes the zombie.
Proved of the model: `group_threads` (the list is exactly the threads
created in the group that are marked and that the CPU running them
has not taken off; the count; live while it is not 0).

Parentage is a tree. Every thread group except the first has exactly
one parent group. A group whose parent exits is reparented, so the
tree is never broken, and every group is eventually waited for.
(Reparented to init; once init itself has exited, a group's
children are freed as they exit, waited for by nobody: a boot-time
exercise's end, since a real init never exits.)
On executions: a group's children list holds exactly the groups whose
parent word names it, each once; a parent is on the table and live
(a zombie has no children) and its pid is less than its child's, so
the parent words make a forest; while init lives every other group
on the table has a parent, and a zombie has one always (a group that
exits with none leaves the table in the same section); a record is
freed once, when it is off the table and is nobody's parent, child or
group.
Proved of the model: `parentage` (a record with a parent has it on
the table, live and of the lower pid; a zombie has a parent; a
children's list is exactly the records that name the parent, each
once), `hand_exclusive` (a record between its removal and its free is
allocated, off the table and in one CPU's hand: a zombie is reaped
once and a record freed once), and `tree_ok`, which has the rest
(init's clauses among them) as `TreeOK`'s fields. The model's free
is the drop of the table's reference; the record goes at its last,
which may be a waker's (below).

Pids are unique. A pid and a thread's id come from one counter that
only counts up, so no two groups on the table have the same pid and
no id is handed out twice (the counter is assumed not to wrap); a
lookup returns the group on the table with the pid, or none when
there is none; the table holds no group twice, and a group leaves it
once, before its record is freed. Proved (proc/proc_table_step.lean,
of proc_table.lean's program, whose CPUs call the four emitted
functions under proc_lock and remove only what they entered:
`table_ok`, `pids_unique`, `find_correct`, `id_fresh`,
`remove_dead`, `free_owned`, `free_off_table`, and the section bound
`run_bounded`; under sequential consistency, and of the drained view
of every state x86-TSO reaches, proc_table_tso.lean, `table_tso`: the
table's words are plain stores under the lock).

No lost wakeup. A thread that blocks in wait4 or vfork re-tests its
condition under proc_lock, releases it, then takes its group's wait
channel (a sleep-queue lock), consumes a permit left there or enrols
itself and switches holding the lock; a waker takes the same lock
after changing the condition under proc_lock, and wakes every thread
enrolled or leaves the permit. So a change between the test and the
block is seen (PLAN.md, "Blocking across CPUs"; concurrency/
INVARIANTS.md, "Sleep queue").

A group's record outlives every wake of it. A wake of a group's
channel counts the group's wake_seq up, a write to the record, so the
record is not freed before the wake is done. Each wake is made in one
of two ways (proc.c, the head): under proc_lock, where the group
woken is on the table (its state or a parent word read in the same
section) or is the caller's own to free; or by a thread of the group,
which is live, so on the table, while the thread is in it. An exiting
group's wake of its parent, made after the group's mm, descriptors
and filesystem context are dropped ("A wait follows the release",
below), is of the first kind since 2026-12-03: made in the exit's
second section, of the parent word read there; until then it was
made outside the lock across a reference to the parent. What that
last thread reads after its drops is its own group's record, which
it holds by a counted reference from its first section to past its
second (struct proc::refs; proc_hold, proc_put): with init gone, a
parent's exit frees its zombie children (proc_tree_exit), the
exiting one among them. A record is freed at its last reference: the
table's, dropped where the record leaves the table (the reap, the
exit of a group with no parent, the tree's free of an orphaned
zombie), an exiting last thread's, or a vfork parent's.
The same holds of the one read of a group's record by a thread that
holds nothing of the group: a vfork parent's wait reads its child's
vfork_done under proc_lock each time round, and another thread of
the parent can reap the child between two reads. The parent takes a
reference in the section that makes the child and drops it after
the wait (proc.c, do_clone), as Linux's kernel_clone holds the
child's task across wait_for_vfork_done. Before 2026-11-24 (PLAN.md,
pw2) it held nothing: its judge, kept by the tag judge/pw2, read a
freed record in every round of three boots of three; the same judge
on the mended code (judge/pw2-mended) read none, the child reaped
before the read in every round.
Before 2026-11-22 (PLAN.md, pw1) these wakes followed their release
with no stake: an exit's of the parent, an exec leaver's of its
group, a vfork child's of its parent at its exec, kill's and tkill's
of their target, a continue's of the target's parent, a stop's of
the parent; each of the six the judge drives (all but the
continue's) was seen to wake a freed record. The judge is a commit
kept by the tag judge/pw1, not in the tree (PLAN.md, pw1): the
kernel before pw1 with a freed record poisoned and kept and a window
before every wake that nothing of the group holds, booted with
user/t_procwake.c as init. It woke a freed record in every part of
three boots of three; the same judge on the kernel after pw1 woke
none, and its exit's wake met a parent already reaped about 45
times a boot, the record kept. By reading and testing; the proofs
over proc.c are owed (PLAN.md, proof backlog).

A wait follows the release (PEB-1155, 2026-12-03). A wait4 that
collects a group comes after the group's last thread has dropped the
group's mm, its descriptor table and its filesystem context, and so
does the SIGCHLD that tells the parent of the exit. So what the
group held through them (a mount kept busy by its working directory
or by an open file, a pipe's other end kept from end-of-file) is
let go before its parent can learn that it is gone, as on the
reference kernel, whose exit_notify follows exit_mm, exit_files and
exit_fs. A zombie whose drops are not done is to wait4 a child
still running: found, and not ready (WNOHANG answers 0).
The order in the kernel is held by trusted C, read (2026-12-03),
with the mark's store and wait4's test emitted and the order proved
of a model whose exit and wait are read from that C, not emitted.
The lines, in proc/proc.c:
  proc_thread_exit. The last thread out makes the zombie in its
    first section of proc_lock (proc_tree_exit, emitted) and takes
    the mm, the table and the context off the record there. After
    that section's release stand mm_put, fdtable_put and
    fscontext_put, in that order, and after them the acquire of a
    second section, which sets the mark (proc_released_set,
    emitted: p->released = 1), sends SIGCHLD (notify_parent) and
    wakes the parent's channel, the parent being p->parent as that
    section reads it (init, if the first parent has exited
    meanwhile; nobody, if init has too). That call is the word's
    only store; a record starts zeroed (proc_new). The section
    panics on a group that is not a zombie or is already marked.
  sys_wait4. A zombie child is taken only where proc_collectable
    (emitted: the state is PROC_ZOMBIE and the mark is not 0)
    answers not 0, under proc_lock, in the section that reaps it;
    one it answers 0 for is passed over and counts as a child
    found.
No wake is lost to the mark: it is the form of "No lost wakeup",
above. wait4 tests the mark and reads its group's wake_seq in one
section of proc_lock and blocks on that count; the second section
sets the mark under proc_lock and wakes the parent's channel before
it releases, so a parent that tested before the mark blocks on a
count the wake has passed, and one that tests after sees the mark.
The second section's panic is of a state no user action reaches: the
zombie's state is stored by this thread in its first section and by
nothing after, the record is kept by this thread's reference, and
the mark is stored here alone, once a group, there being one last
thread (a zombie has no thread to clone another).
wait4 is the only reader that tells user space of an exit: waitid
and pidfd_open are ENOSYS and there is no procfs. The other readers
of the state (kill and its kin, the orphaned-group checks, the
tree's free of an orphaned zombie) ask whether a group is live, and
a zombie is not live from its first section, marked or not; kill of
a zombie not yet collected answers 0, as on the reference kernel.
Proved, of the model (proc/exitmark.lean, emitted as exitmark.c: the
two functions; its program is, for any group on any number of CPUs,
an exit that stores the zombie's state, makes the three puts as
three events in the C's order and calls proc_released_set, and a
wait that calls proc_collectable and collects where it answers so;
under sequential consistency): a group whose mark is set has its
three puts made (`released_after`); a group collected has its mark
set, so its puts came first (`collect_follows_release`); while a
CPU holds an answer of proc_collectable that is not 0, and at the
collecting, the group has its mark set and its puts made
(`collectable_released`); at the mark's store the puts are made
(`set_after_puts`); and no word of the program that is not 0
becomes 0, so no put is undone and no mark cleared (`stays`). The
model has no lock and the theorems need none, every word going
from 0 once. Relies on proc_lock for one thing, read and not
proved: that no wake is lost, the C holding it around both
functions, so that the mark and the wake after it are one step to
a parent that tests and then sleeps ("No lost wakeup", above, and
the paragraph on it below). On
executions first: proc/exitmark_sim.py, with two mutants that must
fail (the mark stored before the context's put; the test of the
state alone, wait4's before the mark).
Read, not proved: that proc_thread_exit and sys_wait4 are the
model's exit and wait (the lines above: the three puts between the
zombie's section and the one call of proc_released_set; the reap
only on proc_collectable's answer, in its section); that a put is
what its name says (the mm's is proved, "The mm's count"; the
table's and the context's are files/'s); that a record is one
group's for the model's run (zeroed at its making, freed only
after its last thread's second section, by that thread's
reference); proc/exitmark_prims.h's three primitives; the x86-TSO
form (the C's two words are plain stores under proc_lock,
model/DRF.lean's covered case, which a model with no lock does not
carry).
A zombie given to a new parent (PEB-1156, 2026-12-04). When a
group exits its children become init's ("Parentage is a tree"),
and a zombie among them is init's to collect: init is sent
SIGCHLD and its channel woken, as the reference kernel's
reparent_leader does, so an init already asleep in wait4 collects
it. There are two cases, by the mark. A zombie already released
is told of by the exiting parent, in its first section, as the
child is handed over (proc_tree_orphaned, proc.c: the emitted
proc_tree_exit calls it for each child after storing init as its
parent; it tests proc_collectable). A zombie not yet released is
not collectable then and nothing is said; it tells init itself,
in its own second section, which reads its parent word there and
finds init. One of the two holds of every zombie handed over,
the mark being set under proc_lock and both sections holding it,
and each tells init exactly once. Trusted C, read; the call out
of the model is a primitive there and writes none of the tree's
words (arch/x86_64/INVARIANTS.md has its line). Until this the
first case woke nobody: an init asleep in wait4 with another
child alive slept on, a zombie among its children. On executions:
user/t_orphanwait.c, a program of the differential test, eight
rounds a case with init asleep in a wait for any child: a
grandchild long a zombie when its parent exits; one still exiting
then (its own child tells the parent the moment that child's
parent is no longer it, which is the exiting group's first
section, and it has 8 MB to give back); and the first again with
a SIGCHLD handler that waits with WNOHANG. Each round then collects
the middle process, so the next round's wait finds its own zombie
alone. On the kernel before (a7cdaaf) it printed nothing: init
slept in the first round, three runs of three. That the second
case is the interleaving it is meant to be was counted once, on a
scratch kernel that printed at each hand-over and is not in the
tree: in three runs, 8, 9 and 8 zombies were handed over not yet
released, each of them then marked itself released under its new
parent, and every round's wait returned its zombie (39 to 40 a
run were handed over already released, the middle processes among
them). A zombie handed over between its two sections is not
collected early, wait4 taking none that is not marked, and not
slept through, its own second section waking the parent it reads
there.

clone3 uses the same two calls as clone. The dispatcher copies
the versioned prefix once after checking any extension bytes.
clone3_args decodes only scratch and checks the stack sum before
adding. With CLONE_CLEAR_SIGHAND, proc_new resets caught handlers
in the private copy under proc_lock before publishing the group.
Ignored dispositions survive. Shared handlers exclude this flag.

The tid word before the child (PEB-1163, 2026-12-04). With
CLONE_PARENT_SETTID and a word, clone stores the new thread's id at
the caller's word before the new thread can run, as the reference
kernel does (its clone stores the word and then wakes the new task):
a thread that uses its own id at once (musl's raise, a pthread_kill
of itself, an error-checking, recursive or robust mutex) reads it
there. The clone is then two calls, which the dispatcher's emitted
text makes one after the other on exactly this condition (a word,
and an id for an answer; syscall/dispatch.c, unchanged). sys_clone
prepares all the new thread needs and answers its id with the thread
not yet made (clone_prepare, proc.c); clone_settid stores the word,
the dispatcher's proved copy site, and then makes the thread in one
section of proc_lock in which nothing can fail (clone_make). The
store is under no lock and after the memory is copied, so a child
that copies memory has the word unset in its own copy, as there. A
store that cannot land (a read-only page, nothing mapped) is
ignored, as there: the clone is made and answers its id. Until this
the word was stored after the thread was runnable, and a failed
store answered EFAULT with the child made and running.
What was prepared is a record from the slab whose pointer is in the
caller's own thread record (t->settid) from sys_clone's return to
clone_settid's entry. clone_settid frees it, before the store, on
its one path; with no room for it sys_clone answers ENOMEM with
nothing made, and a clone_prepare that fails frees it and answers
its error. No other path has it: between the two calls the caller
runs the dispatcher's two lines and nothing else, in the kernel, so
it takes no signal, does not exit and is not killed there, and the
dispatcher's condition for the second call is sys_clone's for
keeping the record. A record found kept at the next sys_clone is a
state nobody understands, and a panic.
And the maker's side of the same promise: a new thread's id is its
own from its making. thread_create_user_frame_in (scheduler/sched.c)
writes the id in the thread's record before the thread is runnable,
so tkill and tgkill find it by clone's answer at once. Until this
the thread wrote its id itself as its first act, and a tkill before
that answered ESRCH.
Trusted C, read; arch/x86_64/INVARIANTS.md has clone_settid's line.
And the child's own store, CLONE_CHILD_SETTID (PEB-1164): the word
is the child's alone to have written. The thread stores it with its
id at its first act, user_thread_start (scheduler/sched.c), before
its first instruction in ring 3, as the reference kernel's
schedule_tail does (kernel/sched/core.c, put_user of the task's pid,
its error discarded), at the new task's first run before it returns
to user mode; a store that cannot land is ignored, as there. The
first act runs in the thread's own context, interrupts on and the
preemption count 0 (thread_start's) and holding no lock (the record
is zeroed, thread_alloc's), so the copy runs as in a system call:
a clone that copies memory meets its word on a copy-on-write page,
and the fault path may take the space's lock, which no masked
context may (concurrency/lockorder.c) — the store cannot be at the
return to ring 3, which runs masked. It precedes
proc_return_to_user, so a thread whose group is leaving stores too,
as the reference's does before any signal is acted on. Trusted C,
read; arch/x86_64/INVARIANTS.md has the line.
On executions: user/t_clonetid.c, a program of the differential
test. A thread made by the bare call loads the word as its first
instruction, 256 rounds with the word on a page in use and 256 on
a page fresh from mmap; the maker probes each new thread by its id
(tkill, signal 0) as its first act with clone's answer; a clone
that copies memory; the word read-only and unmapped. Before, over
six boots: the fresh page's word was not yet the id in 23 to 71
rounds of 256 in every boot, the used page's in 0 to 4; the maker's
probe found the thread in 6 to 10 of 512; the two unwritable words
answered EFAULT with one child to collect. The reference kernel:
256, 256, 512 of 512, and a pid with one child.
And of the child's store: a CLONE_VM thread with
CLONE_CHILD_SETTID and no maker's word reads its id at its first
instruction, 256 rounds; a clone that copies memory leaves the
tid in the child's copy and the caller's word untouched, 32 rounds,
and the same on a page fresh from mmap; and the three settid flags
together, the maker's word and the child's word apart, read the id
at once, hold it in the maker's word and clear the child's at the
exit, 256 rounds. Before the store, over the differential runs, the
child read 0 where it must read its id: the CLONE_VM thread in 0 of
256, the copying clone's child copy in 0 of 32 (and the caller's
word untouched in 32 of 32, as it must be), the same on the fresh
page in 0 of 32, and the three flags together in 0 of 256 (while
the maker's word held the id in 256 of 256 and the child's word
cleared in 256 of 256, as CLONE_PARENT_SETTID and CLONE_CHILD_CLEARTID
already did). After, and on the reference kernel: 256 of 256, 32 of
32, 32 of 32, and 256 of 256, every sub-check of every case.
What it does not say (PEB-1164). Between the store and the making, a
few instructions in which the maker does not block, the id is in
user memory and the thread is not yet on its group's list: another
thread of the caller that reads the word and signals that id there
is answered ESRCH, where the reference delivers. A word in the
kernel's half, ptid's or ctid's, is refused by the dispatcher with
EFAULT and nothing made, where the reference makes the clone and
leaves the word alone (syscall/ABI.md, clone).
What it does not say. A child's getppid answers init from its
parent's first section, before that parent's drops (the reference
kernel reparents after them). The mm's put is of the group's reference:
the space goes at the last group's on it (a CLONE_VM sibling's, a
vfork parent's), the files and the context likewise at their last
share's. A vfork parent is released by vfork_done, set in the first
section, so it may run before the drops; the child has no thread
by then and writes nothing ("vfork suspends the caller", below),
and the reference kernel releases it before the descriptors' and
the context's drops too; the wait4 it then makes is as above. The
orphaned process group's SIGHUP and the terminal's hangup are sent
in the first section, before the drops, where the reference kernel
sends them after; nothing judges that. At an exec nothing is
collected: the old mm is put and the close-on-exec descriptors
closed before a vfork parent is released (proc/exec.c, exec_into).
On executions: user/t_exitwait.c, a program of the differential
test. Its child holds one thing, has written 8 MB of its own (the
mm's put comes first and is slow), and exits never having blocked,
so that it is on another CPU than its parent, which asks with
WNOHANG until the child is collected and then at once for what the
child held; eight rounds a case. Before the mark (b8d9302), eight
runs of eight failed; of eight rounds, over the eight runs: the
unmount of the child's working directory was taken in 3 to 5, of a
mount its descriptor was on in 2 to 6, a read of the pipe whose
one write end it held was end-of-file in 1 to 7, the unmount in a
SIGCHLD handler that had collected it in 0 (once 1), and of an
orphan's directory, collected by init, in 0 to 4. A last line
counts the collectings whose every WNOHANG answer before the
child's pid was 0. A wait that
blocks was woken after the drops then as now, and a woken child
runs on its waker's CPU (scheduler/INVARIANTS.md, "A thread's
home"), which is why the differential test's t_tmpmount, whose
parent wakes its child and then waits, lost this race only 2 runs
in 7. With the mark, every line of both programs agreed with the
reference kernel's in twenty runs of twenty.

exec is atomic from user space. Either the calling thread returns to
user mode in the new image with the old image entirely gone, or it
returns an error in the old image with nothing changed. Nothing in
between is observable from user space, including by other threads in
the group, which are terminated before the switch.

One exec a group (PLAN.md, x-exec-two-threads). A group leaves its
image in one of three ways, each a word of struct proc written
under proc_lock: a fatal signal (pending), exit_group (group_exit)
or an exec past its point of no return (exec_pending, the exec's
mark). The point of no return is proc_exec_sole_thread (proc.c),
after everything of an execve that can fail. A thread that reaches
it while the group is not leaving takes the mark, and proc_lock
decides between two that arrive together; every other thread of
the group leaves at its next return to ring 3 or out of its wait,
and the marked thread waits on the group's channel until it is the
only one, clears the mark in the section that sees so, and
switches. A thread that reaches it and finds the group leaving,
for another thread's exec or for the group's end, does not wait:
it puts the mm and the space it made and exits, never returning
to ring 3, as on the reference kernel (de_thread's EAGAIN to a
thread already killed); exec_into tests the same on entry, before
it makes anything. So of the threads of a group in execve at once
exactly one's image runs, at most one thread is ever in the wait,
and the wait ends, the others all leaving. The image's one thread
is the group's first: its id is the pid, whichever thread exec'd.
An execve that fails (a path that names nothing, a file that is no
image, no memory) fails before the mark, marks nothing and kills
nobody. The wait is uninterruptible. A fatal signal sent to the
group while a thread waits is taken at the image's first return to
ring 3 (the reference kernel ends the wait with it; a parent's
wait4 reads the same status). An exit_group by another thread
after the mark sets group_exit and the image exits with that code
at its first return to ring 3, where the reference kernel lets the
image run: from outside the group the two are an exit_group that
came first and one that came second, and no program can tell which
it was given.
Proved, of the model (proc/mm.lean's test, the mark a word a group
taken by a compare-and-swap; proc/mm_thm.lean): the mark is the
count of the group's threads between the taking and the clearing,
and at most 1 (`exec_marked`), so two CPUs in exec's wait are never
threads of one group (`one_exec`); at the switch the group has one
thread (`sole_thread`). Trusted C, read: proc_exec_sole_thread and
its two callers in exec.c are that protocol (the list under "The
mm's count"); that the other threads leave (kick_threads, proc/
signal.c's leaving, and that this kernel's uninterruptible waits
on a group's channel, the vfork parent's and the stopped group's,
test the same words) is by reading and by the judge. On
executions: user/t_execrace.c, a program of the differential test,
seven races of two or three threads of a group, thirty rounds
each: two execs; three; an exec against exit_group; against a
thread making threads; against a failing execve; two failing; two
of an image that cannot be placed. The kernel before the mark hung
in the first race in 15 boots of 15.

Before allocating the mm, resolve_scripts follows up to five
script interpreters. Each lookup takes the ordinary image hold.
The private open and hold survive the prefix read. For a script,
both drop before the next lookup. The ELF image passes its hold
to mm_new and its open to load_one. Failure before transfer drops
both. PT_INTERP remains a separate ELF-only lookup.

The first rewrite discards argv[0] and slides the remaining
staged bytes toward offset zero, adjusting both vectors. Each
later rewrite keeps the preceding interpreter as the new script
operand. Slot moves run backwards before the new prefix is
appended. The original path stays in the thread's buffer for
AT_EXECFN and the task name.

An image is hostile. exec_load.lean models each field as any value
its type holds. no_wrap checks every arithmetic instruction of
exec_load.c. ehdr_within, phdrs_within and field_index bound the
header reads and field accesses in the emitted walk. interp_within
bounds the saved name range by the file and scratch page. no_wrap
includes biasing each PT_LOAD and the entry. segment_interval proves the
partition into aligned private intervals between EXEC_MIN_ADDR and
USER_MMAP_TOP, with a single W^X permission. byte_source proves
congruence for each byte including the leading prefix. clipped_tail
identifies exactly the bytes admitted by the ELF limit. set_result
bounds the entry, end and program header address. load_inv_tso
carries the invariant to x86-TSO. exec_load_sim.py exercises the
same instruction listing. The trusted primitives in exec.c supply
the reported header bytes and perform the requested splices.

The main image and optional interpreter share one unpublished mm.
ET_EXEC uses zero bias. The main ET_DYN uses EXEC_PIE_BASE. Trusted
C sizes the interpreter from the same header snapshot as the walk.
It fits the highest nonempty ET_DYN load just below USER_MMAP_TOP
and sets mmap_next to the bias (lowest page for a fixed image).
This lower bound must clear the main brk plus USER_BRK_MAX.
Ordinary mmap allocations descend from there. MAP_FIXED can still
replace a covered interval explicitly. The main file supplies the
heap end, AT_PHDR, AT_PHNUM, AT_PHENT and AT_ENTRY. The interpreter
supplies the initial RIP and AT_BASE when present.

The private anonymous stack spans USER_STACK_SIZE (8 MiB) below
USER_STACK_TOP. USER_MMAP_TOP is one page below USER_STACK_BASE.
The loader, brk, mmap and mremap leave that guard unmapped.
The initial layout fits in the top EXEC_STACK_PAGES (35 pages).
Trusted build_stack rounds the packed strings plus random bytes
and the vectors separately to 16 bytes and includes VECTOR_SHIFT.
Only pages intersecting that layout get frames at exec. On a
later fault, fault_attempt in sys.c maps an absent stack page
through map_zero_pages. Reads see zeros and the first write takes
a private frame. Fork shares resident pages copy-on-write.

The thread's one-frame exec buffer tracks temporary frames during
execve. A private input page receives one user string at a time.
The two slot pages and up to 32 data pages grow on demand. Each
slot holds a byte offset and length until the string is copied,
then its address on the new stack. exec_end releases all staging
on return or before a nonreturning exit from exec_into.

The layout checks both counts against EXEC_ARGV_MAX. Before each
copy it checks that the length is positive, at most EXEC_ARG_STR_MAX
and within the bytes left of EXEC_ARG_MAX. A violation is E2BIG.
Every write lies inside the initial window. The vectors (argc,
argv, envp, the auxiliary vector) lie at or above rsp and below the
strings. rsp is 16-byte aligned. The seven-pair reference layout
is proved for any counts and sizes
(exec_stack.lean, emitted as exec_stack.c: no_wrap, put_within,
random_within, word_within, auxv_within, arg_slot, env_slot,
frame_site, done_rsp; under SC and x86-TSO); exec_stack_sim.py
fuzzed them first. Trusted exec.c translates vector writes and rsp
down by VECTOR_SHIFT to add seven pairs and the exec path. A static
assertion bounds this layout with maximal strings and padding.
Relies on exec_stack_prims.h's primitives
(arch/x86_64/INVARIANTS.md, "proc/exec.c"). Not yet of emitted
code: the exec buffer's fill (pack_str) and the switch to the new
image (exec_into).

The image is the file the path names, links followed (trusted,
read: exec.c's image_open calls vfs_lookup with follow true, so a
symbolic link that is the path's last component is followed as
Linux's execve does, ENOENT for a dangling one and ELOOP for a loop;
what it arrives at must be a regular file with an execute bit and a
page reader plus a way to read headers, else EACCES).

image_open takes a deny-write hold before the first image read,
or fails with ETXTBSY. Local execute bits are checked before the
hold. FUSE uses fresh GETATTR under the hold for mode and size
because a cached vnode may have old attributes. Each
image reference in the mm protocol above carries one such hold
(`[PEB-1198]`). exec_into returns both on early failure and gives
both to mm_new on success. A lost exec race puts that new mm.
mm_fork takes both through vnode_image_get under the parent lock.
A shared mm needs no extra hold. The last mm_put takes exe out
and calls vnode_image_put, ending the hold before vnode_put.
The mm proof counts the references. Pairing them with the signed
word is trusted C (files/wcount.h), with the atomic transitions
proved separately in files/wcount.lean.

The interpreter takes its own temporary image hold. After its
walk, success or failure, vnode_image_put releases that hold.
Each surviving file VMA pins its own vnode and any FUSE handle.
The main image alone has a lifetime deny-write hold. Neither a
duplicate nor a nested PT_INTERP can start a second lookup.

Exec replaces whole pages in program header order. A later segment
supplies the permissions and contents of every page it covers.
A surviving right slice advances its offset and keeps the absolute
limit. A nonempty file part starts at the aligned file offset. When
memory extends farther, the limit is p_offset + p_filesz. Equal
sizes leave the file page whole. A partial page ends in zeros at
the earlier of the limit and EOF. A wholly missing file page gives
SIGBUS on access. The rest up to the rounded memory end is anonymous
demand zero, from the rounded-down start for a pure bss segment.
Empty segments install nothing. Only stack pages holding the initial
layout are resident at publication. brk starts at the main image's
rounded end.

FUSE headers use a private open description. The busy mark
protects its position with the lock dropped during IPC.
Surviving file records each pin that description before the
loader drops its reference. Reads after publication use explicit
offsets. The daemon must keep the executable stable for the life of
the handle. Vnode exclusion covers writers through this kernel.
It cannot freeze an independently modified remote backing store.

A file that is not an x86-64 executable with a page of program
headers inside it is ERR(ENOEXEC) and the caller's image is whole.
An executable whose segments cannot be placed, or whose entry is
outside the user half, kills the caller with SIGSEGV after the
group's other threads are gone: Linux has passed its point of no
return there, and nothing of the old image is seen again. On
executions: user/t_exec.c runs thirty-three such images
(tools/mkhostile.py) on both kernels and the differential test
compares what became of each. t_demandexec adds sparse images,
replacement, denial lifetime and both data and fetch faults past
EOF. Punix refuses writable executable segments, keeps segment
permissions on bss and clips even a read-only tail before bss.
Linux can retain file bytes when its padzero store fails there.

vfork suspends the caller until the child's address space is no longer
the caller's. The caller cannot run while the child can modify its
memory.

Groups and sessions. Every thread group is in exactly one process
group and one session, which a fork copies and an exec keeps; a
session leader never changes its process group; a terminal is the
controlling terminal of at most one session at a time, and every
group that names it as its controlling terminal is in that session
(the leader's exit and TIOCNOTTY clear every such name together with
the terminal's session word, under proc_lock). The terminal's
foreground group, when set, is a process group of its session.

Stopped groups do not run in user mode. Once a stop signal has been
taken by default, every thread of the group parks at its next return
to ring 3 (and a thread in an interruptible wait is kicked there)
until the group's `stopped` word is cleared, which only SIGCONT's
sender or the group's leaving does; a thread of a stopped group that
is in user mode when the stop is taken parks at its next entry, at
the latest the next tick. A stop and a continue are each reported to
wait4 once.

SIGKILL and SIGSTOP are never blocked. Every write of a thread's
mask after its creation is one of proc/sigmask.c's six functions,
emitted from proc/sigmask.lean: rt_sigprocmask's three changes, the
mask for a wait (rt_sigsuspend, ppoll, pselect6) and its putting
back, a handler's entry (the handler's sa_mask and the signal), and
rt_sigreturn's restoring of the mask a frame the user wrote names.
Proved for any set, any mask read and any union or difference
(put_clean, put_rest): the value written has bit SIGKILL - 1 and bit
SIGSTOP - 1 clear and is otherwise the set asked for. Read, not
proved: that sigmask_put is the only such write (signal.c and sys.c
call nothing else; a new thread's mask is its creator's,
scheduler/sched.c), and the eight one-line primitives of
proc/sigmask_prims.h. Relies on: nothing; the proof asks nothing of
what is read.

What rt_sigreturn restores is ring 3's. The context a handler
returns through is the user's to write; it is refused (SIGSEGV), or
the frame the thread then leaves by has an instruction pointer below
USER_TOP, ring 3's selectors and flags ring 3 could have set itself,
for any context (arch/x86_64/hal/sigreturn.lean, restore_user;
arch/x86_64/INVARIANTS.md, "hal/signal.c"), and a mask as above. On
executions: user/t_sigret.c hands twenty-one hostile contexts and
frames to the reference kernel and to this one, and they agree on
each (for fp_mxcsr, under KVM/hardware where the CPU faults on
reserved MXCSR bits; QEMU TCG does not fault on them, so Linux lets
the child exit there while Punix rejects the image in copy_in_fpu
and test/boot/run.sh checks SIGSEGV under TCG); its last case, a call
made with the nested-task flag set that ends in a handler, found the
entry's flag mask without NT (a panic, mended in
arch/x86_64/hal/user.c).

A pending signal is taken once, the lowest the thread does not
block. Which signal a thread takes at its return to ring 3, the
clearing of its bit and what the group's action makes of it are
sig_take's, rt_sigaction's change is sig_action_swap's, and a
send's noting of its sender and setting of the bit are
sig_post_group's or sig_post_thread's, and a fault's reading of its
action and SA_RESETHAND's reset are sig_fault_action's (proc/sigtake.c, emitted from proc/sigtake.lean and proved in
proc/sigtake_step.lean, with a pending set and a mask as a cell per
signal). In every reachable state of any number of threads of a
group taking, sending, cancelling, changing actions and their own
masks and acting on faults' signals: the signal taken is pending in the set its bit is cleared in
and is not in the taker's mask, so a blocked signal stays pending
(take_own, take_group); it is the lowest such, a thread's own before
the group's; sig_take answers none only when none is deliverable
(take_none); every write of a pending bit or a handler, and every
read of a sender's slot, is by proc_lock's one holder (writes_locked,
lock_exclusive), so the bit taken was set and was cleared by no
other in between; the sender handed out at the clear is the slot's
content for that signal, the thread's own or the group's
(sender_own, sender_group); a send (sig_post_group for kill's,
notify_parent's and the terminal's, sig_post_thread for tkill's and
tgkill's) writes the sender's slot only while the signal's bit is
clear, under the lock, so a second send while the signal is pending
keeps the first's sender (post_group_slot, post_thread_slot); a
signal is
dropped only for SIG_IGN, or SIG_DFL when its default is to be
ignored, and never SIGKILL or SIGSTOP (outcome_drop); a handler is
entered only for a handler's address and never for SIGKILL or
SIGSTOP (outcome_handler); the first process (pid 1, by
sig_is_init's answer) is given a signal's default action only for
SIGKILL or SIGSTOP (init_spared), and a signal it would take by
default is dropped, only one whose action is SIG_DFL (init_drop);
rt_sigaction stores an action only for a
signal that is neither, and both have SIG_DFL always (action_put,
unblockable); a fault's signal is handled only for a handler's
address and a signal the faulting thread does not block, never
SIGKILL or SIGSTOP, and its SA_RESETHAND reset is made only then
(fault_handled, fault_reset; writes_locked covers the reset). On executions (proc/sigtake_sim.py): each send that
finds its bit clear is matched by one take or one cancel, and the
sender a take hands out is the one that send wrote. Read, not
proved: that a word read and written whole under proc_lock is
sixty-four cells (proc/sigtake_prims.h's one-bit reads and writes);
that sig_is_init answers whether the group's pid is 1; that
proc/proc.c drops as it is sent a signal to pid 1 whose action is
SIG_DFL unless the thread it is sent to blocks it (init_drops, in
post_signal and kill_thread), so no send of SIGKILL or SIGSTOP
reaches pid 1;
that take_one, proc_fault_signal and sys_rt_sigaction hold proc_lock around the calls
and that proc/proc.c's callers of the sends, its cancels and exec's
reset of the actions hold it too and store no handler for SIGKILL or SIGSTOP; the
carrying of the action to the caller, and of the sender beyond the
slot's word (the slot as a word, its copy to out->from); what take_one
then does with the outcome (the stop, the death, the frame). Under
the sequentially consistent semantics, one thread per CPU; the
x86-TSO form is owed (a mask is its thread's own word, written
outside the lock, which model/DRF.lean's discipline does not cover).
Relies on: concurrency/'s adaptive lock, by its specification;
"SIGKILL and SIGSTOP are never blocked" above, for the masks the
test program writes.

A group dies with one fatal signal, the first. The word it dies with
(`p->pending`, 0 while the group lives) is set by sig_fatal_set
(proc/sigfatal.c, emitted from proc/sigfatal.lean): the word read,
and only if it is 0 and the number is a signal, the number stored.
In every reachable state of any number of threads setting any
group's word with any number under proc_lock, and reading it outside:
the store is by the lock's one holder, which read 0 and finds 0 still,
of a signal of 1 to NSIG (put_found_zero, lock_exclusive); no other
instruction writes the word (only_put); so a step that changes it is
that store, from 0 to that call's signal (fatal_set), and a word that
is not 0 never changes again (fatal_stays). On executions
(proc/sigfatal_sim.py, with two mutants that must fail). Read, not
proved: that proc/signal.c's make_fatal holds proc_lock around the
call; that proc/proc.c's three other writes of the word
(proc_fault_exit, post_signal for SIGKILL, kill_thread) are the same
test and store under the lock, written out there, not yet calls of
it; that a group's record starts zeroed and nothing clears the word;
proc/sigfatal_prims.h's two primitives. Under the sequentially
consistent semantics, one thread per CPU; the read outside the lock
(leaving(), an acquire load against the primitive's release store)
is model/DRF.lean's open case, and the x86-TSO form is owed. Relies
on: concurrency/'s adaptive lock, by its specification.

A call interrupted by a signal is restarted or fails, never both.
A primitive that returns ERESTARTSYS or ERESTARTNOHAND has done
nothing the caller can observe (no bytes moved, no child reaped);
the return to ring 3 either re-executes the instruction with the
original number (the handler's frame, if one is pushed, carries that
return) or returns EINTR, and clears the kept number, so an
interrupt's return or rt_sigreturn never restarts anything.
