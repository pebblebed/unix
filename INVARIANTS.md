System-wide invariants.

These hold of the kernel as a whole. Every subdirectory has its own
INVARIANTS.md, written in the same three-part form:

  Definitions -- precise meaning of the terms the file uses.
  Relies      -- what this module assumes of the modules and hardware
                 beneath it. Each item must be a Guarantee of some other
                 INVARIANTS.md, or a property of the hardware named in
                 arch/<arch>/INVARIANTS.md.
  Guarantees  -- what this module promises to everything above it.

The tree of Relies and Guarantees is the dependency graph of the kernel.
A Relies entry with no matching Guarantee is a bug in the specification.


Definitions
-----------

Kernel: all code and data that executes at supervisor privilege.

Address space: a mapping from virtual addresses to physical memory and
permissions, as installed in the MMU. Every address space has a kernel
half, shared by all, and a user half, private to it.

Thread: a schedulable flow of control with its own kernel stack.

Kernel entry: a transition from user to supervisor privilege, by system
call, exception, or interrupt. A kernel entry ends when the thread
returns to user mode, blocks in a named wait state, or exits.

Owner: the single module or object responsible, at a given moment, for a
piece of memory or a resource. Ownership can transfer; the transfer
point must be written down at the interface where it happens. For a
page frame the owner is a memory object (a file's page cache, a
shared anonymous object, a process's private anonymous object), never
an address space: a mapping is a counted reference to the object's
page, as is a pin, and the object frees the frame when its count
reaches zero. Shared text, MAP_SHARED and copy-on-write are many
references to one owner. See vm/INVARIANTS.md when it exists.

Bounded: finite, and given either as a constant or as a function of
named quantities. "Eventually" and "finitely bounded" are not bounds.
A statistical statement ("on average", "approximately") is not an
invariant; it belongs in a design note, not here.

Named constants: INTR_OFF_MAX, CORE_MAX, S, IPI_MAX, T, TS and the
like are symbolic. Every bound and every proof in this tree is stated in
terms of them, never in cycles or nanoseconds. Each architecture binds
them in arch/<arch>/INVARIANTS.md; the proofs do not change when the
bindings do.

Stub: the code that runs when the hardware takes an interrupt. It runs
on the interrupted context with interrupts masked, and does one of
exactly four things: acknowledge the interrupt, make a thread
runnable, call the scheduler's tick entry, or run a cross-call
handler. A cross-call handler is one of an enumerated set of bounded,
lock-free functions that another CPU can ask this one to run in
interrupt context, listed in arch/<arch>/INVARIANTS.md; the TLB flush
and the stop-for-panic are the first two. Stubs never block and never
take a lock. Stubs are the only code in the kernel that runs in
interrupt context. See concurrency/INVARIANTS.md, "Cross-calls".

Interrupt thread: an ordinary kernel thread that a stub wakes. A
device's handler is the body of its interrupt thread. Its priority is
a scheduler priority, assigned by policy, and has nothing to do with
the hardware's interrupt priority. "Timer before network" is a
statement about two threads' priorities and nothing else.

Fault: a synchronous exception the CPU raises for the instruction it
is executing: a page fault, a protection fault, an alignment fault. A
fault in user mode is a kernel entry. A fault in kernel mode is not an
interrupt: no stub runs for it, and what happens is fixed by the
Guarantee "Kernel-mode faults" below.

User-access site: an instruction of the kernel, at a known address,
that reads or writes user memory on behalf of a copy-in or copy-out
primitive. The architecture enumerates the sites and gives each a
fix-up address (arch/<arch>/INVARIANTS.md, "User memory access"). No
other kernel instruction touches user memory.


Relies
------

Hardware behaves as described in arch/<arch>/INVARIANTS.md. Nothing
outside arch/ may depend on a property of the hardware that is not
stated there.


Guarantees
----------

Guarantees.lean, at the root, indexes these: for each, the theorems
that back it restated in full, of what instance and under what trust,
and what no theorem covers, with the status of each.

Memory safety. Every kernel access to memory is to memory the accessing
module owns, or that is shared with it under a protocol named in the
owning module's INVARIANTS.md. Every allocation has exactly one owner at
any moment and is freed exactly once, by its owner.

Isolation. A user thread can read or write only memory mapped in its
own address space with the corresponding permission. A user thread can
affect kernel state only through kernel entries.

Privilege. User code never executes at supervisor privilege. The kernel
never executes instructions fetched from user-mapped memory, and
dereferences a user-supplied address only at a user-access site, after
checking that it lies in the user half of the current address space.

Kernel entries terminate. Every kernel entry ends, in a number of steps
bounded by a constant plus the sizes of the arguments it was given,
excluding time spent in a named wait state. There is no path by which
the kernel spins or loops indefinitely at supervisor privilege.
For a futex requeue to the same word, the final wake batch counts the
remaining waiters by walking the locked bucket once. For W threads in
the bucket, the move share takes at most 8 * W + 4 model instructions
(scheduler/sleepq_same.lean, `count_same`; its hypothesis, a chain
that does not change, holds in the concurrent program under the held
lock, and W is at most THREADS_MAX: scheduler/sleepq_count.lean,
`count_same_held`). By reading proc/sys.c, the
wake budget is capped at THREADS_MAX, with at most FUTEX_BATCH wakes
per lock acquisition, and the syscall returns after that final scan.

Invariants survive preemption. Every module's Guarantees hold at every
point at which that module may be preempted or interrupted. Where a
module must transiently violate a Guarantee, it does so with preemption
or interrupts disabled, within a window bounded by the constant in the
next item.

Interrupt latency. From a CPU's first unmask after boot, the kernel
never runs with interrupts masked on that CPU for longer than
INTR_OFF_MAX. Panic and halt never unmask. The optional storm
test's deliberate timed wait is outside the guarantee. The bound
combines model steps and compiled instruction charges for the CPU
and the CPUs it awaits (a lock holder or a cross-call pusher).
A masked stretch can cross a switch. A pass of the scheduler
entered masked ends at the incoming thread's own unmask,
and the bound is of the whole chain. This constant is bound per
architecture in arch/<arch>/INVARIANTS.md, as an expression in the
named constants and the number of CPUs (the cap on threads is in no
term of it). On x86_64 the theorem that every masked stretch's links
sum to at most it has no hypothesis (arch/x86_64/hal/
intr_off_max.lean, `chain_bounded`; what joins the links is that
file's trusted list). It is the
single bound from which all responsiveness guarantees in the tree
are derived: a stub runs within it, and so do the longest spin-lock
section and a waiting cross-call initiator's masked poll.
What it is on x86_64, since 2026-11-28 (PLAN.md, G8p, Part 2),
PEB-1129 (2026-12-01, constant-time lock-order lookup and removal of
LOCKORDER_CHECK=0) and PEB-1165 (2026-12-14, the kernel that lends):
INTR_OFF_MAX n = max (the longest stretch with no pass) (the longest
head + a pass of the scheduler + the longest tail). At four CPUs
the default boot's burst thread dominates with 138 964 steps
(PEB-1128, 2026-12-15). It arms 64 callouts under one mask,
660 + 64 * 2 161. The longest chain through the scheduler costs
2 675 + 58 254 + 416 = 61 345 steps. The pass and waits are model
theorems with compiled charges. tools/intrcheck.py checks the
linked paths through callees against upper bounds with compiler
headroom. The charges include the lock-order wrappers
and home enqueue statistics. The mapping to the models and the
completeness of the chains remain trusted.
THE KERNEL LENDS (Linear PEB-1099, 2026-12-04), AND SINCE 2026-12-14
THE NUMBER IS OF THE KERNEL THAT LENDS. A lender (a thread blocking
on an adaptive lock) requeues the thread it lends to under that
thread's run-queue lock (sched_relevel), masked, a tenure a masked
pass can wait behind: 69 steps by the requeue's own count where the
loop's longest is 53. That a lender's steps keep the pass's ranking
is scheduler/whole4_jl.lean's joint_pass_bounded; the kernel's
instance of it is whole4_jh.lean's, and the lender's own masked
requeue is a stretch with no pass (2 689 at four CPUs including
its 34-instruction bracket). The pass counts parties twice because
the theorem counts every lender as one more party at a run-queue
lock, and the kernel is read with a lender for every CPU, each CPU
once in its pass and once lending though it is never both (the
owner, 2026-12-14: taken as it is; the tighter count is Linear
PEB-1188). Of the loop alone, a kernel that does not lend, the
burst still dominates, with a smaller pass of 32 822 steps.
(The run queues' own safety, no thread in two
places, is proved of the loop and a lender together, at no more
than NCPU = 4 CPUs (more: PEB-1177): scheduler/INVARIANTS.md,
Linear PEB-1171.)
arch/x86_64/INVARIANTS.md, INTR_OFF_MAX, has every
term with its theorem or build check. The 6 924 this file's
readers knew was of the enqueue before 2026-11-16, of no checker,
and of a return to ring 3 whose callees were in no term.

Preemptible and reentrant by default. Any kernel code may be preempted
by a higher-priority thread, and any kernel entry may be entered by
many threads at once, unless that code explicitly and locally says
otherwise. There is no big lock. Each shared datum names the lock or
discipline that guards it, at its declaration. The rules for doing so
are in concurrency/INVARIANTS.md.

Interrupts are threads. Everything a device needs done in response to
an interrupt is done by its interrupt thread, scheduled like any other
thread. The only code that runs in interrupt context is the stub, and
a stub does nothing beyond the four actions in its definition. Hence
all ordering among interrupt handlers is scheduler ordering.

Stubs are bounded. A stub runs with interrupts masked and completes
within STUB_MAX model steps of its own CPU, waiting on nobody; the
cross-call's stub, cross-call handlers included, within
XCALL_STUB_MAX n of its own steps and its requests' pushers'. Both
are terms of INTR_OFF_MAX (arch/<arch>/INVARIANTS.md). This,
masking core-lock sections, the cross-call's push window (three
instructions for each target, from the exchange that puts a request
on a mailbox to the store of its link) and a waiting initiator's poll
of its own mailbox (from the exchange that takes the mailbox's chain
to that chain's end: at most one request for each other CPU, so on n
CPUs n - 1 handler runs, each with its request's walk and at most
one wait on another CPU's push window, H = 16 model steps beside the
handler's own bound; concurrency/xcall2_irq.lean
has why both are masked, and concurrency/INVARIANTS.md, "Cross-calls",
the count) are the only ways interrupts are ever masked. A handler
therefore stays code that never waits.

Kernel-mode faults. A fault taken at supervisor privilege is fatal
unless the faulting instruction is a user-access site. At a
user-access site the fault is the faulting thread's own: the handler
runs as that thread, on its stack, in thread context, and either
resumes at the site's fix-up with the primitive reporting failure, or
makes the access possible (a demand-paged or copy-on-write page of the
thread's own address space) and resumes the instruction. (On x86_64
today the second is done by the primitive: the site's landing reports
the fault, and the copy primitive, in thread context again, asks the
space to make the pages the thread's own and copies once more;
arch/x86_64/INVARIANTS.md, "hal/user.c". To the primitive's caller
the two are one.) The handler
is not a stub: it may take the address space's locks, allocate,
initiate a cross-call and block. What makes this sound is the
precondition every copy primitive carries: it is called in thread
context, with preemption enabled, holding no core lock and no lock the
fault handler may take (vm/INVARIANTS.md, "Copy-on-write", names
them: the space's lock and, under it, the frame allocator's).
Hence no lock argument in the tree considers a fault: outside the
user-access sites a kernel-mode fault resumes nothing, and at them the
thread holds nothing the handler wants. A fault on the kernel half is
fatal everywhere: a kernel mapping is removed only by its owner after
its last use (vm/INVARIANTS.md), so such a fault, an overrun into a
stack's guard page included, is a broken invariant, not an event.
Besides stubs, the only things that can enter at an arbitrary kernel
instruction are such faults, non-maskable interrupts and machine
checks; the faults are fatal there, and the other two are fatal until
a handler written to the stub's rule exists for them.

Threads are conserved. Every thread that exists is in exactly one of:
running on exactly one CPU, runnable on exactly one run queue, waking
on exactly one CPU's wake list, or blocked in exactly one named wait
state. A thread is never in two of these at once, and never in none of
them. Waking is the state between a stub's wake and the pass of the
target CPU's scheduler whose drain makes the thread runnable; the
drain is in batches, so that may be a later pass than the next (a
thread left over waits on its CPU's remainder, a wake list only that
CPU's drain touches); see concurrency/INVARIANTS.md.

No lost wakeups. If a thread blocks waiting for a condition, and the
condition is later made true, the thread becomes runnable. The
mechanism by which this is achieved is specified in
concurrency/INVARIANTS.md; this file only requires that it hold
system-wide.

Names. A path given to the kernel arrives where the reference
kernel's rules say it names: its components in order from the
caller's root or from where the caller says, "." and ".." as
directories have them, mounts crossed, symbolic links followed (at
most SYMLINK_MAX in one lookup; the last one where the call follows),
and where it names nothing the reference kernel's error. A call that
acts on a path's last component arrives at the directory that
component would be looked up in and is handed the component. The
rules are files/naming.lean's (Names, ParentOf), written against
path_resolution(7). Beside a mount or an unmount on another CPU the
promise is of every world that agrees with the mount table at each of
the walk's readings (files/INVARIANTS.md, "The mount table after
boot").

Text. Every artifact in this tree that a human must trust -- source,
specification, proof, build description -- is plain text, readable
without tools other than an editor.


Named waits and SIGKILL (PEB-1230)
---------------------------------

proc/sigkill_thm.lean's Proc.Sigkill.group_exit bounds a live
non-init group's last exit and release after a fatal post. This
is conditional on the progress contracts below. It does not
bound when a parent runs. Proc.Exitmark.collect_follows_release
in proc/exitmark.lean proves that collection implies release and
all three puts. Proc.Sigkill.exit_and_collection combines this
with the release deadline for a reachable exitmark projection.
The puts are visible by the earlier of collection and deadline.

Proc.Sigkill.all_waits_bounded covers every WaitKind below. The
rule function assigns each site to its proof without a default
case. Membership of C sites in this inventory, the translation
to events and the progress contracts are trusted. No check
discovers new C waits. In elapsed ticks let s cover each local
service, including scheduling, interrupt and timer latency,
switch completion, lock reacquisition and bounded interference.
Timer deadlines must advance without ambiguous wrap. A bound on
one scheduler pass alone does not imply service for any thread.

For an active job of rank r the uniform bound is
REQUEST_TICKS + 2s + rs.
A job starts at the post or at later invocation. Proc.Sigkill.phases
charges each wait plus at most s on either side for local work.
With rank at most R, put B = REQUEST_TICKS + 4s + Rs.
Assume all members at risk are included, no unaccounted births,
at most n phases per member to leave, last departure publishing
PROC_ZOMBIE within s, and k cleanup phases ending at
proc_released_set. Then group_exit
gives nB + s to zombie and another kB to become collectible.
These phase counts must cover retries, resource walks, concurrent
drops and each repeated drain. Their uniform bounds remain open.

Proc.Sigkill.witness_progress supplies five active jobs, one per
rule. The disk lock owner depends on a lower-ranked request.
witness_waits applies all_waits_bounded to each job. In
witness_group_exit two members wait for the owner, then publish
at tick three and complete cleanup at tick four. witness_collection
projects release at tick four and collection at tick five.

The inventory follows schedule(SCHED_BLOCK), including the
calls in headers, and the callers of each wait primitive. Sites in
one item share its rule. Theorems named here cover the indicated
parts of that rule. The rest is by inspection unless stated.

### Interruptible waits

Every site in this subsection uses Proc.Sigkill.interruptible
via the kick case of all_waits_bounded. Race assumes a common
order of the two pairs of operations. Post projects the same live
group onto reachable sigfatal steps with stuttering after the
store. Proc.Sigkill.persistent iterates fatal_stays on this trace.
Mask projects an initial zero or an inherited or current mask
store. Proc.Sigkill.unmasked applies put_clean. Assume the tests
observe those values and a positive check reaches retry within s.
After publication the kick must see enrollment or the waiter must
already be headed for retry. Delivery to an enrolled waiter
(including requeue) or an ordinary wake must reach retry within
s too. Fatal retry must unwind within s. The proof splits on
store versus check and gives 2s without another park. These
are interface assumptions over C and the switch, beyond the
component theorems below.

For a live target, post_signal or kill_thread in proc/proc.c records
the fatal signal under proc_lock, kicks every member and wakes the
group channel. See proc/INVARIANTS.md, "A group dies with one fatal
signal", for fatal_stays and the trusted stores. SIGKILL cannot be
masked (proc/sigmask.lean, put_clean). The return path sees the
fatal word even if an ordinary wake won the race with the kick.

sleepq_wait and sleepq_wait_user enter scheduler/sleepq.c's
sleepq_wait_any. With flags zero, after publishing the queue index
under the bucket lock the thread tests its mark and, if clear,
proc_signal_ready. Thus a kill before enrollment prevents sleep,
and a later kick can find the waiter. A changed sequence or futex
word can also prevent sleep. The condition and sequence are
read under one lock or the sequence is sampled first. Interrupted
calls unwind to the fatal check, including where a caught signal
would allow a restart.

scheduler/sleepq_inv.lean proves wake_blocked, kick_in_flight and
wait_reason. Requeue moves only unmarked waiters. sleepq_kick.lean
bounds the rounds up to the next mark clear (kick_rounds). See
scheduler/INVARIANTS.md, "Sleep queues", for the switch composition
still owed. The following sites all use this interruptible rule.

* proc/signal.c, wait_for_signal, serves pause and rt_sigsuspend.
  proc/sys.c, sleep_for, serves nanosleep and clock_nanosleep.
  sys_futex waits on the checked user word for FUTEX_WAIT and
  FUTEX_WAIT_BITSET, private or shared, with or without a deadline.
  A move changes the queue on which the kick finds it. Neither a
  signal nor a timeout consults the wake mask.
* proc/proc.c, sys_wait4, uses chan_block on the parent's wake_seq.
  See proc/INVARIANTS.md, "No lost wakeup".
* files/calls.c, poll_block for poll, ppoll, select and pselect6,
  and epoll_block for epoll_wait and epoll_pwait (both through
  files/epoll.c's epoll_wait_user), use scheduler/pollwait.c's
  poll_wait. All compare the common sequence sampled before
  scanning (scheduler/INVARIANTS.md, "Poll wait queue").
  epoll_inv.lean's report_sound covers reports.
* files/pipe.c, pipe_peek and pipe_read wait for data, pipe_write
  and pipe_write_fault for room. pipe2_wakeup.lean proves
  no_lost_wakeup_reader, no_lost_wakeup_writer and
  no_lost_wakeup_fault. FIFO I/O uses these paths. files/fifo.c
  also waits on either pipe channel for the opposite open count
  to change, dropping both locks before the wait. The FIFO open
  protocol is trusted.
* files/eventfd.c waits for a nonzero count or room to add.
  eventfd_inv.lean proves no_lost_wakeup_reader and
  no_lost_wakeup_writer. files/flock.c's wait_for_change drops
  mount_lock and compares lock_seq for flock and F_SETLKW
  (files/INVARIANTS.md, "Advisory file locks").
* files/unix_glue.c uses the pipe waits for stream data, control
  and paired record writes. rec_read waits on the read sequence
  for datagrams and sequenced packets, dgram_write on the write
  sequence for a named destination. connect_name at a full backlog
  and unix_accept at an empty one compare the name's sequence.
  The glue joining these tests to sleepq_wait is trusted.
* devices/tty/pty.c waits for master input and space in either
  direction through tty_wait_readers with no timeout. These waits
  are interruptible. The sequence is sampled under the tty lock
  before testing readiness. A transfer, flush or hangup wakes
  after dropping the lock. Hangup also ends a slave read that
  would otherwise sleep again. This glue is trusted.
* devices/tty/tty.c, tty_wait_readers, serves tty_io.c's tty_read,
  including VMIN and VTIME (tty_rw.lean, read_answered). Both
  directions of files/netdev.c use virtio_net_wait in
  devices/virtio/virtio_net.c for an empty receive queue or a
  full transmit queue (netdev_step.lean, no_lost_wakeup_reader
  and no_lost_wakeup_writer).
* files/fuse_prims.h, fuse_wait_readers, serves fuse_take on both
  /dev/fuse and /dev/netsock. files/sock.c's sock_wait and the
  timed branch of files/sock_glue.c's sk_wait compare the socket
  sequence for connect, accept, receive and send readiness. See
  sock_wake.lean, no_lost_wakeup, and sock_cover.lean, abort_covers.
  sk_reserve in the same file waits for another TCP reader of the
  socket to finish. It compares the reservation word, which the
  release stores to zero before it wakes the waiters (trusted).
  user/t_sigkill.c holds the first RECV unanswered while it kills
  and collects the second reader (WaitKind.skReserve). Enrollment
  itself is inferred from timing, as for other sleepq calls.
  A daemon request to obtain a timeout uses the sender rule below.

### Waits that test death separately

The channel case of all_waits_bounded uses interruptible for
vfork and stopped tasks. Here the group test replaces the signal
test, is always enabled, and a changed sequence counts as a wake.
The same visibility, service and unwind assumptions apply.

For the sender, INIT, busy marks, sync and final writeback below,
Proc.Sigkill.polling supplies the poll case of all_waits_bounded.
Assume early completion or a sample by one interval after death
becomes visible, and expiry visible through fuse_fatal. Charge
dispatch delay, scanning, bounded slot copy, withdrawal and return
to s (sample time denotes timer eligibility). Table space costs
FUSE_PAUSE_TICKS + s, replies FUSE_SIG_TICKS + s and readiness,
position, I/O and sync FF_SIG_TICKS + s. Exit drain costs
FUSE_EXIT_WRITEBACK_TICKS + FUSE_SIG_TICKS + s. The build checks
these intervals and REQUEST_TICKS against C with sigkillconst.py.
The owner case covers enqueue to fusewb with bounded queue lock
service. Neither proof needs a daemon reply. The worker's own
idle wait and daemon service have no termination claim. No user
exit may depend on the worker finishing unbounded I/O.

* proc/proc.c's do_clone with CLONE_VFORK and proc_park_stopped
  pass SLEEPQ_UNINTERRUPTIBLE to chan_block. Both test group_leaving
  under proc_lock before sampling wake_seq. The fatal post wakes
  that channel even if no child exits or no SIGCONT comes.
* files/fuse.c's fuse_send serves every synchronous FUSE operation
  (including page fills, FLUSH, RELEASE and DESTROY) and netsock
  request. Even a no-reply message can wait for a slot. A full
  table costs FUSE_PAUSE_TICKS per scan before testing
  fuse_fatal. For a reply, fuse_wait_slot tries an interruptible
  wait first. On interruption it waits at most FUSE_SIG_TICKS
  before the loop tests again. A dying sender can reclaim PEND or
  SENT without the daemon. A slot being copied must first leave
  the copying CPU's hands. See files/fuse_step.lean, own_excl,
  no_orphan, no_lost_wakeup_sender, no_lost_wakeup_reader and
  abort_covers. The bound on the copy and its scheduling is owed.
* files/fuse_mount.c, fusefs_ready, waits for INIT. In
  files/fuse_vnops.c, pos_begin drops pos_lock while another
  operation owns the open file's busy mark. io_begin drops
  page_lock while another writer owns the node. All use timed
  uninterruptible waits and test fuse_fatal at intervals of
  FF_SIG_TICKS plus the time to run and reacquire any lock.
  Killing a contender requires no answer to the holder's request.
* files/fuse_vnops.c, fusewb, sleeps on wb_ready until enqueue
  changes wb_seq. It takes the ordinary writing turn and waits
  for daemon replies or connection abort without a user deadline.
  fusefs_sync waits on wb_done while its mount has work, checking
  fuse_fatal every FF_SIG_TICKS. Completion wakes all after the
  vnode put. Forced unmount aborts before entering this wait.
  A stalled daemon can delay other mounts on the single worker.

* files/fuse_glue.c's fuse_fatal also recognizes a user thread
  with its group still attached but its space cleared. The last
  raw exit can reach mm_put or fdtable_put without a fatal signal
  or exit_group. The zombie can no longer be kicked. Without this
  test a silent FLUSH could prevent proc_released_set forever.
  Final mapped writeback allows FUSE_EXIT_WRITEBACK_TICKS per
  drain. The thread records a monotonic deadline. fuse_wait_slot
  uses only FUSE_SIG_TICKS waits until fuse_fatal sees expiry.
  FLUSH and RELEASE run with the ordinary exit rule restored.
  See proc/INVARIANTS.md, "A thread off its group names no space".

### Waits that depend on another kernel path

Proc.Sigkill.all_waits_bounded uses request_bounded for disk.
Assume each pending interval advances at least one tick toward
the original deadline or completes with at most s dispatch lag.
At timeout return within s. Induction gives REQUEST_TICKS + s.
Every other site below uses its owner case. Progress.lower must
extend reverse LOCKORDER depth to a decreasing natural rank on
all actual dependencies. Proc.Sigkill.decreases reverses bounded
ascending indices. Other edges must decrease too. Sibling jobs
share a time origin. Sequential work must have separate phases
or decrease rank on the remaining chain. Progress.finish assumes
at most s to finish once all dependencies finish, including at
rank zero. This requires bounded contenders and owner work, no
lock held across unbounded user or daemon service, and the site
conditions below. The concrete ranking and bounds are open.

* proc/proc.c, proc_exec_sole_thread, waits on wake_seq for the
  other members to leave. It has marked exec_pending and kicked
  them. proc/mm_thm.lean's one_exec and sole_thread exclude two
  exec waiters and justify the switch. The exit bound for all the
  other members is still needed.
* files/vfs.c's cache_wait compares the page cache sequence
  uninterruptibly. cache_enter and proc/mm_alloc.c's
  reserve_builders await the end of change intent. files/tmpfs.c's
  begin_change waits for existing builders to release reservations.
  cache_sweep in proc/mm_alloc.c awaits reverse link removal by a
  dying mm. proc/sys.c's fault_attempt waits out invalidation and
  tests dying on retry. See files/INVARIANTS.md, "Size changes on
  tmpfs", for the gate and lock drops. A bound on repeated changes
  and the sweep is open.
* devices/virtio/virtio_blk.c, request, waits uninterruptibly for
  the disk to answer one chunk or flush, with disk_lock held. It
  compares the worker's sequence and leaves after REQUEST_TICKS
  at most, after which every later request fails at once. A
  thread behind it on disk_lock waits as long for each request
  ahead. The bound needs no proof of the device. That a sound
  device answers sooner is assumed (devices/virtio/INVARIANTS.md).
* files/fuse_mount.c, ff_unmount, aborts before waiting a tick at
  a time for init_gone. The INIT worker's send is covered by abort.
  files/sock_glue.c, dev_release_op, aborts and unpublishes the
  table, then sleeps a tick at a time until ns_gate is zero.
  ns_get spans just the pointer and reference operations. A bound
  on overlapping entrants keeping the count positive is open.
* Every adaptive_acquire may spin or park on the turnstile
  (concurrency/gatelock2.c, turnstile_block). LOCKORDER ranks
  dependencies. gatelock2_bound.lean bounds chain lock tenure and
  waits (tenure_bounded, wait_bounded) and the release path
  (wake_bounded). A bound on every owner's work and service of
  each waiter is still needed. Core lock spins and cross-call
  polling rely on the interrupt latency guarantee above.
* time/callout_glue.c, sleep_ticks, arms and blocks under one mask.
  This and the timed queue waits rely on timer service. Cancellation
  can await a running callback (time/callout_thm.lean, cancel_sync
  and cancel_round). See time/INVARIANTS.md for the pinning and
  callback restrictions. Hardware polling, including serial output,
  depends on the architecture's device progress assumptions.

### Kernel threads and tests

time/handoff.c parks interrupt threads awaiting posts (handoff.lean,
blocked_clean and post_wakes_waiter). The idle loop's intr_wait,
the reaper's REAP_TICKS sleep and yield, and thread_life.c's final
switch after exit have no live user target. The boot exercise's
explicit parks in arch/x86_64/boot/start.c and the FUSE and virtio
selftest waits likewise belong to kernel threads.

user/t_sigkill.c checks status and elapsed time through waitpid.
Punix takes the silent daemon requests. Linux 6.12 leaves the FUSE
request queued because a request already taken can survive the
kill. Local peers stand in for the Punix network devices on Linux.
The test also kills a flock waiter before the FUSE reader holding
the lock, and on Punix a second reader of that same open file.
Internal lock, cache and exec transitions cannot be held at a
chosen instruction by this test. The frame device exercises the
shared wait through receive. A full hardware transmit queue is
not forced. These observations and the local theorems above leave
the end-to-end bound open.
