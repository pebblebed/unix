Plan: minimal viable boot.

Goal: on x86_64 under QEMU with several CPUs, every CPU reaches the
scheduler's idle loop and receives APIC timer interrupts. Stretch: a
per-CPU kernel thread is woken from the tick stub through the handoff
protocol in concurrency/INVARIANTS.md, exercising the interrupt model
end to end.

Status: milestones 1 to 6 done (1 to 3 on 2026-10-27, 4 and 5 on
2026-10-28, 6 on 2026-10-29): the MVP boots four CPUs under QEMU,
each to the scheduler's idle loop with its own calibrated APIC timer
(T = 10 ms) and its own pinned timer thread, and runs preempted
kernel threads across them through the proved thread, wake-list and
run-queue code; a thread sleeps on a callout and wakes on time; a
thread created onto another CPU arrives by the reschedule IPI.
Landed 2026-11-15 and 2026-11-16 (as of 2026-11-16; README.md's status
has the trust): a frame device and what a user-space Go network stack
needs of the kernel (item 18, in part: PCI by ports, virtio-net,
/dev/net0, eventfd and epoll, getrandom from RDSEED, sched_getaffinity,
mmap's reservations and MAP_FIXED, exec's zero pages; the Nebula daemon,
n1k, in progress); the wall clock's epoch; the image's symbolic links,
followed by the walk except as the last component; poll to
RLIMIT_NOFILE; the stacks and descriptor tables on slot arenas;
space_switch masked against an eviction; the callouts with no masked
walk of a list, and INTR_OFF_MAX's chain theorem with one hypothesis
left, exit_losses. The lending lock is a model again (G8r), and the
batched drain a proved twin not yet in the kernel (X12b).
Proofs 1, 2, 3a, 3b, 3c and 4 done; the scheduler loop is emitted
(scheduler/loop.c: schedule and sched_finish, 2026-10-29) with the
run queue, the wake list and the sleep-queue serve as call-refined
abstractions; the model has SC and x86-TSO semantics with the all-RMW
reduction applied to the core lock and to the adaptive lock. The
adaptive lock is emitted (concurrency/adaptive.c, 2026-10-31) with
mutual exclusion and no lost wakeups proved under SC and TSO, the
turnstile call-refined to a membership word and a count; the
turnstile is emitted too (concurrency/turnstile.c, 2026-10-31) with
its FIFO, ownership and no-lost-wakeup theorems under SC and, by
model/DRF.lean's footprint form (a chain lock per chain), under
x86-TSO (concurrency/turnstile_tso.lean); the kernel virtual area
likewise (vm/kva_tso.lean), the address-space program
(vm/space_tso.lean, 2026-11-06), the frame allocator
(memory_management/page_alloc/frame_tso.lean, 2026-11-09), the
descriptor tables (files/fd_tso.lean, 2026-11-10) and the filesystem
contexts (files/fscontext_tso.lean, 2026-11-10), the page
walker's reads of the entry word still owed; the thread state
machine and the run queue under TSO by model/Lag.lean (2026-11-09:
threads/thread_tso.lean, scheduler/runqueue_tso.lean), the theorem
for a word stored plainly and compare-and-swapped remotely. Procedure
specifications are in (model/Refine.lean,
2026-10-31): a client proves against a procedure's abstract body and
reads the result off the program with the real body inlined, the
link a `decide`. Memory is in (2026-10-31): the boot allocator reads
the multiboot map and populates a page frame allocator emitted from
memory_management/page_alloc/frame.lean, proved against the adaptive
lock's specification (one owner per frame, freed once, the count is
the list), with a slab over it. Threads are dynamic (8b, 2026-11-01):
records from the slab through a cache that never blocks, exit and a
reaper, one static idle thread per CPU in its CCB; stacks come from a
boot-time pool until vm maps them with guard pages. Item 9 is under
way (2026-11-02): vm/tlb.lean is the generalized-TLB machine
(paging-structure caches included) with the shootdown protocol and
its theorem that a page an unmap frees is in no TLB and no table; the
HAL's TLB primitives are trusted x86_64 C (arch/x86_64/hal/mmu.c:
join-then-load, INVLPG, the fence), the cross-call facility is in
(concurrency/xcall.c, the TLB flush its first handler, the stop IPI
beside it) and the kernel runs on its own tables with a direct map of
all memory, so memory above 1 GB is in the allocator. The first vm
code is emitted (vm/kva.lean -> vm/kva.c, 2026-11-02): map and unmap
on the kernel virtual area under the adaptive lock through its
specification, with every step of the program proved a step of the
TLB machine (the entry write is `map`, the clear `unmap`, the set's
load `snapshot`, the cross-call every CPU's `ack`, the in-flight
record's clear `done`), so along every trace of the kernel and the
hardware together the machine's invariant holds and the frames an
unmap returns are in no TLB and no table (unmap_clean_c); the boot
exercise runs the protocol through them across four CPUs; the area's
region allocator (vm/kva_region.c, 2026-11-03; emitted from
vm/kva_region.lean and proved, 2026-11-11) hands out the runs
those mappings go in, and kernel stacks are mapped in it from
arbitrary frames with an unmapped guard page below each (vm/kstack.c,
2026-11-03), an overrun double-faulting onto a per-CPU reserved stack
and printing its frame. The unmap is batched (2026-11-04): tlb.lean's
operation is over a list of paths, grown by each clear while written
and flushed as one, and kva_unmap_run(va, n) is the emitted batch,
returning the frames as a chain; a stack is now one shootdown.
Address spaces, on the same TLB model, in three stages (decision 8
below): stage A is in (2026-11-04, vm/space.c: a space is a root
frame with the kernel half copied in, made, loaded by space_switch and
destroyed when its set is empty); stage B is in (2026-11-04,
vm/space.lean -> vm/space_vm.c: space_map and the batched
space_unmap_run on a space's user half, the protocol over the space's
set, with the test program's CPUs switching spaces at random so the
sets are dynamic and space_switch is matched to the model's join and
load; the boot exercise maps a run of user pages, loads the space,
unmaps the run as one shootdown while a member and sees the
replacement frames through the same addresses); stage C is in
(2026-11-04, tlb.lean's `live`, `create` and `destroy` with
`destroy_clean`: a space whose set is empty has no pair of its
subtree in any TLB, so its tables and frames are freed as they stand
with no shootdown; space.lean's test program makes, uses and destroys
its spaces, and the emitted space_destroy is the lock, the set's
check and the two trusted frees; the boot exercise destroys the
populated space and counts the frames back). Address spaces are in;
tlb.lean carries permissions (an entry and a cached pair have one;
`narrow` is the unmap protocol on a page that stays mapped, `widen`
needs no flush) and space_protect is its program (2026-11-06,
vm/space.lean -> space_vm.c; `narrow_clean_c`); item 9 keeps
copy-on-write's proof (fork is copy-on-write since 2026-11-12, by
trusted steps over the proved protocols and a proved share count),
memory objects and the TSO work open. 7b is done
(2026-11-10: the loop proved of its real pick and enqueue and of the
wake list's real push and drain, scheduler/whole_thm.lean), and 7e,
its liveness as bounds (2026-11-10, scheduler/whole_live.lean).
User mode is in (item 10, 2026-11-05): syscall/dispatch.lean ->
dispatch.c is the dispatcher (write, exit, ENOSYS) with the proof
that its one call touching user memory is reached only with a
bounded range inside the user half; the HAL has the user segments,
rsp0 and the kernel GS base set on every return to ring 3, a
syscall/sysret entry, SMEP and SMAP with one user-access site in a
fix-up table, a ring-3 exception ending its thread, and a thread's
space installed lazily on its return to ring 3; the boot exercise
runs two ring-3 threads that write, are refused a kernel pointer
and an unmapped one, and end by exit and by a page fault. Processes
are in (item 11, 2026-11-05): proc/proc.c and proc/exec.c, trusted,
give thread groups with the parentage tree, clone (threads, fork by
an eager copy until 2026-11-12 and copy-on-write since, vfork), exit and exit_group, wait4, kill with fatal
default signals, and execve of static ELF images embedded in the
kernel; the dispatcher's proof grew to the seven calls that take a
user pointer (write, exec's path, vectors and strings, wait4's
status); init, pid 1, runs the exercise the harness checks. Open in
item 11: the proofs over proc (references, the tree, no lost
wakeup) and file tables and the other shareable resources. Item 12
is under way (2026-11-06): the ABI target is
decided (decision 11: Linux 6.12 x86_64, static musl 1.2.5,
syscall/ABI.md) and the user floating-point state is kept across
every crossing (arch/x86_64/hal/fpu.c, trusted; init's exercise
checks it), and the dispatcher covers the calls a static musl
program makes before main with every site proved (syscall/ABI.md);
the differential harness against Linux 6.12 is in and passing
(test/diff), signals are delivered to handlers
(proc/signal.c), and a hosted program linked against musl agrees
with Linux (user/t_musl.c), and the floating-point discipline is
a machine with its theorems (arch/x86_64/hal/fpu.lean) and the
entry code a proved program of that machine
(arch/x86_64/hal/fpu_entry.lean; since 2026-11-12 hal/fpu.c is
generated, nothing is saved at the entry and the save is deferred to
the switch, proved in the scheduler's own loop:
arch/x86_64/hal/fpu_defer.lean, S4's grain (8)). Item 9's
two worktrees are merged (2026-11-06: space_protect, and DRF
applied to the turnstile and kva), and DRF is applied to the space
program too (2026-11-06, vm/space_tso.lean), closing item 9's TSO
thread but for the walker. Decision 13, musl's own runtime and
nothing more, is in (2026-11-06): mprotect, the one timed
interruptible sleep (15), futexes (12), threads as pthread_create
makes them, tkill and tgkill, and musl's pthreads agree with Linux
(user/t_thread.c); the present bit of decision 14 followed
(2026-11-07: Perm.none in tlb.lean, PROT_NONE keeping the page).
Item 13 is under way (decision 16, 2026-11-08): its first slice is
in, the initramfs as a multiboot module, the VFS with its three ops
tables and contracts (files/INVARIANTS.md), descriptor tables, the
file calls, the copies emitted from files/rw.lean (copy_within) and
/dev/null and /dev/zero from files/mem.lean, and its second slice,
pipes (files/pipe.c, the sleep queue's third client); user/t_file.c
agrees with the reference kernel over the same archive, and its
third, the console as a terminal (devices/tty/tty.c) fed by the
first device interrupt thread (the serial port's, through the I/O
APIC and the proved handoff), user/t_tty.c reading what the harness
types. Item 13 is in. Item 14 is in (2026-11-09): busybox's ash as
/bin/sh over the archive's hard links, poll added for it, and a
27-line scripted session agreeing with the reference kernel. Item
15 is in (2026-11-09): job control (process groups, sessions, the
controlling terminal, stop and continue, SIGTTIN and SIGTTOU,
syscall restart), user/t_job.c and a job-control shell session
agreeing with the reference kernel. Item 16 is in (2026-11-09):
poll's wait queue (event-driven, scheduler/pollwait.c), user/
t_poll.c agreeing with the reference kernel; select, pselect6 and
ppoll are in (2026-11-12, row S2: the dispatcher reads pselect6's
pair, checks the address in it and reads the set there).
Item 17 is in (2026-11-09): the PS/2 keyboard on IRQ 1 feeds the
console terminal, so the text-mode display is an interactive
console. The descriptor table is emitted (2026-11-09, files/fd.lean
-> fd.c): its operations under the adaptive lock's specification,
proved for any number of CPUs and carried to the lock's real bodies
by refinement, with the open-file count (a file's count is the slots
naming it in every table plus the references held, so it is freed
exactly when the last reference goes) and the last put closing a
table alone; exec's close is now one slot per section of the lock,
as Linux's; the contexts moved to files/fscontext.c, emitted in turn
from files/fscontext.lean (2026-11-10) with the vnode count (a
vnode's count is the contexts' root and current-directory words
naming it plus the references held), the share count and the last
put dropping a context's vnodes alone, under SC and x86-TSO
(files/fscontext_inv.lean, fscontext_tso.lean); the storage is
files/fscontext_alloc.c, trusted. Found on the way to the sleep
queue's proof (2026-11-09):
sleepq_kick lost its kick when a requeue moved the
thread between the kicker's read of sq_idx and its lock (the kicker
saw another index and left; the thread slept on with its mark set
until the new channel was woken: a signal or a timeout lost for a
requeued futex waiter); the kick now reads again, as Linux's
unqueue_me retries. The sleep queues are emitted (2026-11-09,
scheduler/sleepq.lean -> sleepq.c): a doubly linked list per lock
(chan_prev beside chan_next, so the kick's unlink needs no walk), the
wait (sleepq_wait_any, sleepq_wait and sleepq_wait_user its inline
wrappers), wake, requeue and kick, proved for any number of CPUs that
the lists are well formed and a queued thread's index names its list,
that every wake finds its thread BLOCKED, that a queued thread whose
mark is set has a kick in flight for it (the property the requeue race
broke), and that a wait returns a reason, under SC and, since
2026-11-10, under x86-TSO (scheduler/sleepq_tso.lean). Found
on the way, the second: a kick for a wait that had ended could take
its thread off the next wait, which returned 0 (nanosleep returned
early with success); the kick now takes a thread off only if a mark
is still set, and a wait clears the mark when it begins. 7b landed
2026-11-10 by the contracts route: every state of the loop with the
real run queue and the real wake list in its calls is related to a
state of loop.lean's abstract program (scheduler/whole_r.lean,
`rel_reach`), so loop.lean's five theorems hold of that program, a
RUNNABLE worker is on a real FIFO or popped, and a thread on a wake
list is WAKING and on no FIFO (scheduler/whole_thm.lean). 7e, the
liveness of that program, landed the same day as bounds in the steps
of the CPU waited on (model/Progress.lean): a pass through schedule,
the drain, and a ticket's tenure at a run queue lock are each bounded
(scheduler/whole_live.lean: `schedule_bounded`, `drain_bounded`,
`tenure_bounded`), a drained thread is RUNNABLE and queued
(`drained`), and under a scheduler that moves every CPU in every F
steps the pass is bounded in all steps (`schedule_fair`). The sleep
queues' TSO form followed (scheduler/sleepq_tso.lean, `sleepq_tso`,
by model/Lag.lean, with one clause added to the SC invariant). The
cross-call is emitted (2026-11-10, concurrency/xcall.lean ->
xcall.c, until then trusted C): the mailbox's exchange with a link
per CPU and a count of acknowledgements, proved for any number of
agents, any of which may drain any mailbox at any time (so a stub
interrupting its own CPU's push or drain is covered), that every
counted mailbox runs the handler exactly once with the request's
arguments (`run_owed`, `push_fresh`), that the wait returns only
after the last run (`wait_covers`) and that no drain reads a request
after its initiator's frame is gone (`no_use_after_return`). Found
on the way: the trusted C deadlocked. Its push (exchange the request
in, then store the link) ran with preemption off and interrupts on;
two CPUs calling each other could each take the cross-call interrupt
between the two instructions, and each stub then spun, masked, on
the link the other's interrupted code had not written. The window is
now masked, and concurrency/xcall_irq.lean is the proof that this is
the fix, on the same program under an interrupt discipline (a stub
starts only on an unmasked CPU, runs to its end, and the code under
it does not move): `spin_runnable`, a drain that reads a pending
link waits for a CPU that is masked, not interrupted and one
instruction from the store, and `lax_deadlock` with `dead_forever`,
the same discipline with nothing masked reaches the state above and
never leaves it. The two-instruction window is inside one
translation block under QEMU, which is why no boot ever hit it. The
guarantee beside it was tightened (2026-11-11): a cross-call is
issued holding no core lock, since a CPU waiting for one masked
takes no interrupt (concurrency/INVARIANTS.md, "Cross-calls").
Since 2026-11-12 (8509a3e, row C2's grain C2.6) xcall.c is emitted from
the second family, concurrency/xcall2.lean. The wait's poll is masked
(xcall_poll), and a call returns within CALL(n) awaited steps
(xcall2_call.lean, `call_bounded`). The first family stays, proof only:
the second is proved by refinement onto it.
Next:
the proof backlog at the end of the milestone table: the wake
list's TSO form, which was neither theorem's case (in, 2026-11-11,
by model/Wait.lean, and the cross-call's with it),
and the adaptive
lock's progress: its invariant landed 2026-11-11
(concurrency/adaptive_live.lean, `wake_coming`: a thread asleep on a
lock always has a wake on its way, the barging chain that
adaptive.lean argued in prose), and its bound the same day, in
model/Progress.lean's form (concurrency/adaptive_bound.lean,
`wake_bounded_from`: a wake owed is made within S + D + 38 + n *
CHAIN steps of the CPUs waited on, the picks good, S the holder's
section and D its stretch off its CPU). Found on the way:
adaptive.lean's test never blocked; mended the same day (row B1b: a
holder may be taken off its CPU inside its section, and the test
reaches the slow paths, `block_reached`). In flight since 2026-11-11,
one cloud session a row, each on modules of its own (the rows are the
plan board's; a session pushes whole proofs to main and rebases
first):
B1, the adaptive lock's bound on good picks (in), then the FIFO (in,
of the turnstile's program; its composition with the lock owed), lock
progress (in: a wanted lock is taken within a bound, and barging
starves) and lending (decided, "Lending"; in: the run queue entered
by effective priority, LOCKORDER's ranks corrected, and the record,
concurrency/lend.lean, emitted as lend.c and not yet called; next
the edit to adaptive.lean's test, then the turnstile's queue by
level, the walk and the requeue);
M2, the wake list under x86-TSO and with it the cross-call (in,
both: the third bridge is model/Wait.lean, `wait_view`;
scheduler/wakelist_tso.lean and concurrency/xcall_tso.lean have the
two modules' theorems of the states x86-TSO reaches, and the
cross-call's `return_drained`; the row is done);
M2b, the two under x86-TSO and the interrupt discipline at once (in,
2026-11-11: model/TSOIrq.lean is the machine with one store buffer a
CPU, shared by its thread level and its stub, and `share_view` its
reduction to a buffer an agent where no load is made over the other
level's stores; concurrency/xcall_tso_irq.lean and
scheduler/wakelist_tso_irq.lean are the two modules' theorems of it;
the hardware line both had rested on, that an interrupt drains the
buffer, is retired, "Memory model"; the row is done, and what it
leaves is in the proof backlog);
V4, the region allocator emitted (in, 2026-11-11: vm/kva_region.lean
-> kva_region.c, no two outstanding runs overlapping, the free
extents merged, the section bounded, under SC and x86-TSO; the proof
backlog has what is owed); V1, the open part of item 9 (this row
alone edits vm/space.lean and vm/tlb.lean for the wave; the step
theorem's six windows are modules of their own since 2026-11-12,
vm/space_step_a to _f and their join vm/space_step, no statement, pc
or name changed, so an edit to a window rebuilds that window and what
follows the join, and space_sim imports vm.space_step): in,
2026-11-12, one push that changed
vm/space.lean, so expect the rebuild of vm/space, space_sim and
space_tso (tlb.lean is untouched; the pcs of space.lean's program at
or after 28 are one higher, the concrete program's likewise): the
map's permission is threaded through the test program and
SPACE_PROT_COW is a code of the proved encoding; a frame's share
count is emitted (memory_management/page_alloc/share.lean ->
share.c); fork is copy-on-write (vm/space.c, user/t_cow.c agreeing
with the reference kernel; vm/cow_sim.py checks the statements on
executions); owed, and next: the fork's and the fault's steps emitted
from Lean with the count in the program's state (item 9 has the
statements; in, 2026-11-12: vm/cow.lean, the three steps and their
test as a program of 196 instructions with the share count inlined
and the lock its specification; vm/cow_inv.lean, its invariant, every
clause checked first by vm/cow_prog_sim.py on the program's text;
vm/cow_lem.lean and vm/cow_step.lean, the invariant of every
reachable state for any number of CPUs; vm/cow_thm.lean, from it
`count_mappings`, `writable_single`, `mapped_live`, `section_excl`,
`fault_private`, `fault_widen` and `writable_kept` (a writable entry
is taken away only by its own space's share or unmap, the shape the
copy-out's retry bound needs); vm/cow_tso.lean, the same of every state
x86-TSO reaches, `cow_tso`, with nothing buffered outside a section;
vm/cow_ref.lean, the count, a writable frame's single mapping and a
mapped frame's life of the program with the lock's real bodies, SC,
by refinement (`count_mappings_c`, `writable_single_c`,
`mapped_live_c`); vm/cow_tlb.lean, the link to tlb.lean's machine
with a mapping for a leaf, `sim`, and the fifth statement,
`share_clean`: after the share's write-protect and its cross-call no
CPU holds a pair for the entry that allows writing (`cached_write`
in general, `fault_clean` for the fault's copy); owed: the concrete
program's x86-TSO form and the link carried to it, and then the
printer, nothing being emitted from it yet; the grains are under
"V1's row, Owed, in order" below); P1, the thread
lifetime theorem (in, 2026-11-11: threads/thread_life, thread_exit
and the reaper's pass emitted and proved over scheduler/loop.lean's
invariant by a simulation, under a stated discipline on wakes; then
that discipline as a theorem, in, 2026-11-11: threads/thread_wakers,
a wake token beside the lifetime program, `wakers_allowed`, with the
sleep queue's and the turnstile's statements beside them in
scheduler/sleepq_wakers and concurrency/turnstile_wakers; three of
the eight wakers are trusted C; the proof backlog has what is
assumed and what is owed); S1, the dispatcher
through the copy primitives and the fix-up table (syscall/dispatch
and the user-access sites; in: the site's machine and the table's
completeness, arch/x86_64/hal/uaccess.lean and uaccess_table.lean,
and the dispatcher's sites carried through them,
syscall/dispatch_copy.lean, and the two routines with their table
emitted from the model, hal/uaccess_site.S; owed: the primitives'
bodies above them); F1, open files'
and mounts' share of the vnode count (in: files/vnode.lean, emitted
as files/vnode.c, the backlog has what is proved), then the VFS core
against its contracts (in for the references: the path walk is
emitted there too, and files/INVARIANTS.md has each contract proved,
or read of the initramfs and the two devices; owed: where the walk
arrives); P2, the process invariants (proc/: the sections of
proc_lock as programs; in: the table of groups proved and emitted,
proc/proc_table.lean -> proc_table.c, pids unique and the lookup
right; the parentage tree and the groups' threads over it proved of
their model, 2026-11-12, proc/proc_tree.lean with
proc/proc_tree_thm.lean's `tree_ok`, `parentage`, `group_threads`,
`hand_exclusive` and `run_ends`, under sequential consistency and,
by proc/proc_tree_tso.lean, of the drained state under x86-TSO; the
printer for six of its functions is written (proc_tree_gen.lean) and
their C not yet landed; what is owed is in the proof backlog's item
as grains, "P2's row, Owed, in order"; the backlog has
the sequence and what executions refuted). No row edits
scheduler/loop.lean, concurrency/adaptive.lean, vm/tlb.lean or
vm/space.lean, whose rebuilds everyone would pay. A second wave the
same day, of grains small enough to state whole, one session each:
the keyboard's extended keys (hal/keyboard.c; in); the signal
leftovers of item 15, one at a time (proc/; SA_NOCLDSTOP in); VTIME
(devices/tty; in); the wake list's push window under the interrupt
discipline (scheduler/wakelist_irq, after concurrency/xcall_irq; in,
`spin_awaits`); the region allocator's count as the sum of its free
extents (vm/kva_region_count; in, of the runs the C can make: the
statement was false of the model's fall-through past the bad-pool
primitive, where the C stops); and a mutation harness for the
simulators (tools/). Row B1 has gone on to lending and is split in
two by the owner: B1 keeps concurrency/turnstile*, concurrency/lend*,
scheduler/runqueue and scheduler/sched.c (the levelled turnstile,
then the scan, the walk and the requeue); B1b has
concurrency/adaptive* (in, 2026-11-11: the test's edit, a holder
taken off its CPU by a `choose` and put back, five instructions at
pcs 44 to 48, the lock's five modules re-proved over it and the
bounds with D, the holder's stretch off its CPU; it supersedes B1's
2a72d17, the two sessions' messages having crossed, whose `held`
published a state by the lock's parity with no return to RUNNING
and so no term for the bound; the enrolment is still pcs 31 to 35,
the pop now 72 to 74 in the chain lock's section 62 to 79; next
the bound's trace forms under x86-TSO (in, adaptive_tso.lean),
then the forward simulation
from the lock's abstract turnstile to the real bodies, and, once the
levelled turnstile is in, the lending calls in adaptive.lean with
"Priority is lent" as the lock's invariant; and meanwhile, from
B1's list: the scan, in (lend_epri, concurrency/lend_scan.lean), and
the requeue, (d), which needs a thread taken from the middle of its
level and so the run queue's lists doubly linked. That lands as a
second family beside the first, nothing existing rebuilt: phase 1,
scheduler/runqueue2*.lean and the whole2 family over it, proved;
phase 2, B2 and M1 port their modules to it; phase 3, the emission
switches and the first family goes. Phase 1's first checkpoint is
in (2026-11-12): scheduler/runqueue2.lean, the program (insert,
take and a new remove keeping qprev, and per thread qof and qlv,
the list it is on; sched_requeue(t, p): read qof with no lock, take
that queue's lock, read it again, and move the thread to level p
if it is still there, 143 instructions) with its listing, and
scheduler/runqueue2_sim.py, which checks the lists' invariant and
the requeue's four outcomes on executions (longest lock section
seen: 41 of its holder's steps); scheduler/runqueue2_inv.lean, the
invariant (the roles by pc, CpuOK, QOK, Inv), which the simulator
checks clause by clause; and its proof (2026-11-12): a theorem a pc
(runqueue2_loc.lean the 107 that write no global word, _lock the
lock's 8, _w the 17 stores that leave the lists as they were, _st
the state word's 4, _qs the 7 that link or unlink, over the frame
lemmas of _lem, _fr and _q), runqueue2_thm.lean (inv_reach, and
under runqueue.lean's names queues_separate, runnable_iff, which
gains a third case, a thread a requeue is moving, active_owned,
owned_off_fifo, blocked_nowhere, take_is_best, claim_wins,
lock_exclusive; and requeue_moves: where the requeue returns 1 its
thread stands RUNNABLE on the list of the level asked, its
membership words saying so) and runqueue2_bound.lean
(section_bounded, SECTION_MAX = 30 + 10 * NPRIO: the pick's
section, four steps longer than the first family's; the requeue's
section is at most 41 steps whatever NPRIO is).
runqueue2_tso.lean (2026-11-12): the invariant and every theorem
above of the drained view of every x86-TSO state the program
reaches, memory's lists separate at every moment, and nothing
pending outside the windows. model/Lag.lean does not give this of
the program as written: the requeue's first read of qof is a plain
load of a word other CPUs write, inside a window whenever its
caller has a store pending. The program is right for any value it
returns, so (decided the same day, as time/callout.lean's tick
stub reads its list head) runqueue2_h.lean reads it as any value:
progH is the program with that load a choose below NQUEUES + 1, the
invariant is proved of progH (one pc differs), and model/Havoc.lean,
new, says every TSO run of the program is a TSO run of progH given
the range of the value read, which it proves of every value of qof,
in memory or pending, directly on the TSO steps. The bound comes
from an invariant and no instruction is added. Phase 3, begun
(2026-11-12): runqueue.c is emitted from the second family
(runqueue_gen.lean over runqueue2.lean and its proofs:
runqueue_insert, runqueue_take, runqueue_remove, sched_enqueue,
sched_pick, sched_requeue; struct thread gains qprev, qof and qlv
beside qnext, no assembly reading an offset of the struct; nothing
calls sched_requeue yet); and the first family is deleted
(runqueue.lean, runqueue_tso.lean, whole.lean and whole_j, _w, _r,
_thm, _live, loop_tso.lean, loop_irq.lean, loop_ipi.lean,
root_live.lean, root_fair.lean, whole_sim.py, loop_irq_sim.py),
whole2.lean keeping the six definitions it took from whole.lean in
scheduler/whole_defs.lean and the old-to-new table as a record. The
"2" names stay for now. The INVARIANTS.md files cite the second
family and its constants (CORE 53, SECTION_MAX 30 + 10 * NPRIO,
WORK n = 47 + 53 * n, DRAIN_MAX n = 482 + 636 * n, SCHED_MAX n =
899 + 954 * n), and a module of the second family that names "the
first X.lean" means the deleted one. Still naming the first family
as if it stood: a comment each in model/Chain.lean,
concurrency/corelock.lean, threads/thread.lean, thread_life.lean,
scheduler/wakelist.lean, wakelist_tso.lean, fifo.lean,
loop_bound.lean, loop.lean, vm/kva_region_step.lean and
time/callout.lean, left because an edit to any rebuilds most of the
tree for a word (loop.lean is not this row's to edit); each goes
with that module's next edit. This file's history keeps the old
names. "After 0 nothing was written" is a theorem (2026-11-12,
scheduler/runqueue2_zero.lean, `requeue_zero`: of the run of one
call on any interleaving, its own steps wrote no word but its queue
lock's two; of the program's text, no invariant; under x86-TSO,
`requeue_zero_tso`, it appended nothing to its store buffer, B1b G3). The store lemmas are restated over a store and
a witness with the excuses passed in as predicates, as
scheduler/fifo.lean's are (2026-11-12, scheduler/dlist.lean: `DL g
Q X`, the seven clauses of QOK that read the list's words;
`QOK.toDL`; `DL.frame` for a store inside the excuses, `DL.erase`,
`DL.append`, `DL.linked` for the three that change the witness or
end an excuse; the state word's clauses stay with the client, and
nothing is built on it yet). The row "a requeue beside the loop
keeps the loop's theorems" is B1b's, begun 2026-11-12, in three
parts. (1) IN: the loop's own program keeps the list facts the
requeue reads (scheduler/whole2_d.lean, `jd_reach`: in every
reachable state of whole2's program, at JQ's witness, qprev is the
mirror of each list, a listed thread's qof and qlv name its list,
and a thread whose qof names a list is on it, up to the excuses of
dlist.lean as that program's roles; `JD_step` beside `JQ_step`,
given `Fresh` before and after the step; whole2_dw.lean has the two
facts of each instruction by evaluation, whole2_d_sim.py the clauses
on executions, run first). whole2_j.lean's header still says these
are owed of that program; the module is row B2's. (2) On
executions, IN (scheduler/whole2_rq_sim.py: whole2's program with
agents beside its CPUs, each forever calling runqueue2's
sched_requeue on the same store and locks): the list facts hold
with the agents' excuses beside the loop's, one CPU or agent is
inside a queue's section, a requeue about to return 1 has its
thread RUNNABLE on the list asked, one that returned 0 wrote no
list word, and at every instant with no agent inside a section
whole2_sim.py's own checks hold, its simulation relation to
loop.lean's program among them, an agent's steps being no step of
that program. So the proof's shape is: a requeue's steps are
stutters of loop.lean's program, and the loop's theorems come
across the simulation as they do today. As theorems, OWED, and the
cost is where the proofs live: JQ, JW and the simulation are stated
of whole2's program text and of excuses read off its CPUs alone, so
either those modules take a second source of excuses and of lock
tickets as parameters (row B2's modules), or the family is proved
again of a program that has the requeue in it. Routed
(2026-11-12, the coordinating session): the parameters, general
enough for a second program's source too. First of it IN:
scheduler/whole2_jf.lean, `JQF s Q F` and `JQF_step` (whole2_j's
invariant with the tail's excuse taken from a source `F` as well,
the source consistent with the locks; every step of the program
keeps it at a fixed source; `JQF_none`: with no source it is JQ;
`JQ_step_none`: whole2_j's step theorem as that instance). It is a
module beside whole2_j, which is unchanged, so nothing over whole2
rebuilt and no rebuild is charged to anyone. (2) as theorems, IN
(2026-11-13, G4 and G5 below: scheduler/whole2_q.lean, `qi_reach`
and the theorems of `Scheduler.Whole2Q`, of the requeue beside the
loop as one system; (3) IN too, G7 below, the same day).
ROW B1b, OWED, IN ORDER, as grains (2026-11-12; a grain is one
session; "imitate" names the module whose text to follow):
G1 (small model; alone; done, fde797b). Restate liveness under requeues, as text
only: in scheduler/INVARIANTS.md, "Starvation freedom among peers",
add the sentence that a requeue moves a thread to the tail of
another level of its queue, so the bound runs from the last instant
the thread itself was enqueued or requeued, with p the threads
ahead at that instant, other threads' moves into its level landing
behind it; mark it "not proved; root_fair2's peers_bounded is of
the program without a requeue". Check: the text only; no build.
G2 (small model; alone; after nothing; done, 731d94a). whole2_d_sim.py and
whole2_rq_sim.py into scheduler/Makefile's `sim` target if one
exists, else into HACKING.md's list of simulators with their run
times (30 s; 3 min). Check: both run and print their last line.
G3 (small model by imitation; alone; done, e5c3098). `requeue_zero` under x86-TSO:
in scheduler/runqueue2_zero.lean add the statement that a requeue
returning 0 appended nothing to its store buffer. Imitate
concurrency/lend_scan.lean's `scan_bounds_tso` (a TSO run from a
reached state as the SC run of its instructions) and
runqueue2_tso.lean. Check: `lake build scheduler.runqueue2_zero`,
`#print axioms` pinned, no sorry.
G4 (done, e9bc9bc; LARGER MODEL: a 2000-line simulation proof to re-read and
generalise, where the right excuse has to be found, not copied).
scheduler/whole2_rf.lean beside whole2_r.lean, as whole2_jf.lean is
beside whole2_j.lean: `RelF c a F` with `JQF` in place of `JQ`, and
`rel_stepF` for a step of the program at a fixed source. The queue
clauses J2 and LQ (a thread on a FIFO against the abstract
membership word) need one more excuse in `Src`, a thread the source
has off its list in mid-move (`moving`); add the field to
whole2_jf.lean's `Src` (JQF does not read it). Generate the text
from whole2_r.lean as scratch did for whole2_jf (rename, add ` F`,
fix what the compiler rejects). Check: `rel_stepF` with no sorry,
and `RelF c a Src.none ↔ Rel c a`.
G4, IN (2026-11-13): scheduler/whole2_rf.lean, importing whole2_r
and whole2_jf, neither changed but for `Src.moving`. The excuse
found: `J2F` is J2 with a fourth case, a thread the source has in
mid-move (on no list, its abstract membership word still set, a
requeue being no step of loop.lean's program), and that alone is not
inductive: the claim clears the word of the thread it pops, so that
thread must not be one in mid-move. So `RelF` carries one clause
more, `MV`: a thread in mid-move is on no FIFO, popped by no CPU and
on no wake list or chain. A step of the program keeps it because
what an enqueue links has its word clear (an arrival, a yield) or is
on the drainer's chain, what a push takes has its word clear, and
what a pick pops was on a FIFO (`nomoveQ`, `nomoveL`, `popped_step`,
`MV.step`). `rel_stepF`: a step of the program at a fixed source
keeps `RelF`; `rel_stepW`: the same with the witnesses and how they
changed (`Qrel`, `Lrel`), which G5 needs for `JD`; `RelF_none`;
`rel_step_none`, whole2_r's `rel_step` as the instance. The text is
whole2_r's answers generated with `L.mem τ ∨ F.moving τ` as one
disjunct, so each proof that passed the wake list's case along
passes the new one; a dozen lines by hand. On executions first:
whole2_rq_sim.py now checks `FLock`, `MV` and the relation with the
source at every instant, not only the quiet ones (24 runs, 146528
instants with a thread in mid-move, every clause held; it fails if
no instant had one). Nothing over whole2 rebuilt but whole2_jf (one
field).
G5 (done, 6836911; LARGER MODEL; after G4). scheduler/whole2_q.lean: the requeue
beside the loop as one transition system. State: a `Sys n` of
whole2's program and a `Sys m` of runqueue2's (agents at pcs 3 to
62), sharing `g`; a step is a step of either. The source `F` is
read off the agents: `stale` and `held` from runqueue2_inv.lean's
`stale` and its tickets, `moving` from its `moving`. Prove: an
agent's step keeps `JQF` (new F), `JD` with the agents' excuses
(scheduler/whole2_d.lean's `JD.local` shape; dlist.lean's `erase`,
`append`, `linked`, `frame` for the agent's stores), `JW`
(unchanged words) and `RelF` (a stutter of loop.lean's program);
a program step keeps them by JQF_step, JD_step and rel_stepF. Then
whole2_thm's twelve theorems and runqueue2_thm's `requeue_moves` of
every reachable pair. scheduler/whole2_rq_sim.py is the check that
every clause is true; run it first after any change of statement.
Tell the coordinating session the system's name and that there is
no simulation to whole2 to retarget (S4 asked).
G5, IN (2026-11-13). The system is scheduler/whole2_qa.lean's
`Joint n m` with `JStep` and `JReach` (namespace Scheduler.Whole2):
whole2's program on n CPUs and m agents at pcs 3 to 62 of runqueue2's
listing, on one store; a step is the program's, an agent's
instruction, or an agent's next call. No simulation to whole2 exists
to retarget: the program's text is whole2's, unchanged, and
loop.lean's program is simulated from the joined system directly, an
agent's steps being no step of it. `qi_reach` (whole2_q.lean): every
reachable state has the invariant `QI` against a state loop.lean's
program reaches. Then, in `Scheduler.Whole2Q`, whole2_thm's twelve
(`runnable_queued` gains a case, in mid-move by a requeue;
`lock_exclusive` is of CPUs and agents alike) and `requeue_moves`,
runqueue2_thm's `Requeued` of the agents. A step of the program
keeps `QI` in whole2_qp.lean (`QI.pstep`), a step of a requeue in
whole2_qs.lean (`QI.astep`, its fifty-six instructions). What the
paragraph above did not foresee, each seen on executions first
(whole2_rq_sim.py, every clause of `QI` after every step: 24 runs,
146528 instants with a thread in mid-move; the requeue's text with
its `qof` clear, its `qof` set, its back-link store or its second
read taken out fails each within four thousand steps, the last at
the clause of pc 20):
(a) `JD_step` is of `JD`, whose excuses are the program's CPUs' and
which is false in mid-requeue, so a program step does not keep the
list facts "by JD_step": scheduler/whole2_df.lean, `JDF s Q X` and
`JDF_step`, whole2_d's proofs with a source's excuses carried
(generated as whole2_jf was; whole2_d and whole2_dw unchanged).
(b) The requeue's second read of `qof`, under the lock, rests on two
facts of the loop's CPUs that no module stated: a thread a pick has
popped names the pick's queue until the pick clears the word, and a
thread an enqueue has linked names none until the enqueue writes it
(`JP`). `JD`'s `ofMem` excuses both threads, so without them
`qof[t] = q + 1` under lock `q` does not put `t` on a list of `q`.
Kept by a program step by `roleB_step` (a table of the text and
forty-three pcs evaluated) and by a requeue's two `qof` stores.
(c) What an instruction of the program writes of the six list words
and the two lock words (`PF`, `pf_step`: a table and thirty-five
stores), so that what a requeue knows inside its section stands
(`QI.ag_step`, by runqueue2_fr.lean's `CpuOK.congr`). `Qrel` says
how membership changes and not which list, so the lists of a
requeue's queue are shown unchanged by the chain's uniqueness.
(d) An agent's own clauses are runqueue2_inv.lean's `CpuOK` as it
stands, read at pcs 3 to 62, and its thirteen stores are
scheduler/dlist.lean's `erase`, `append`, `linked` and `frame` from
`JDF.toDL`: the first use of that module. Owed of this system: the
bounds (an agent's tenure of a queue lock is a wait whole2_live's
rankings do not count) and the two liveness guarantees, G7; x86-TSO
(loop_tso2 is of the loop's program alone, and runqueue2_tso of
runqueue2's).
G6 (small model; after G5). whole2_j.lean's own step proofs are
duplicates of whole2_jf.lean's at `Src.none`: split whole2_j into
its definitions and its proofs, import the definitions from
whole2_jf, and replace `JQ_step`'s proof by `JQ_step_none`'s.
Check: every module over whole2 builds with no change of text.
G7 (done, f8bfb95; LARGER MODEL; after G5 and after root_fair2 is read whole).
G1's sentence as theorems over G5's system, against root_fair2's
definitions.
G7, IN (2026-11-13; gate: make with no warning and every "matches" line, boot test PASS, differential test PASS). The sentence is proved, of the joined system's
paced schedules with the agents counted: scheduler/whole2_qf.lean,
`Whole2Q.peers_bounded` and `peers_fair`, with `fifo_agent`,
`leaves_by_pop_or_requeue` and `pos_step`; restated in
scheduler/Guarantees.lean (`peers_bounded_requeue`,
`peers_leaves_requeue`, `peers_requeue_at_tail`); (3) above is this.
What had to be found, on executions first (whole2_rq_sim.py, now
paced, with the clock and every ranking checked after every step: 24
runs, 157352 instants with a CPU waiting on a requeue, every check
held; `--lax`, no tick, and `--cpus`, a CPU waits on CPUs only, each
fail within five hundred steps of seed 8000):
(a) The discipline. Who a CPU waits on is a CPU or an agent
(`AwJ`): behind a requeue's ticket it waits on that agent. The
tick's clock counts the steps of whoever is waited on, and the
discipline constrains no choice of an agent's. Of root_fair2's own
`Aw`, CPUs only, the bound is empty, not false: behind a requeue's
ticket a CPU waits on no CPU (`Whole2Q.behind_agent`), so no steps
are counted while the wait goes on for ever; it is the all-steps form
that is false of schedules where only the CPUs must move.
(b) The ranking. An agent's tenure is counted as a CPU's is
(`acost`, `ark`): the spin's exit, at most 6, and the requeue's
section by its pc, at most 41, so 47 within the CORE = 53 a CPU's
tenure costs. Hence no new constant: every bound of whole2_live,
loop_irq2, root_live2 and root_fair2 stands with n + m for n
(SCHED_MAX (n + m), WORK (n + m), LIVE_MAX (n + m) TS; a tenure
within (n + m + 1) * CORE), an agent being one more party at a lock.
(c) The FIFOs. A requeue's step leaves a FIFO as it was, adds a
thread at its tail (51, 55), or takes the requeue's own thread out
(38, 40): whole2_qs's `QI.astep` with the witness kept (`astep_fifo`,
its four linking steps restated, generated from that module's text).
The position of a thread that stays is not raised by any step and is
lowered by a requeue of a thread ahead of it.
(d) What Liveness says under requeues (`Whole2Q.claim_bounded`,
whole2_qv.lean): the same, the goal lapsing in one more way, a
queue's only thread in mid-move leaving it without a head.
The modules, each beside the one it follows and none of those
changed: model/Actors.lean (Progress.lean and Pace.lean over any
transition system; `jstep` is the joined system's step as a function
and `jreach_iff` ties it to `JReach`); whole2_ql.lean (whole2_live:
`schedule_bounded`, `tenure_bounded`, `schedule_fair`, `waits_of`);
whole2_qt.lean (loop_irq2: `enter_bounded`, `work_bounded`,
`enter_fair`); whole2_qv.lean (root_live2: `claim_bounded`,
`claim_from_work`, `claim_in_pass`, `claim_fair`, `claimed_running`,
`pick_best`); whole2_qf.lean. A step of the program is the old
module's proof with the agents a parameter (`s`, `ag`, `JQF s Q
(srcOf ag)` for `JQ s Q`), generated from its text; what does not
mention the lock waits is used as it stands. An agent's step is new
and small: by one table of the requeue's text it takes a ticket,
serves one, or keeps its place and moves toward its release
(`AStep`, `agent_step`), it writes no wake list's link and no CPU's
record, and it stores a head only inside its own queue's section, so
of a CPU's ranking it changes only the wait at a lock
(`lockPart_agent`) and it leaves standing what a CPU's scan has read
(`scan_agent`). Read, not proved (INVARIANTS.md says so): that a
thread inside a requeue's section is run while a CPU spins behind it,
which is the section's preempt_disable. Owed: the same under x86-TSO
(as G5 says); that the lending walk's calls are among the agents'
(G8); loop_ipi2's reschedule interrupt over the joined system, which
nothing here needed. HACKING.md's line on whole2_rq_sim.py (its run
time and last line) is edited beside the build table, the simulator
having changed.
G8 (the owner has confirmed the wake-one release, 2026-11-12,
b93a2f2; taken, 2026-11-15; the calls emitted and checked on
executions and at boot, dbc22b7; taken back out the same day by the
owner's ruling, G8r, 8eefbe5; the join's theorems OWED, below).
The lending calls in
concurrency/adaptive.lean: lend_return(ts, self) at release and in
the block path after enrolment (row B1's finding,
concurrency/lend_walk2.lean's header), the walk, sched_requeue
where the walk changes a RUNNABLE thread's level; and the
simulation from adaptive.lean's abstract turnstile to turnstile2's
bodies. concurrency/lend_release_sim.py and lend_walk2_sim.py are
the checks. Larger model.
What landed (2026-11-15; dbc22b7). The emitted lock lent, on the
simulator's word and a boot test's (until G8r, 8eefbe5, the same
day: lendlock.lean is a model now); the join's theorems are owed. In
one sentence each.
How the calls enter, and the count that chose it. adaptive.lean's
real bodies are inlined in four families' programs (files/calls_fd,
files/fd and files/vcount, devices/tty, the pipe), and an edit to
adaptive.lean, a comment included, rebuilds them and the lock's own
five proof modules. So the calls are not in adaptive.lean at all:
adaptive.c already calls turnstile_block(l, b) and
turnstile_wakeone(l), adaptive.lean has both as `call`s over abstract
bodies, and the lending is in those two functions' real bodies.
adaptive.lean, adaptive.c and every program that embeds the lock are
unchanged by a byte: no pc moved, nothing re-proved. The price is
that adaptive.lean's abstraction of the two calls is now further from
their bodies ((2) below).
What the emitted lock does. concurrency/lendlock.lean is the lock,
the queue by level, the record and the walk as one program (351
instructions, `prog_eq`), and turnstile.c is printed from it
(turnstile_gen.lean): turnstile_block names the lock in the thread's
`ts_on`, adds one to `ts_enrols` (the enrolment count, w12's (4): a
locked add right after `ts_on`, under the same chain lock, before
the turnstile is read), gives back what the lock lends the caller
(lend_return), reads its effective priority (lend_epri), queues at
that level (turnstile2.lean's block), walks (lend_walk) and blocks;
turnstile_wakeone gives back (lend_return), pops the head of the best
level (turnstile2.lean's wake), lends it the best level left if
sleepers remain (turnstile_best, lend_inherit) and wakes it;
lend_walk is lend_walk2.lean's `walk` with the count's three
instructions in place (`e0` read before the read of where the
thread sleeps, `e1` after the re-read under the next chain, the
raise only if both agree), `turnstile_best` a scan of the level
heads and the raise turnstile2.lean's turnstile_change_pri. The
thread has four new words in the padding of its first line (tsprev,
tspri, ts_on, ts_enrols: no offset moves). lend_changed, a no-op
until now, requeues: sched_requeue(t, lend_epri(t, t->prio)), under
the lending chain lock; and sched_enqueue_home enters the run queue
by lend_epri, not by t->epri, which nothing wrote.
Three things are in no family, each forced (lendlock.lean's header
has each at length). (1) The record is the lock's: two words of
struct adaptive, not of the turnstile, because lend_walk2.lean's
turnstile is its lock and lends after its last sleeper is gone,
while the kernel's turnstile leaves the lock with that sleeper.
lend.lean's text is unchanged; lend.c's `ts` is a struct adaptive *.
(2) A FINDING, and what was done. With the release as adaptive.lean
has it (the fast path when the flag reads 0; `more` the count of
sleepers) the walk's release loses a loan: a thread popped and lent
the best level left is overtaken, another releaser pops the last
sleeper and clears the flag, the thread takes the lock, releases by
the fast path and is lent for ever, or until the lock is next
contended. lend_walk2.lean cannot show it: its release has no flag
and always takes the chain lock. concurrency/lendlock_sim.py
`countmore` is that program and fails at once (`L:`, seed 3000, step
10726). Done: turnstile_wakeone answers 1 also while the record
lends, so the flag stays set and the lent thread's own release takes
the slow path and gives back; kept by it, and checked at every step
(`F:`): a lock's record lends only while its flag is set. Not done,
considered: a release that always takes the chain lock (the walk's
shape; costs every release its fast path and edits adaptive.lean);
a waive when the last sleeper is popped (changes `prog`'s release,
and its cases). OWED BY IT: adaptive.lean's abstract wake computes
`more` from the count, so its theorems are of a flag cleared one
release sooner than the emitted one. Its safety theorems do not turn
on that (a flag set with nobody enrolled is a state its invariant
admits already) and the bounds may; the edit is tsWake's last
assignment made a choice, pcs 76 to 81 one or two up, the five proof
modules and the four families' rebuild. For the owner or the
coordinating session to schedule: nothing else needs adaptive.lean.
(3) The chain is the lock's own index in lendlock.lean, as in
lend_walk2.lean (adaptive.lean's `l % NCHAIN + 1` does not ascend,
and the walk's order needs it to); the C's adaptive_chain ascends
with the class.
Why the walk's theorems are not carried by a simulation, which the
grain's statement supposed. The emitted program is not simulated by
lend_walk2.lean's `prog`: a spinner's failed compare-and-swap is
followed by another with no chain lock taken between, and a release
whose flag reads 0 takes none, and `prog` has neither step (its
`take` goes from a failed compare-and-swap to the chain lock, its
release always to the chain lock); the abstract steps a forward
simulation would owe at those instants need a chain lock another
CPU may hold. So lock order, the hop bound, level_covers,
pop_takes_best, cover_whole, lent_queued, the scan's run theorems,
e1_run and e1_unwaived are OWED OF lendlock.lean's listing itself:
the seven invariants again over 351 pcs, by the family's method (a
table of the text, the cases by name), with two clauses the family
has no need of (the flag set while the record lends; the queue's
lists against the walk's `on` and `tpri`, which
turnstile2_export.lean's best_is_min, pop_best_rest and move_lands
were written to give). Likewise the simulation from adaptive.lean's
abstract turnstile to turnstile2's bodies: owed, and not as stated,
since (2) is in the way; its route is model/Sim.lean's, the walk's
raise of a sleeper on another lock being turnstile2.lean's third
operation by a CPU that holds a second chain, which that family's
test does not do.
What is proved of the emitted text: lendlock.lean's `prog_eq` (the
listing), `prog_storeKinds` (the ten words stored plainly, the
queue's and the CPU's `blk`; every other write a read-modify-write)
and `acquire_text`, `release_text` (the lock in this program and
adaptive.lean's differ only inside the bodies of their calls, so
adaptive.c is this program's lock as printed). No sorry, no axiom,
no warning. What is proved only of a model: everything else (each
family's theorems of its own program). What is checked, not proved
(concurrency/lendlock_sim.py, which keeps roles beside the run and
names no pc; `150 n=4` and `150 n=4 deep`, 22.5 million steps
each, 28120 blocks and 708 hops between them, the cover held at 25
million quiet locks with sleepers, no failure): mutual exclusion, the lock order and two
chains, the hop bound and one refusal a hop, a wake finds BLOCKED,
waiters_flagged, the flag while the record lends, the counts
(lent_covers; exact at quiescence), the queue's structure at a lock
whose chain is free, and at such a lock with no releaser: the
record lends to the owner or a thread in transit, quiet_lends,
level_covers, cover_whole, lent_queued with its walker's window, and
at full quiescence E1 of unwaived threads and the turnstiles one to
a thread. Its must-fail lines: `countmore` (above), `noreturn` (`O:`,
seed 3000, step 23670: the walk asks for the chain it holds),
`nowaive` (`H:`, step 14073), `fifo` (`E:`, step 6017).
The judge. arch/x86_64/boot/start.c: a thread of base level 3 takes
a lock and sleeps; awake, it is RUNNABLE behind six busy threads at
level 2 on four CPUs, which never yield; a thread at level 1 blocks
on the lock. The holder is requeued at level 1, runs, and releases;
the waiter checks the level the holder's counts gave, the level of
the run queue it was last taken from, that it is at its base after
the release and that the lock lends to nobody, and prints `lend: a
holder of base level 3 ran at its waiter's level 1 and is at its
base again after the release` (test/boot/run.sh expects the line in
every boot; without the requeue the holder does not run and the
line does not come). The exercise's lock is of the outermost class:
the run-time lock order refuses a sleep under the demo class.
What is trusted (arch/x86_64/INVARIANTS.md, the lending record's and
the turnstile's glue): lend_changed's requeue and its caller's locks;
sched_enqueue_home's scan; the per-level words as tq->head[p]; the
initialisers.
What is left, in the order it should go. (a) The seven invariants of
lendlock.lean's listing, and through them the statements above:
larger model, several sessions; the first is lend_walk2_inv.lean's
`Inv` with the lock's flag and spin, by a table. (b) adaptive.lean's
abstract wake with the wider `more` ((2)), then the simulation to
the real bodies. (c) The scheduler's side of (d) in "Lending": the
level is read before the run queue's lock is taken, at a requeue
and at an enqueue, so two lenders on different chains, or a lender
and an enqueue, can leave a RUNNABLE thread at the staler answer
until its next enqueue; the mend is the read under the queue's lock,
which is sched_requeue's and sched_enqueue's text
(scheduler/runqueue2.lean), not this grain's. A releaser whose level
falls is not made to reschedule. (d) Bounds: a chain lock's section
now holds the walk, and SLEEPQ_SECTION_MAX, read off the sleep
queue's requeue, does not count it though the locks are one table;
LEND_SECTION_MAX and sched_enqueue_home's LEND_SCAN are named in
arch/x86_64/INVARIANTS.md and owed to INTR_OFF_MAX's expression;
adaptive_progress.lean's CHAIN = 19 is of the abstract turnstile.
(e) x86-TSO for lendlock.lean's program: its plain stores are the
queue's, under the chain lock (turnstile2_tso.lean's footprint), and
`blk`; the walk reads `tpri` and the heads only under the chain
they are written under; owed with (a). (f) The enrolment count's
no-wrap is an assumption (concurrency/INVARIANTS.md, "Priority is
lent"), not a bound. (g) Stale by this, outside the grain's files:
PLAN.md's and README.md's sentences that say nothing emitted carries
the walk (true again since G8r, 2026-11-15), and
scheduler/whole2.lean's header on sched_requeue's callers.
(G8a, larger model; taken, 2026-11-15; first landing e385171 and
19a5647, below: the lock words, the stacks and the chain locks
proved of the listing, the queue's lists and all that reads them
LEFT; cut 2026-11-15 as the first of what G8 left, its (a)) The invariants of
concurrency/lendlock.lean's listing, the program turnstile.c was
printed from from dbc22b7 to G8r (a model since): lend_walk2_inv.lean's
`Inv`
again over the 351 pcs with the lock's flag and its spin, by a table
of the text and the cases by name (model/Frame.lean, Clause.lean,
Trie.lean), with the two clauses that family has no need of (the
flag set while the record lends; the queue's lists against the
walk's `on` and `tpri`). First what the first family proved of the
FIFO and the emitted text has lost: mutual exclusion, the lock
order, a wake finds BLOCKED, waiters_flagged, every blocked thread
woken. Then the walk's: the hop bound, level_covers, pop_takes_best,
cover_whole, lent_queued, e1_unwaived. lendlock_sim.py's checks are
the clauses to start from. Land what is whole; say what is left.
G8a, FIRST LANDING (2026-11-15; e385171, and 19a5647 for the flag
under the chain). The first layer of the invariant
is a theorem of the emitted text; the queue's lists and everything
that reads them are still a simulator's, and are what is left.
What is proved of lendlock.lean's 351 instructions (concurrency/
lendlock_inv.lean, the statement; lendlock_step.lean, `inv_step`
and `inv_reach`; every reachable state, any number of CPUs, SC; no
sorry, no axiom, no warning): the part of lend_walk2_inv.lean's
`Inv` that reads the owner words, the stacks of held locks and the
chain locks' two words, at this program's pcs, and the flag under
the chain. 27 per-CPU clauses and `Chains`. From it: `mutual_exclusion` (no two threads have one
lock in hand, from the winning compare-and-swap, at 14 or at 31, to
the release's exchange at 235), `release_by_owner`,
`owner_on_stack` (an owner word names a thread only while the lock
is on that thread's stack or just won; the stack descends by
`below` through locks it owns), `chain_exclusive` (one holder to a
chain: the lock's own two sections, the block path, the walk's hop
before and after it moves), `two_chains` (two at most, one of them
the CPU's own lock's, held by the block path), `no_self_wait` (a
CPU that waits for a chain it holds is not served) and
`flag_under_chain` (the lock's flag reads 1 from the blocker's
second compare-and-swap, 31, to sched_block's release of the chain,
218: it was set at 30 under the lock's chain, and the one clear,
341, is a release's under the same chain; the half of
adaptive.lean's waiters_flagged that reads no queue). One clause is
not the family's: `hopNe`, a hop's chain is not the walker's own
lock's. The family has it from the order (`l2Above`); here the order
is owed, and the clause is proved from the tickets (`Chains.tkNot`
of the CPU against itself, at the hop's serve, 172).
The method, which is what the rest should reuse (HACKING.md, "A
hand-written structure, its table and its cases"): the clauses are
data (concurrency/lendlock_data.lean, written from lendlock_inv.
lean's text by concurrency/lendlock_regen.py, each datum proved to
be the definition it was read from); `okN` and `tbl` take 299 of
the 351 instructions by one `decide +kernel`; the other 52 are a
case each over the kernel's check of what the step carries. The
module builds in 14 s. A clause added to `CpuOK` is run on
executions by the same script (`lendlock_sim.py inv`: `60 n=4 inv`
and `60 n=4 deep inv`, 9 million steps each, pass) and then costs
the cases of the pcs where it comes into force or reads what is
written, which the script lists.
What is still only checked (lendlock_sim.py, as G8 left it): the
lock order (that the two chains ascend), the hop bound, a wake
finds BLOCKED, waiters_flagged past 218, the flag while the record
lends,
the counts, the queue's structure, quiet_lends, level_covers,
cover_whole, lent_queued, E1 of unwaived threads.
What is left, in the order it has to go, and why in that order.
(i) The queue's lists: turnstile2_inv.lean's `ListsOK` (the
witness `W` and what lags it) and its per-CPU clauses, at this
program's pcs: the block's enqueue (63 to 80), the pop (259 to
299), the two scans of the heads (95 to 107, 302 to 314) and the
move (189 to 212); 28 plain stores. EVERYTHING ELSE WAITS ON THIS,
which the grain's statement did not foresee: in lend_walk2.lean a
release finds the thread it pops by scanning the `on` words, so
`Popped`, `wkOn` and `sleepSt` need no queue there; here it reads
the head of a level's list, and that the thread at a head is
enrolled on the lock and asleep is the lists' invariant. And in
lend_walk2.lean a release always takes the chain lock; here it
returns by the fast path when the flag reads 0, so a walker's
candidate (`Cand`, `relWin`) stays one only if the flag is set
while a thread is enrolled (waiters_flagged), and the release's
clear of the flag (341) is justified by the queue's count. So lock
order, which needs `ownerPinned`, needs the lists too. It is not a
map of pcs onto turnstile2.lean's program: the walk's move is made
by a CPU that is itself linked and not yet asleep (`appended`), two
roles no CPU of that program has at once, so `ListsOK` is restated
with this program's roles and proved again. By turnstile2_fr.lean's
pattern (`ListsOK.congr`: the words and the roles) for the
instructions that write no word the lists read, which the table
here takes for nothing once the roles are a formula, and
turnstile2_w3.lean to
_w6l.lean's for the stores, a lemma a store. Several sessions:
that family's step theorem is eleven thousand lines. One way round
was considered and not tried, since it needs a lemma model/ does
not have: a view of this program's states as states of
turnstile2.lean's program with n + n agents, the walker's move
made by its second agent (recipe 12's shape), under which that
family's `Inv` would carry with no store argued again. model/
Sim.lean and Refine.lean relate systems of one size, and
turnstile2_inv.lean's `small` bounds its agents by NTHREADS; whoever
takes (i) should weigh a `Sim` across sizes against the restating.
(ii) On (i), the rest of the family's `Inv`: `asleepAbove`,
`sleepSt`, `stOn`, `woke` and `Popped` (wake_finds_blocked);
waiters_flagged of a sleeper after its chain is dropped, and the
flag while the record lends (the clause at 341 reads the count and
the record; `flagOuter`, in, is the flag up to 218); `Cand` with the fast path excluded, `ownerPinned`, and
lends-to-a-candidate with it (lend_walk2_cover.lean's pattern, the
two proved together); then `xAbove` and `l2Above`, which are
lock_order, the ascending half of two_chains and hop_bound. By
lend_walk2_step.lean's lemmas (`Cand.keep`, `ownerPinned.keep`,
`.own`, `Popped.keep`, `.wake`), the cases by this module's.
(iii) The walk's statements, each by its module of the family over
(ii): level_covers and pop_takes_best (lend_walk2_level, _hop,
_hopn), cover_whole (lend_walk2_cover, _count), lent_queued
(lend_walk2_lends), e1_unwaived (lend_walk2_warr, _warr_step,
_exact). level_covers and pop_takes_best read the lists directly
here (the scan of the heads against `tpri`:
turnstile2_export.lean's best_is_min and pop_best_rest, restated).
(iv) "Every blocked thread is woken". Not proved, and the first
family's form is false of this program: turnstile_fifo.lean's
wake_order (a sleeper at position p is taken within p + 1 pops of
its lock) fails for a queue by level, where a sleeper is overtaken
by every later arrival at a better level. The form to state, once
(i) stands: a sleeper at level q with p sleepers ahead of it in
its level is taken within p + 1 pops that find no sleeper at a
level better than q; and it leaves the lists in no other way but
the move, which puts it at the back of a level no worse. What it
assumes, to be said in the theorem: that the lock is released
again (adaptive_progress.lean's hypothesis), and nothing about
arrivals at better levels, which can starve it as they can a
RUNNABLE thread.
The gate, 2026-11-15, twice: `make` with no warning and every
"matches" line (and lendlock_data.lean matches lendlock_inv.lean);
test/diff PASS; test/boot PASS before the second push, and before
the first every check ok but "sleeper wakes on time", X12a's
intermittent failure on main, not this grain's (no emitted byte and
no C changed here).
(v) x86-TSO: nothing of this landing is carried. The words this
layer reads are written by read-modify-writes only (`owner`,
`below`, `current`, `lk_owner`, `lk_next` are not in lendlock.lean's
`plainWords`), but the program has plain stores, so
`ReachT_storeFree` does not apply; owed with G8's (e).
FOR THE OWNER, 2026-11-15, by the coordinating session: G8 put
lending into the emitted lock ahead of its proofs, which the
grain's brief allowed ("land what stands on its own") and should
not have without saying what it costs: turnstile.c was printed from
a program whose invariants were theorems and is now printed from
one whose invariants are a simulator's. To rule: keep it emitted
while G8a proves it, or print turnstile.c from the proved FIFO
again until G8a lands (lendlock.lean and its simulator staying as
the model). Recommended: the second.
RULED, 2026-11-15, 20:15 UTC: "Go back to the proved lock".
(G8r, smaller model; that ruling; taken, 2026-11-15) turnstile.c
printed again from the program it was printed from before dbc22b7,
whose invariants are
theorems, with everything of dbc22b7 that the emitted lock then no
longer uses taken back out of the kernel (lend.c's callers,
lend_changed's requeue, sched_enqueue_home's read of the lent
level, the boot exercise and its line in test/boot/run.sh) or left
inert and said so (the thread's four words, if taking them out
moves an offset a proof reads). concurrency/lendlock.lean, its
simulator and G8a's proofs stay on main as the model, built and
checked, emitting nothing; one line in turnstile_gen.lean, kept as
a comment, says how lending is switched on when G8a's theorems are
in. The documents say again what is emitted (concurrency/
INVARIANTS.md, threads/INVARIANTS.md, arch/x86_64/INVARIANTS.md's
trusted lines, README.md, HACKING.md).
DONE, 2026-11-15, 8eefbe5. What is emitted again, and from
what: concurrency/turnstile.c is printed by turnstile_gen.lean from
concurrency/turnstile.lean's program (68 instructions, `prog_eq`),
the FIFO, and `git diff dbc22b7~1 -- concurrency/turnstile.c` is
empty; so are turnstile.h, turnstile_prims.h, lend.c, lend.h,
lend_gen.lean, lend_prims.h, adaptive.h, thread.h, start.c,
sched.c and Guarantees.lean against dbc22b7~1. The theorems the
emitted text has again: of turnstile.lean's program,
turnstile_step.lean's chain_exclusive (mutual exclusion of the
chain lock), wake_finds_blocked, fifos, ownership and active_named,
under SC and x86-TSO (turnstile_tso.lean), turnstile_fifo.lean's
enrol_last, pop_head, wake_order and leaves_by_pop, and
turnstile_wakers.lean's wake_takes_one and queued_in_block; and,
the turnstile discharging adaptive.lean's abstract calls as before
dbc22b7, adaptive_step.lean's mutual_exclusion, wake_finds_blocked
and waiters_flagged (with their _tso forms) and adaptive_live.lean's
wake_coming (every enrolled thread is woken: a wake is coming while
it is enrolled; the bound, adaptive_bound.lean). The lock order:
the emitted block and wake hold one chain lock and take no other,
so the order is LOCKORDER's of the classes and the run-time check's,
as before dbc22b7; the two-chain order of the walk is lendlock's
and gone from the kernel with it.
Taken out: lend.c's callers (turnstile.c calls no lend_*; lend.c is
lend.lean's text with `struct turnstile *` again, nothing calls it,
as before G8), lend_changed's requeue (a no-op again), sched.c's
read of the lent level (sched_enqueue_home enters by t->epri, as it
did), the record on struct adaptive (inheritor, epri, ADAPTIVE_NONE;
it is the turnstile's two words again), the boot exercise in
arch/x86_64/boot/start.c and its line in test/boot/run.sh, and the
thread's four words (tsprev, tspri, ts_on, ts_enrols): they were in
the padding before line 1's _Alignas(128), no proof reads an offset
of struct thread there, so taking them out moves none, and nothing
is left inert. The documents are dbc22b7~1's on these points, with
a sentence each that lendlock.lean is a model emitting nothing
(concurrency/INVARIANTS.md, "Turnstile" and "Priority is lent";
README.md; HACKING.md's "What builds what"); arch/x86_64/
INVARIANTS.md's lending and turnstile glue lines are dbc22b7~1's.
What stays, built and checked, emitting nothing: lendlock.lean,
lendlock_sim.py, and G8a's lendlock_*.lean beside them, untouched
(lendlock_step.lean, which imports lendlock.lean, named in the
turnstile's lake build line in concurrency/Makefile; the roots in
lakefile.toml unchanged; G8a's lendlock_regen.py check kept in
`check`). The lock order G8a proved of the listing (two_chains,
chain_exclusive with the hops) is of the model, as are its
mutual_exclusion and flag_under_chain; concurrency/INVARIANTS.md
says so. turnstile_gen.lean's
comment says how lending is switched on again: dbc22b7's version of
that file (its import, ctx, and bestFn, changePriFn and walkFn),
with dbc22b7's thread.h, adaptive.h, lend_gen's type, lend_changed
and sched.c lines. The "matches" lines: the Makefiles echo 65
before and 65 after,
and `make` prints 66 both times with lendlock_regen.py's
"lendlock_data.lean matches lendlock_inv.lean" (a Lean data file
against its source, no emission: kept); "turnstile.c matches
lendlock.lean" is "turnstile.c matches turnstile.lean" again, and
lendlock.lean is checked against no emitted file. The gate:
`make` (no warning), test/boot/run.sh three times and
test/diff/run.sh, all PASS before the rebase; after it (G8a's
Makefile lines, v6b's C), concurrency's `make check`, `make
NOCHECK=1`, a boot and the differential test, PASS. Stale now and
not this grain's to edit: G8's (a) to
(g) above where they speak of the emitted lock (its (c) and (d)
are of code that is gone; its (b) and the join are owed only when
lending is emitted again), and lendlock.lean's header where it
speaks of the kernel's record and calls as dbc22b7 left them.
G1, G2 and G3 can run side by side with anything. (3) IN (G7,
2026-11-13, f8bfb95: scheduler/whole2_qf.lean, peers_bounded and
peers_fair of the joined system on paced schedules): what
root_live2 and root_fair2 say once a requeue can move a thread
between levels under them. Until (2) the composition is
argued by the lock and the frame and proved of runqueue2's test
only). One more grain makes
the Lean build faster without changing what is proved, beginning
with scheduler/loop_step.lean split into windows of pcs; it alone
edits that module, and its landing costs each session one rebuild of
the loop's dependents (in, 2026-11-11: twelve windows,
scheduler/loop_w1..12, 8:40 from clean where the one theorem took
19:44, 1:47 after an edit to one case; next, a report on where the
rest of the build's time goes, tools/).
A third wave the same evening, a session a row on the rows that
want a new invariant, the owner asking for certainty of timely
completion over thrift: B2, the tick and the reschedule interrupt in
the loop's model, then the root liveness guarantee and the fairness
lag (model/Pace.lean, scheduler/loop_irq*, root_live*, root_fair*; in
but for the lag, 2026-11-11. Step 1, scheduler/loop_irq.lean: the tick
as a discipline on the schedules of 7b's program, a clock per CPU in
the steps of the CPU it waits on and the choice that keeps a CPU at
its thread's work forced once the slice is up; `enter_bounded`, a CPU
is at its drain's exchange within SCHED_MAX n + TS + WORK n + 1
awaited steps from anywhere and TS + WORK n + 1 from its thread's
work, `enter_fair`, and `lax_runs_on`, no bound without the
discipline. The interrupt's arrival is usable by another module from
here on, in model/Pace.lean's form (`Pace`: a monitor beside the
program and a condition on its choices; `PRanked.bound` and
`fair_exit` are Progress.lean's theorems on the schedules it allows):
row C2's bound on the whole cross-call takes it for the IPI. Step 2,
scheduler/root_live.lean: `claim_bounded`, a run queue is not left
with a thread on it, its CPU claiming none, for more than 2 *
SCHED_MAX n + TS + WORK n + 1 awaited steps, with an online count of
at least 1 as the discipline's second clause; `claim_from_work`,
`claim_fair`, `claimed_running`, `pick_best`;
scheduler/INVARIANTS.md's "Liveness" is reworded to it. Step 3,
scheduler/root_fair.lean: starvation freedom among peers, `fifo_step`,
a pop takes a FIFO's head and an enqueue adds at its tail, and
`peers_bounded`, a thread with p threads ahead and nothing outranking
its level is taken within (p + 2) * (LIVE_MAX n TS + 1) awaited
steps. The reschedule interrupt, scheduler/loop_ipi.lean: a CPU with
a thread on its wake list is at its drain within SCHED_MAX n + IPI +
WORK n + 1 awaited steps, `listed_enter_bounded`. The lag bound is not
in; the owner has decided it (2026-11-12: restricted to threads that
use their slices, grain F.1 under B2's row): it is false as written of a
thread that yields early. The proof backlog has each of these at
length); M1, the lag theorem past a
switch, the loop under x86-TSO, the sleep queue's block across the
switch (a model module, scheduler/loop_tso*; in, 2026-11-11:
model/Switch.lean, a machine whose store buffer stays with its CPU
across a switch and holds the switch's save, with `switch_view`,
`no_stale_load` and `pending_save`; scheduler/loop_tso.lean, the
loop's real program on it, `loop_tso` and whole_thm's theorems of the
drained view, `resume_saved`, and the block across the switch as
`pending_running` and `blocked_saved`; "Memory model" has the
decision and the proof backlog what is owed: the sleep queue's wait
composed with the loop under it (7e's bounds under x86-TSO are in,
2026-11-12, scheduler/whole2_live_tso.lean); model/Switch.lean
since says how the lagging state moves, `StepsBy`, at the cost of a
rebuild of loop_tso; its port to the second run-queue family is in,
2026-11-12, scheduler/loop_tso2.lean: every theorem of loop_tso.lean
over whole2.lean's program, the switch at pc 182, with the stable
set unchanged, since no plain load in a window is of a new word;
usable now by S4,
whose FPU switch composes with the loop's at pc 170 of
scheduler/whole.lean's program, 182 of whole2.lean's); M2b, the cross-call and
the wake list under x86-TSO with the two levels of a CPU sharing one
store buffer, and the unchecked line about an interrupt draining it
retired or stated exactly (concurrency/xcall_tso_irq*,
scheduler/wakelist_tso_irq*); V1, the map's permissions through the
space program's test, then copy-on-write (vm/space* and vm/tlb*, which
it alone may edit, and the frame allocator); P1, the wakers'
discipline as a theorem, so the thread lifetime theorem assumes
nothing of proved code (threads/thread_wakers*); P2, process
invariants with proc's bookkeeping emitted (proc/); S1b, the bodies of
the primitives above the raw user copies (in, 2026-11-11:
syscall/ucopy.lean -> ucopy.c, the ten bodies that call a copy, each
inside the range its arguments name; syscall/ucopy_sites.lean, a
dispatcher's site through its body to the REP MOVSB;
arch/x86_64/hal/sigframe.lean -> sigframe.c, the signal frame's
placement and copy; user/t_fault.c, a bad pointer at each kind of
site against the reference kernel; no trusted C calls a copy now,
and the proof backlog has the count and what is still read); S2,
taken by the same session (in, 2026-11-12, one batch: select,
pselect6 and ppoll in syscall/dispatch.lean, eighteen new sites
appended so no pc moved, the dispatcher now 1023 instructions and
seventy-six sites; writev's and readv's vector outside the user half
is EFAULT and a count over the bound EINVAL, poll's likewise; the
primitives in files/calls.c share poll's wait and its restart
deadline; user/t_poll.c and t_fault.c have the new lines. The
rebuild it costs every session: syscall.dispatch about three
minutes here, with dispatch_copy, ucopy_sites and the two
generators under half a minute more; nothing else imports it; and
the HAL's side: uaccess_fixup and the two copy wrappers emitted,
hal/uaccess_fixup.lean and hal/uaccess_wrap.lean, the copy out's
retry a loop bounded by UACCESS_COW_TRIES and joined to vm's
`writable_kept` (hal/uaccess_retry.lean), and the interrupt entry
emitted, hal/entry.lean -> entry.S, with a landed fault's resumption
proved).
S1b's row, Owed, in order (grains; each is one session's; 1, 2 and 3
can run side by side, 4 follows 3, 5 stands alone):
(1) (done, 2026-11-12, 451f8f1) The execve difference, by experiment;
the smaller model can do it. user/t_fault.c leaves one line out of
the comparison (the
comment above "execve argument kernel"): argv = { edge - 3, 0 },
three bytes with no NUL before a page with no access. Put the line
back (`try_exec((long)"/bin/hello", (long)av, 0)` with `char *av[] =
{ edge - 3, 0 }`), run `test/diff/run.sh build/kernel.bin t_fault`,
and read both kernels' lines. Linux's fs/exec.c takes the string's
length with strnlen_user and should answer EFAULT (child status 14)
as this kernel does; if the two agree the line stays in and the
"not compared" comment and this backlog's sentence go. If they
differ, say in the commit what each printed; the string is read by
syscall/ucopy.lean's `copy_in_str` (a byte a copy, stopping at the
NUL: `copies_within` says no byte past the range is asked for), so
a wrong answer here would be in proc/exec.c's pack_str or in
proc/exec_stack.lean (row P1's), not in the copy. The check: the
differential test PASS with the line compared.
DONE 2026-11-12, 451f8f1: the difference was the test's twice over.
Linux entered the image because the line before, clock_gettime across
the edge, faults after writing tv_sec, NULs among it, into the last
eight bytes (this kernel writes them too), so `edge - 3` was a
terminated string; and this kernel's EFAULT came from the NULL envp,
not the argument. The line now fills the page again and passes an
empty environment, and both kernels print 14. What the experiment
found that is this kernel's: a NULL argv or envp is EFAULT here and
an empty vector on Linux (for a NULL argv it also supplies an empty
argv[0], so argc is 1); the dispatcher's `vecLoop` reads the word at
0 and faults. Mending it is a test of the vector pointer around each
loop in syscall/dispatch.lean's `execve`, which inserts instructions
and moves every later pc of the 1023 (the site numbers, the windows,
dispatch_copy and ucopy_sites), and Expr has no conditional to make
it in place; left owed as its own grain, not compared. And a string
of more than EXEC_STR_MAX bytes is E2BIG here, EFAULT or accepted
there, which is the bound's own choice (syscall/syscall.h).
(2) (done, 2026-11-12, 10cc8b8) hal/trap.c's intr_dispatch emitted;
imitate arch/x86_64/hal/uaccess_fixup.lean and its generator (a
short body
of calls, `calls_eq`, a per-pc invariant). The statement that
matters: on the path with no registered handler, a vector below
FIRST_EXTERNAL and a frame of ring 0, the only call that may write
the frame is `uaccess_fixup(f)`, made only when the vector is
VECTOR_PF, and every other such fault reaches the panic. That
discharges the hypothesis `hd` of hal/entry.lean's `fault_lands`
(arch/x86_64/INVARIANTS.md, "hal/entry.S", "Read"). trap_frame_print
and the name table stay trusted C behind prims. The check: `make`
with the new "trap.c matches trap.lean" line, boot and differential
tests. The smaller model can do it.
DONE 2026-11-12, 10cc8b8: hal/trap.lean (a Lang program of 27
instructions, a per-pc invariant) prints trap.c by trap_gen.lean; the
three calls handed the frame writable (fn(f), user_fault(f),
uaccess_fixup(f)) record themselves in a ghost `w`, and panic is a
call whose body never exits. Proved: `writer_calls` (each writer only
on its own path, uaccess_fixup only with no handler, from ring 0, at
VECTOR_PF), `dispatch_post` (exactly one writer a round, or none for
an external vector), `kernel_fault` (with no handler, an exception
from ring 0 returns only as a page fault uaccess_fixup landed, that
call its one writer) and `panic_held`/`panic_stays` (every other one
is held at the panic). With uaccess_fixup.lean's one frame write
(`f->rip = land`, the table's landing by `walk_is_fixup`) that is
fault_lands' `hd`, joined in prose (arch/x86_64/INVARIANTS.md,
"hal/trap.c"), not by a Lean theorem over entry.lean's `Env`. Read:
the texts `f->cs & 3`, `f->vector` and `intr_handlers[vec]`, that no
other call is handed the frame to write, that panic does not return.
hal/trap_glue.c (hal/trap_prims.h) is the trusted remainder: the
names, trap_frame_print, the table and intr_register, with its line.
The docstrings of hal/entry.lean, uaccess.lean and uaccess_fixup.lean
and README.md still call trap.c trusted; outside this grain's files,
left for whoever next edits them. Gate and differential test PASS.
(3) The join of the dispatcher's sites through the wrapper: today
syscall/ucopy_sites.lean's `SafeIn`/`SafeOut` speak of one raw copy
at a body's call of uaccess_copy_in/out. State there, for a copy
out, that the wrapper (hal/uaccess_wrap.lean) makes between one and
UACCESS_COW_TRIES + 1 raw copies of the same three arguments
(`args_kept`, `raw_calls_bounded`), each of which `SafeOut` covers,
and that the value returned is the last one's (`result_is_last`).
Proof-only, no C; imitate `prim_copy_out`. The check: `lake build
syscall.ucopy_sites` with no sorry and the axioms guard. The smaller
model can do it.
DONE 2026-11-12, 3eba4c9: syscall/ucopy_sites.lean, `wrap_copy_out`:
with prim_copy_out's hypotheses and the wrapper in any reachable
state, the range facts; the wrapper writes none of dst, src, n and
hands them to the raw call (`args_kept`, `calls_eq`); at the raw call
the try is number `calls + 1` <= UACCESS_COW_TRIES + 1 and `SafeOut`
of the site's range covers it, whatever memory it starts from; at
the return between one and UACCESS_COW_TRIES + 1 tries
(`raw_calls_between`: the lower bound is new, from `WrapInv`, the
wrapper's InvCpu with the loop's exit added, proved in ucopy_sites
so uaccess_wrap.lean is untouched); the result written only by the
raw calls (`result_is_last`). Read, not proved: that the body's
`uaccess_copy_out(u, buf, len)` enters the wrapper with dst = u,
src = buf, n = len (the model's locals start at 0 and are never
written, so no Lean theorem can tie them; docstring, "What is read").
(4) After (3): what a retried copy out leaves in memory. Each raw
copy writes a prefix of the same bytes from the same kernel buffer
(hal/uaccess.lean, `copy_returns`: `copied m0 src dst (n - rax)`),
so after any number of them the range holds a prefix of the buffer
at least as long as the last copy's, and memory outside it is
untouched (`copy_safe`). State it over a list of runs in
hal/uaccess_retry.lean. Needs care with `copied`'s definition under
overlap of successive prefixes; I judge it within the smaller model
with hal/uaccess.lean's `Mid` lemmas open beside it.
(5) The larger model's, and not urgent: hal/uaccess_retry.lean's
hypothesis `hhw` (the processor faults a kernel write to a user
address only where its entry was not writable at some moment)
needs vm/cow.lean's entries tied to vm/tlb.lean's machine and to
the lock's real bodies, which is row V1's refinement and a design
question (where the address-to-entry walk lives), not an imitation.
and, taken by row M1 while its own steps wait on
the run queue's change, the callouts emitted from Lean (time/callout*;
proved of the model under sequential consistency, 2026-11-12: the
program, 136 instructions, the core lock inlined, time/callout.lean;
its invariant, time/callout_inv.lean, proved at every instruction
(time/callout_loc.lean the 112 that write no memory, callout_st.lean
and callout_ls.lean the fourteen stores, callout_rmw.lean the ten
locked instructions) and so in every reachable state, `inv_reach`,
time/callout_thm.lean, with what callers read: a function runs only
past its deadline on a callout disarmed and off every list, under
its CPU's lock, `fn_due`; no two CPUs run one, `fn_alone`; a list is
sorted, without repetition, of armed callouts, `listed`; cancel is
synchronous, `cancel_sync`; the set's panic is dead, `set_unarmed`;
time/callout_sim.py checks the same invariant on executions; and
under x86-TSO by the lag theorem, time/callout_tso.lean,
`callout_tso`: the drained view is SC-reachable, the windows being
the tick's count and the walks of a list under its lock with the
walker's own stores pending, whose loads no other CPU's store
touches, by the lock (`write_apart`); the tick stub's unlocked peek
is a read of any value in the model and so no load there (the
coordinator's ruling is that B1b's lemma for such a read, when it
lands, is read against it); and callout.c is emitted from it,
2026-11-12 (time/callout_gen.lean: callout_set, callout_cancel and
callout_run_due; time/callout_glue.c is the trusted remainder, the
stub's unlocked question, the timer thread and sleep_ticks, with its
line in arch/x86_64/INVARIANTS.md; the model's set now masks before
it reads its CPU, as the C always did). OWED: the count (every
arming ends once: it wants ghost counters), tick.c's bookkeeping,
and the bound on lateness, which is 7e's kind (time/INVARIANTS.md,
"late by a bounded amount"). M1's session stopped 2026-11-12 at
d94e234 with everything pushed; its steps 1, 2 and 4 are in, and the
walker (M3), the region count, the callouts' swap and the handoff's
mend with them.
F1b's row, Owed, in order (grains; each is one session's; g1 to g4
can run side by side, g5 follows g4, g6 to g9 are each alone):
(g1, smaller model, by imitation; alone; done, 2026-11-13, 95870ef) A directory's SEEK_CUR
through the proved arithmetic. files/vfs.c, dir_lseek: replace
`f->pos += off; return f->pos;` by `np = seek_pos(f->pos, off)`,
EINVAL when it answers UINT64_MAX, else store and return np, as
regfile_lseek does twenty lines above it. No Lean changes
(files/pack.lean's seekPos_tr is the theorem). Then strike "a
directory's SEEK_CUR is unchecked still" here and "dir_lseek's
SEEK_CUR is an unchecked sum still" in files/INVARIANTS.md. Check:
`make`, the boot test, the differential test (user/t_file.c's lseek
lines agree; if a line differs, the reference kernel allows what
this refuses: put the old line back and say so here).
(g2, smaller model, by imitation; alone; done, 2026-11-12, 6265568) getcwd's clamp emitted.
files/calls.c, sys_getcwd: `if (n > SCRATCH_LEN) n = SCRATCH_LEN`
becomes `n = clamp_len(n, SCRATCH_LEN)`, a sixth function of
files/pack.lean beside span_len (statement, a Tr.wp triple saying
the answer is at most both arguments and is n when n is at most the
bound, a Fn in pack_gen.lean, a prototype in pack_prims.h). Imitate
spanLenS and spanLen_tr line for line. Check: `make` with "pack.c
matches pack.lean" and no warning, boot, differential.
(g3, smaller model, by imitation; alone; done, 2026-11-13, 84df4d9) The initramfs's entry by
index. files/initramfs.c, ifs_readdir, walks `d->children` to the
(i - 2)th child: emit it as `ifs_child_at(dir, i)` in files/ifs.lean
(a second statement; the model words ichild and inext are there),
with a triple or a run that says: over Sib g (g "ichild" dir) L the
answer is L[i - 2] or NULL. Imitate files/mtab.lean's coveringS,
search_exec and covering_tr (a list walked by induction on the
list), not ifs_run. A Fn in ifs_gen.lean, a prototype in
ifs_prims.h; ifs_readdir calls it and keeps the copy into the
kdirent. Check: `make` with "ifs.c matches ifs.lean", boot,
differential (user/t_file.c's directory listings).
DONE 2026-11-13, 84df4d9: files/ifs.lean's childAtS (`w` from
ichild, `k` from 2, `while (k < i && w != NULL)` one inext a round)
and `child_at_tr`: over Sib g (g "ichild" dir) L it ends with memory
as it was and `w = L[i - 2]?.getD 0`, in at most 4 * |L| + 3
instructions (`child_exec`, by induction on L). ifs_readdir calls
ifs_child_at and keeps "." and ".." and the copy. Gate and
differential PASS. README.md's ifs.lean line still names only
ifs_find; outside this grain's files, left for whoever next edits it.
(g4, smaller model, by imitation; alone; done, 2026-11-12, 69a5e5a) The mount table as
vfs_mount links it. files/mtab.lean: a third statement, mount_link
(`m->next = mounts; mounts = m`, two stores), and a triple: from
Chain g (g "mounts" 0) L, m not 0 and not in L, the memory after has
Chain (m :: L). files/vfs.c's vfs_mount calls it where it has the
two assignments. Imitate rootedS and rooted_tr (Tr.wp, no loop);
Chain's frame under a store to mnext at a record outside the list is
one induction, as chain_congr in files/walk_inv.lean. Check: `make`
with "mtab.c matches mtab.lean", boot, differential.
(g5, smaller model, by reading then imitation; after g4; done, 2026-11-13, 15c4a83) The boot
table is the one record. With g4's triple, state in
files/mtab_boot.lean that one mount_link from the empty table
(mounts NULL) leaves Chain [M], and say in files/INVARIANTS.md, under
"The mount table's readers", which of boot_one's hypotheses that
discharges and which stay read in the C (mcov M = 0: mount_make with
at NULL, files/vnode.lean's mountS; every vnode's mnt is M:
files/initramfs.c's node_new). No new C. Check: `make -C files
check`.
(g6, larger model: a new naming function and new arms of the pc
table) The walk to the parent. vfs_lookup_parent has no caller today
and stays (the owner, 2026-11-12: a writable filesystem is in the
MVP, and create, remove and rename are its callers); want_last = 0
is the one hypothesis of walk_arrives that excludes code in the
tree. Extend files/naming.lean with the parent's walk (the directory
and the last component's name; the reference kernel's
filename_parentat is the rule) and files/walk_regen.py's table at
the three arms of K80 where want_last is read; path_component's
theorem (files/path_run.lean, compSpec) already has the want_last = 0
arms. Check: a build with no sorry, and differential cases in
user/t_file.c once a call that uses it exists.
(g7, larger model: the count invariant's roles at new pcs; done,
2026-11-15, by c22, whose paragraph has what landed)
vfs_lookup and vfs_lookup_root's references. An operation of
files/vnode.lean's test in their shape (the root from the context,
the start or the working directory, the walk, the root put), then
files/vnode_regen.py and the five windows rebuilt (HACKING, "Build
times": hours). What it buys: walk_result's "exactly its result, or
nothing" for the two callers every system call's path goes through.
(g8, larger model) The counts and the arrival of one program:
files/vcount_c.lean's program with the readers', the mount readers'
and the lookup's bodies as files/walk.lean has them, and the two
theorems of it. And the arrival under x86-TSO (the walk stores only
to its own walk state and to counts; files/fd_tso.lean is the form).
(g9, shaped by the owner 2026-11-13, see DECIDED below; smaller-model
grains per call family) files/calls.c. Its calls are glue over
proved pieces; a wrong
line is a wrong errno or a reference not put. The references are
the count theorems' subject and calls.c is outside their programs.
Two ways: each call's shape as an operation of the fd and vnode
tests (precise, a rebuild of hours per call family), or calls.c
rewritten so each call is one of the shapes already in those tests
(get, use, put) through emitted wrappers. Recommended: the second,
one call family a grain, starting with read, write and getdents64.
poll's and select's bodies last, through the coordinating session
(S1b owns their user-copy sites).
DECIDED by the owner, 2026-11-13: the second, the rewrite into get,
use, put through emitted wrappers. The shape is the sixth operation
of files/fd.lean's test (`f = fd_lookup(fdt, fd)`, then nothing that
touches a count, then the one put). Grains, cut by the coordinating
session (c1 alone: it sets the form the rest imitate; the rest are
cut when c1's form is in):
(c1, smaller model; done, 2026-11-13) read, write and getdents64, calls.c's first
section: one shape, three instances (the mode check and its errno,
the call that uses the file). A Lean program for the shape, emitted
as C in place of the three hand-written bodies; calls.c's `get`,
`readable`, `writable`, `pos_lock` and `pos_unlock` stay as they are
or become named primitives with their contracts in a _prims.h, as
files/rw_prims.h is the form. Theorems, of each instance: the result
(EBADF with no file or the wrong mode, ENOTDIR for getdents64 on a
file with no readdir, else what the use returned); the reference
(every run that got a file puts it exactly once, and makes no other
call that touches a count); the position lock (held across the use
of a positioned file and released on every path). Preferred form of
the reference theorem: the call's steps are the steps of fd.lean's
sixth operation or stutters over words its invariant does not read,
so `Inv` carries; if that link needs invention, prove the balance
on the program's own runs and say what the link lacks. Check: no
emitted byte of another module changes, test/diff's t_file agrees.
DONE, 2026-11-13, at 0761e01: files/fdcall.lean (one shape, three
`Inst`s; shape_tr proves result, reference and lock for every Inst
at once; calls_eq the call texts), emitted as files/fdcall.c;
calls.c's helpers stay, exported as the primitives of
files/fdcall_prims.h. The reference theorem is in the fallback form,
the balance on the program's own runs: the preferred link needs a
test with this shape as an operation and a forward simulation of
fd.lean's progA (Refine's simOK does not fit), and that the checks,
lock and use write no word Inv reads holds only by contract; the
module's header lists it. A new instance: one Inst, one fnOf, one
line at shape_tr, one conjunct in calls_eq.
The families after c1, cut by the coordinating session 2026-11-13
(each one session's, smaller model, by imitation of files/fdcall.lean
and its header's "Adding an instance"; they run side by side, each in
its own module but c2, and share files/calls.c, lakefile.toml, the
Makefiles, files/INVARIANTS.md and HACKING.md's table: pull with
rebase and keep both sides' lines; the helpers of calls.c a grain
needs become primitives with contracts in its own _prims.h; the
reference theorem in c1's form, the balance on the program's own
runs; the dispatcher's names and signatures do not change and no
emitted byte of another module moves; check: the gate, t_file
agrees):
(c2; done, 2026-11-13) In files/fdcall.lean: sys_lseek as one more `Inst` (the check
that the file has an lseek, ESPIPE, the operation under the position
lock); and a second shape with no check and no lock (get, use, put),
proved once as `shape_tr` is, with sys_fstat (the use: calls.c's
stat_of of the file and its vnode) and sys_ioctl (the use: the
file's ioctl, or ENOTTY) as its instances.
DONE, 2026-11-13, at c0ec139: lseekI, a fourth Inst; shape2 with
shape2_tr and shape2_calls, fstatI and ioctlI its instances; the
primitives file_has_lseek, file_lseek, file_stat (stat_of stays in
calls.c) and file_ioctl in fdcall_prims.h. Emitted as the hand-written
C was, path for path. Finding, not fixed: an O_PATH descriptor gets
ESPIPE from lseek and ENOTTY from ioctl (path_ops has neither
operation), where Linux answers EBADF for both (fdget and fdget_pos
refuse FMODE_PATH); fstat on O_PATH is right as it is. The fix is a
check of O_PATH in the get those two calls use, owed to whoever owns
the decision.
(c3; done, 2026-11-13) A new files/fdtab.lean, emitted as files/fdtab.c: sys_close,
sys_dup, sys_dup2 and sys_dup3. close and dup3 call the table and
hold no reference; dup2 with oldfd = newfd is get, put; dup is get,
then install, and the reference got is the slot's on success and is
put on failure: exactly one of the two on every run.
DONE, 2026-11-13, at b6cfc20: files/fdtab.lean, one statement and one
triple by Tr.wp per call (close_tr, dup_tr, dup2_tr, dup3_tr; calls_eq
the call texts), emitted as files/fdtab.c; calls.c's files() stays,
exported as fd_table (files/fdtab_prims.h). The results are the
hand-written C's errno for errno; dup's file is the slot's or put,
exactly one (handed + puts = gets). dup3's `flags & ~O_CLOEXEC` is
printed as `flags != 0 && flags != O_CLOEXEC` (dup3_mask proves them
the same on 64 bits), IS_ERR(r) as `ERR_FIRST - 1 < r`. The
reference theorem is c1's fallback form; the link is c10's. Nothing
in the hand-written C was found wrong.
(c4, after c3: the same lines of calls.c; done, 2026-11-13) sys_fcntl in a new
files/fcntl.lean: its six requests, F_DUPFD and F_DUPFD_CLOEXEC as
c3's dup, F_GETFD and F_SETFD the table's calls, F_GETFL and F_SETFL
get, use, put with the flags' read and masked store as primitives;
EINVAL for any other.
DONE, 2026-11-13, at 475839d: files/fcntl.lean, one statement (the
switch as an `if` chain, case for case) and one triple by Tr.wp
(fcntl_tr: the result on each arm; a file got only by the dups,
F_GETFL and F_SETFL, and it is the slot's or put, exactly one,
handed + puts = gets; F_SETFL's store once, to that file; calls_eq),
emitted as files/fcntl.c. The flags' read and masked store stay in
calls.c as file_status_flags and file_set_status_flags
(files/fcntl_prims.h; the store still one atomic release store);
fd_table, fd_lookup and fd_install are c3's. No put was missing. The
reference theorem is c1's fallback form; the link is c10's. Seen,
emitted as they were, against Linux 6.12: Linux looks the descriptor
up before the request, so an unknown request on a bad descriptor is
EBADF there and EINVAL here; on an O_PATH file Linux refuses F_SETFL
and unknown requests with EBADF (check_fcntl_cmd), where F_SETFL
succeeds here; F_DUPFD with a minimum at or above FD_MAX is EINVAL
there and EMFILE (fd_install's) here. And files/fdcall_prims.h's
"f->flags is written once" is stale since F_SETFL stores it; the bit
the position lock reads (FILE_STREAM) is kept by that store, so its
use stands.
(c5; done, 2026-11-13) A new files/vncall.lean, emitted as files/vncall.c: the
vnode's get, use, put, one shape, with sys_stat, sys_faccessat and
sys_readlinkat as instances: calls.c's `resolve` is the get (a
primitive here, answering a vnode with a reference or an error),
the use reads the vnode, and vnode_put is the one drop. faccessat's
check of its mode comes before the get. Theorems as c1's: the
result, and a run that got a vnode puts it exactly once.
DONE, 2026-11-13, at 3d1861a: files/vncall.lean (one shape with an
optional check before the get, three `Inst`s; shape_tr proves result
and reference for every Inst at once; calls_eq the call texts),
emitted as files/vncall.c; resolve and stat_of stay in calls.c behind
files/vncall_prims.h's vn_resolve (NULL is the C's IS_ERR: resolve
answers 0 only with a vnode) and vn_stat. Paths and errnos are the
hand-written C's; no put was missing. The reference theorem is the
balance on the program's own runs; the link to vnode.lean's invariant
is owed (c10's kind). Seen, emitted as they were, against Linux 6.12
as root: faccessat X_OK on a directory with no execute bit is EACCES
here and 0 there (directories' DAC overridable); EROFS for W_OK spares
only a character device here, Linux every type but a regular file, a
directory and a link (sb_permission). Neither is reachable from
today's archive, as far as seen.
(c6; done, 2026-11-13) A new files/cwdcall.lean, emitted as files/cwdcall.c: sys_getcwd
(the context's cwd got with a reference, vfs_path_of the use, the
one put; the clamp is files/mtab.lean's clamp_len, already emitted)
and sys_chdir (the lookup's vnode is handed to the context, which
takes over the reference, or is put when it is not a directory:
exactly one of the two).
DONE, 2026-11-13, at 881740c: files/cwdcall.lean (getcwd_tr,
chdir_tr by Tr.wp, ghost counts gets/puts/hands, calls_eq), emitted
as cwdcall.c, errno for errno and path for path, *len included; the
helpers are cwdcall_prims.h's cwd_fs, cwd_scratch, cwd_path,
cwd_is_dir (calls.c). The clamp is pack.lean's clamp_len. No finding
in the hand-written C. Owed: the link to fscontext.lean's and
vnode.lean's invariants (c10).
(c7, alone, with care; done, 2026-11-13) sys_openat in a new files/opencall.lean: the
vnode from `resolve` is put exactly once on every path, the four
refusals and the open's failure among them, and the file opened is
the slot's on success and put when the install fails.
Findings in the hand-written body, emitted as they are (no put was
missing; a session's scratch harness ran the old and the emitted body
on stubbed primitives, every answer and flag combination, and they
agree in result and call order): (1) EROFS for any ENOENT with
O_CREAT, so open("/no/such/x", O_CREAT) and an empty path with
O_CREAT give EROFS where Linux gives ENOENT (Linux's EROFS is for a
missing last component whose parent exists). (2) O_TRUNC with
O_RDONLY: Linux adds MAY_WRITE for O_TRUNC (build_open_flags), so on
a read-only filesystem a regular file gives EROFS and a directory
EISDIR; ours refuses only with FILE_WRITE in the access mode and
opens both. Neither shows in test/diff, whose reference root is a
writable initramfs.
DONE, 2026-11-13, at 221fdea: files/opencall.lean, one statement and
one triple by Tr.wp (open_tr: the result on each path; the vnode got
is put exactly once, that vnode; the file got only when the open
succeeded, and the slot's or put, exactly one, slot + puts = gets;
calls_eq), emitted as files/opencall.c. The table and the resolve are
fdtab's fd_table and vncall's vn_resolve (NULL for resolve's IS_ERR);
the four flag tests are opencall_prims.h's, each its exact C
expression. Owed: the link to fd.lean's and vnode.lean's count
equations (c10).
(c8, with care; done, 2026-11-13) sys_pipe2 in a new files/pipe2call.lean: of the two
files made, each is a slot's or is put, exactly once, on each of
the three ways out; the first slot is closed again when the second
install fails.
DONE, 2026-11-13, at 7305dbf: files/pipe2call.lean (one program over
answer words; shape_tr proves, by one Tr.wp, the result on each of
the six ways out, EPERM and EINVAL before anything is made among
them, and that each file made is a slot's at the end or its
reference dropped, by a put or the undo's fd_close, exactly once on
every run; calls_eq the call texts), emitted as files/pipe2call.c;
the table is c3's fd_table (fdtab_prims.h, reused); calls.c keeps
the flag test and the scratch store behind files/pipe2call_prims.h's
pipe2_flags_ok and pipe2_store_fds. Paths and errnos are the
hand-written C's; no put was missing. The links to fd.lean's and
pipe.lean's invariants are owed (c10's kind). Seen, emitted as they
were: (1) the undo closes slot `a` by number, and the table is the
group's: another thread may close `a` and install a file there
between the two installs, and the undo then closes that file (rd's
reference is still dropped once, by the other close); Linux reserves
both descriptors before installing either and never undoes. (2) Not
calls.c's: the dispatcher copies the two descriptors out after
sys_pipe2 returns 0 (syscall/dispatch.lean, outOnly) and answers
EFAULT on a fault with both descriptors left installed; Linux copies
before installing and leaves none. (3) Linux accepts O_DIRECT (packet
mode) and, with watch queues, O_NOTIFICATION_PIPE; here both are
EINVAL.
(c9, after c5; done, 2026-11-13) calls.c's start_dir and resolve themselves, the gets
c5 takes as a primitive: the file got is put once, the vnode handed
out or put once.
DONE, 2026-11-13, at 8d7cfc6: files/resolve.lean (two programs, one
triple by Tr.wp each: start_dir_tr, resolve_tr; calls_eq the call
texts), emitted as files/resolve.c with calls.c's names, signatures
and paths; vn_resolve and the hand-written callers call it unchanged.
`*start = v` and `*out = start` are call texts whose model bodies set
the local the pointer receives, as vnode.lean prints `*out = cur`;
resolve's proof runs start_dir's text inlined, so its `r == 0` for
the C's IS_ERR is a theorem. Primitives in files/resolve_prims.h:
fd_file (fdcall_prims.h's) and cwd_is_dir (c6's) reused, the path
buffer's tests and vfs_lookup named. The reference theorems are the
balance on the program's own runs; the links are c10's, vfs_lookup's
own references g7's and g8's. No put was missing. Seen, emitted as
they were, against Linux 6.12: (1) fstatat(AT_FDCWD, "",
AT_EMPTY_PATH) names the cwd there, ENOENT here (start is NULL);
(2) an empty path with AT_EMPTY_PATH on a dirfd that is not a
directory, or has no vnode (a pipe), names that file there, ENOTDIR
here; (3) an absolute path ignores dirfd there, here a bad dirfd is
EBADF and a non-directory ENOTDIR; (4) an empty path without
AT_EMPTY_PATH is ENOENT there before dirfd is looked at, EBADF or
ENOTDIR here for a bad dirfd. musl's fstat uses SYS_fstat, so (2) is
not reached from it; the rest are reachable from the at-calls.
(c11 and c12, cut by the coordinating session 2026-11-13 from what
c2, c4, c5 and c7 saw and emitted as it was; told to the owner, who
ruled "match Linux" for NT; smaller model; side by side, in disjoint
modules; each difference first as a line of user/t_file.c that
test/diff shows failing against the reference kernel, then the
program's text changed in its Lean module, the theorems proved of
the new text, the line passing, and the difference taken off or
never put on syscall/ABI.md's list. The reference kernel is the
judge: where it does not behave as the finder wrote, say so and
leave the call as it is.)
(c11; done, 2026-11-13) Descriptors, files/fdcall.lean and files/fcntl.lean. On an
O_PATH descriptor lseek and ioctl are EBADF (ESPIPE and ENOTTY
here), as are fcntl's F_SETFL (which succeeds here) and an unknown
request; fcntl looks the descriptor up before the request, so an
unknown request on a bad descriptor is EBADF (EINVAL here); F_DUPFD
with a minimum at or above FD_MAX is EINVAL (EMFILE here). Check
getdents64 and fstat on an O_PATH descriptor against the reference
kernel while there. And files/fdcall_prims.h's "f->flags is written
once" is stale since F_SETFL: correct the contract.
DONE, 2026-11-13: user/t_file.c's c11 block (O_PATH lseek, ioctl,
getdents64, fstat; fcntl on O_PATH and on a closed descriptor;
F_DUPFD's minimum) agrees with the reference kernel (t_file, 179
lines, with c12's).
Matches now: lseek and getdents64 on O_PATH are EBADF (14c0f94; the
first shape asks file_is_path(f) after the get, as fdget_pos; one
commit, the shape is shared; getdents64 gave ENOTDIR, not on the
list, found by the case); ioctl on O_PATH is EBADF (3695042; Inst2's
pathOk, fstat takes O_PATH as fdget_raw and the reference kernel
agrees); fcntl gets the file before the request, an unknown request
on a closed descriptor EBADF (af334b6); fcntl on an O_PATH file
refuses all but the dups, F_GETFD, F_SETFD and F_GETFL with EBADF
(438cae3). Not as noted: F_DUPFD at or above FD_MAX was already
EINVAL here (fd_install), and both kernels agree at 1<<20 and 5000;
what differed was Linux cutting the minimum to 32 bits (2^32+41 is
41), matched (e22ee09). Owed, outside c11's files: a minimum from
128 to 1023 is a descriptor on Linux (RLIMIT_NOFILE, which
prlimit64 reports as 1024) and EINVAL here (FD_MAX, 128); files/fd.h
says RLIMIT_NOFILE reports FD_MAX, which proc/sys.c does not. The
contract corrected: FILE_STREAM is kept by every store to f->flags
(fdcall_prims.h, files/INVARIANTS.md, efca517). Seen, not fixed:
Linux's fcntl takes fd and cmd as unsigned int, so their high bits
are ignored there and not here.
(c12; done, 2026-11-13) Paths, files/vncall.lean and files/opencall.lean. faccessat:
X_OK on a directory with no execute bit is 0 as root (EACCES here);
EROFS for W_OK spares every type but a regular file, a directory
and a link (only a character device here). openat: ENOENT with
O_CREAT stays ENOENT except where the last component alone is
missing in a directory that exists, which is where a create would
be tried and EROFS is right (any ENOENT gives EROFS here: find
exactly what the reference kernel returns for a missing parent);
O_RDONLY with O_TRUNC on a read-only filesystem is EROFS, EISDIR
for a directory (not refused here).
DONE, 2026-11-13. The judge: user/t_file.c's last section remounts
the reference root read-only (mount is ENOSYS here, where the root
already is), so both kernels answer for a read-only root. (1)
faccessat X_OK on a directory with no execute bit: matches, at
363b06a (vn_access in calls.c and its contract in vncall_prims.h:
EACCES only for a non-directory; vncall.lean reads the use's answer
as anything, so its text, theorems and vncall.c stand; the case is
/root/nox, a new 644 directory in user/initramfs.manifest). (2) W_OK
sparing every type but a file, a directory and a link: as noted on
Linux, but owed: not reachable from the archive (no FIFO, block
device or socket can be put in it without a new kind in
tools/mkinitrd.py, and a pipe has no vnode here); the call is as it
was. (3) ENOENT with O_CREAT: as noted, and the reference answers
ENOENT for a missing parent ("/nowhere/new", "/etc/missing/new") and
for the empty path, and EISDIR for "/etc/new/" (a trailing slash);
owed to g6: telling these from a missing last name wants the walk
to a parent; the cases that agree are in t_file. (4) O_TRUNC
without the write mode: matches, at 9116e01 (open_truncates drops
the write mode; open_truncates_dir, EISDIR, a new check after it in
opencall.lean, open_tr proved of the new text; opencall.c
regenerated); access mode 3 with O_TRUNC on a file was opened here
too and is EROFS there, now here. ABI.md's faccessat and openat
lines say so.
(c14; done, 2026-11-14; cut by the coordinating session 2026-11-13 from what c9 saw;
smaller model; alone in files/resolve.lean; c11's and c12's common
paragraph is its rule: the reference kernel is the judge, a failing
line of user/t_file.c first.) start_dir and resolve match Linux:
an empty path with AT_EMPTY_PATH and AT_FDCWD names the working
directory (ENOENT here); an empty path with AT_EMPTY_PATH names the
dirfd's own file whatever it is, a non-directory among them (ENOTDIR
here; a file with no vnode, a pipe, wants stat_of's other arm and
may be left owed); an absolute path does not look at dirfd (EBADF or
ENOTDIR here for a bad one); an empty path without AT_EMPTY_PATH is
ENOENT before dirfd is looked at.
DONE, 2026-11-14. The reference kernel showed all four as c9 wrote
them (newfstatat, openat and readlinkat by raw calls; musl's fstatat
takes a descriptor's empty path to SYS_fstat). Each a commit with the
gate, resolve_tr proved of the new text, start_dir unchanged and its
theorem as it was, the cases in user/t_file.c ("t: resolve ..."):
(4) at 05413de, matches: ENOENT before dirfd for stat and openat.
(1) at 5dcaf3f, matches: the cwd, by vfs_lookup's walk of the empty
path from no start (resolve_prims.h's contract says so). (2) at
df14f78, matches for a descriptor with a vnode, a regular file among
them: the empty-path branch gets the file and its vnode itself and
start_dir is not called; a pipe stays ENOTDIR, owed: resolve answers
a vnode, and the pipe's stat wants a caller that takes a file
(syscall/ABI.md's newfstatat line). (3) at 47e4270, matches for
stat, openat and readlinkat: a new primitive resolve_path_absolute
(calls.c), the lookup from no start. Seen on the way, not resolve's:
readlinkat looks its empty path up from dirfd on Linux (EBADF for a
bad dirfd, ENOENT for a file): after (4) a bad dirfd is ENOENT here,
since resolve cannot tell readlinkat (atflags 0) from openat; on
syscall/ABI.md's list, vncall.lean's to pass through (EBADF there
before (4) by accident, and ENOTDIR for a file where Linux says
ENOENT, which now matches).
(c15; done, 2026-11-14; cut by the coordinating session 2026-11-14 from what c14 saw;
smaller model; alone in files/vncall.lean; c11's and c12's common
paragraph is its rule.) readlinkat with an empty path looks it up
from dirfd, as Linux does: EBADF for a bad dirfd (ENOENT here since
c14's (4); EBADF before it, by accident), ENOENT for a file. A
failing line of user/t_file.c first, by raw calls; then vncall.lean
handles the empty path itself before resolve is asked, its theorem
proved of the new text, and the line comes off syscall/ABI.md.
DONE, 2026-11-14, at 671a01a with the gate. The reference kernel
answered as c14 wrote, by raw calls (user/t_file.c, "t: resolve
readlinkat ... empty"): EBADF for a bad dirfd (ENOENT here before,
the one line that failed); ENOENT for AT_FDCWD, a directory, an
O_PATH file, an O_PATH directory and a pipe (these matched already).
sys_readlinkat now asks resolve_path_empty first and takes an empty
path itself by fd_file, file_vnode_get and vn_readlink, its EINVAL
(the contract: exactly a vnode that is no link) read as ENOENT;
readlink_tr proved of the new text (RPost: each answer, the file
put once, the vnode put once, resolve asked exactly when the path
is not empty). No new primitive. Owed: a symlink opened O_PATH
cannot be made on either kernel (the initramfs has no symlink, and
this filesystem is read-only), so that case is unchecked; it waits
for a filesystem with links. Seen on the way: files/Makefile's
vncall.o does not list resolve_prims.h among its dependencies.
(c13, done, 2026-11-14; larger model: new operations of
files/fd.lean's program and a clause of its invariant; from c8's
findings (1) and (2); the owner told 2026-11-13) Descriptors
reserved before
they are installed, as Linux does: reserve a slot (taken, naming no
file), commit a file to a reserved slot, give a reserved slot back.
pipe2 then reserves both, makes the pipe, has the two numbers copied
out, and commits; nothing is undone by number and a faulting copy
leaves no descriptor. openat and the dups may use the same. Until
then both findings stand: neither breaks a count (each close drops
its slot's one reference), both are visible to a program whose
threads race on one table or that passes pipe2 a bad pointer.
c8's (3), O_DIRECT and O_NOTIFICATION_PIPE refused, is a feature not
built: syscall/ABI.md's line for pipe2 says "others EINVAL".
DONE, 2026-11-14, at f0b98fa (fd.lean's family) and c2dc34e (pipe2,
the dispatcher's two call texts, the test). Both findings are
mended; the gate is whole (make, the boot test, test/diff).
The judge first: user/t_file.c gained four lines (pipe2 and pipe
handed a pointer that faults: the result, and that the next
descriptor made has the number the last had). On the tree before,
against the reference kernel, both results agreed (EFAULT) and both
"no descriptor left" lines differed; they agree now. Finding (1) is
a race between threads on one table and no deterministic line shows
it: the theorems carry it (reserved_alone, handout_unreserved, and
pipe2call's whole_tr, whose text closes nothing by number).
The representation: a word of its own per slot, `resv` (struct
fdtable's `reserved[]`, after `cloexec[]`, no offset moved), 1 from
fd_reserve to fd_commit or fd_unreserve, the slot's own word NULL
all the while: Linux's bit in open_fds over a NULL entry. So every
reader of a slot is as it was and the six count theorems' statements
stand unchanged; two texts changed beside the three new ones:
fd_install's scan passes over a marked slot, and fd_dup2 onto a
marked slot is ERR(EBUSY) (Linux's do_dup2; syscall.h gained EBUSY,
one line outside the grain's files; musl's dup2 and dup3 retry on
it). fd.lean's program is 459 instructions (343), its concrete form
1346 (893); the test's new operation reserves a slot, perhaps a
second while it holds the first, and of each in turn commits a file
it makes or gives the slot back.
Proved (files/fd_inv.lean, of the C's text with the real lock
bodies, any number of CPUs; fd_tso.lean's forms of the drained
state): reserved_empty (a reserved slot's word is empty: no
reference, and no lookup, close, copy, exec or teardown finds a
file), reserved_count and reserved_alone (the mark is the number of
CPUs holding the slot, at most one: one CPU's until committed or
given back), handout_unreserved (install's, dup2's and reserve's
stores are to a slot whose mark is clear), reserved_unseen (lookup
gets nothing from one). In `Inv`: rcount, rone, rempty. Under
x86-TSO the mark is a fourth plainly stored word and falls in the
footprint's first case alone, the lock holder's: it is stored and
read only inside sections of its table's lock, never by the copy or
the teardown.
No statement asked for was refuted. fd.lean's family had no
simulator, so the clause met the step theorem first, which refuted
my first writing of it in three places (fd.lean's header): the
finishing loop's head and back edge did not say where the second
slot had gone; the commit did not carry the slot's emptiness across
its mark's store; the TSO window for dup2's new slot ran past the
EBUSY path's release.
pipe2 (files/pipe2call.lean, three emitted functions): sys_pipe2
makes the pipe, reserves two descriptors and keeps the numbers in
the scratch area; the dispatcher copies the eight bytes out and then
calls sys_pipe2_commit (the copy moved every byte: fd_commit twice)
or sys_pipe2_abort (it faulted: fd_unreserve twice, file_put twice,
EFAULT). whole_tr is of that sequence: seven ways out, each slot
reserved committed or given back once, each file made committed or
put once, nothing committed unless the copy succeeded. The pipe is
made before the reserves, not after as this paragraph first said:
that is Linux's order and the hand-written C's, and keeps the errno
when both would fail. The dispatcher's instructions did not change:
`outThen` is `outOnly` with two call texts over the same compiled
instructions (the assignment of EFAULT is now sys_pipe2_abort's
answer; the commit's text has no instruction), so prog_eq, the
sites and every theorem of dispatch.lean stand untouched and the
copy is still the dispatcher's site. Trusted and changed:
files/calls.c's pipe2_keep and pipe2_kept (the record in the scratch
area after the eight bytes; pipe2call_prims.h), in place of
pipe2_store_fds.
Not done: openat and the dups still use fd_install, one section of
the lock that finds and fills a slot; moving them was not free (each
has its own emitted text and theorem) and nothing of theirs is wrong
meanwhile. FD_MAX is as it was.
(c10, larger model; done in part, 2026-11-14: seven calls in, three
owed, five waiting on fd.lean's test) The link c1 left owed (files/fdcall.lean's
header, "What the link to files/fd.lean lacks"): a test with these
shapes as operations and a forward simulation of fd.lean's progA,
so that `Inv`'s count equation covers a CPU inside a call.
After c13 the shapes include pipe2's three (pipe2call.lean's make,
commit and abort), and a CPU "inside a call" there is inside a
sequence of three with the dispatcher's copy between: it returns
from sys_pipe2 holding two reserved slots and two files, which
`heldR` and `heldF` must cover until the second half runs, and the
record pipe2_keep stores is how the second half names them (its
contract, pipe2call_prims.h, becomes a relation of the simulation).
fd.lean's test already has the run to simulate onto: its operation
11 holds two slots at once and commits or gives back each. What
fd_commit and fd_unreserve require of their caller (a slot it
reserved, not yet finished) is then a theorem of the joined state
(`resv_own`) and no longer a contract.
DONE IN PART, 2026-11-14, at 98badb3 (the six calls of fdcall.lean)
and 16b7721 (sys_close, and the documents). No emitted C changed; the
gate was whole (make, the boot test, test/diff).
In: sys_read, sys_write, sys_getdents64, sys_lseek, sys_fstat and
sys_ioctl (fdcall.lean's two shapes, onto fd.lean's sixth operation)
and sys_close (fdtab.lean's, onto its seventh). Owed, with a run in
fd.lean's test to simulate onto: sys_dup2, sys_dup3, sys_openat.
Not possible until fd.lean's test has more operations (below):
sys_dup, sys_fcntl, and pipe2call.lean's three, so `resv_own` of
fd_commit's and fd_unreserve's callers is still fd.h's contract.
What landed. files/calls_fd.lean is the joined test: every CPU makes
any number of descriptor calls and then one round of fd.lean's own
test, whole. A call is the call module's own statement, not written
again: `link` replaces the body of each call into fd.c by fd.lean's
statement, by the call's text (fd_file its lookup, file_put its model
of the put, fd_table the test's `tab`, fd_close its close), every
other primitive keeps the answer-word body its module gave it, and
the caller's locals a callee has too are renamed (`r`, `ok`, `t`: one
namespace for a CPU); the calls' texts are unchanged (calls_texts).
files/calls_fd_tab.lean has the program (792 instructions) and the pc
map onto fd.lean's progA as literals, and checks by evaluation that
each instruction is a stutter (model/Refine.lean's `stutterOK`: it
writes no word and no local progA has, which is where "the checks,
the lock and the use write nothing `Inv` reads" stopped being only a
contract of fdcall_prims.h and became a check of the bodies), a match
(`matchOK`: progA's own instruction at the mapped place) or one of
fifteen named places. files/calls_fd_sim.lean argues those and is the
forward simulation (model/Sim.lean).
Proved, of every state the joined program reaches, any number of
CPUs, over the lock's specification, SC: `joined` (it is related to a
state progA reaches: the same slots, flags, marks, counts and owners,
each CPU at the mapped place with the same values of fd.lean's
locals) and so `joined_inv` (fd.lean's `Inv` holds of it);
open_file_count (the count equation with a CPU inside a call among
the holders); freed_unnamed; call_holds (from a call's test that
found a file to its put, at every instruction between, the CPU holds
exactly that file), call_file (it is not NULL), call_live (its count
is at least one). Guarantees.lean's memory-safety row cites
freed_unnamed and call_live.
On executions first: no simulator was written, because the statement
could be run without one. The table's check is an evaluation of the
map against both programs' texts, a minute, and it was run before any
lemma was stated; it passed at once for the six and for sys_close,
and the lemmas for the named places then held as first written but
for tactics. What the design had to find first was on paper: where
progA's steps go.
The fifteen places, for whoever adds a call. progA's round takes
steps a call's text has not: the choice of the operation and the walk
down its chain of tests (answered at a ghost `op = k` the test puts
before the call); the test for a table; `pf = f`, the jump to the
drops, the `pt` test and the `pf` test between a lookup and its put.
Each is a run of instructions that leave memory alone, so a function
of the one CPU (`lrun`, `stepsK_lrun'`), computed by one `simp` from
facts `Inv` gives at the run's first pc (`ptZ`, `pfZ`), read across
the relation. A branch of progA is answered at the call's own
instruction that knows its outcome (the call's test for a file), not
later: afterwards only the call's control flow remembers, and what it
must remember all the same is proved of the joined program directly,
each from a check of its text (`rec_inv`: at that test `pf` is the
file got; `nz_inv`: past it the file is not NULL). progA puts the
file at the round's end and the call uses it first, so from the test
that found a file progA stands at the put's first instruction while
the call makes its calls between: the difference in order is a
stutter. A branch of the call that progA has already decided
(sys_close's test of a table it was handed) is mapped to a pc `Inv`
says no CPU is at (`glue_dead`).
Refuted: this paragraph's "fd.lean's test already has the run to
simulate onto". It has for the seven above and for dup2, dup3 and
openat. It has none for:
- sys_dup, and fcntl's F_DUPFD and F_DUPFD_CLOEXEC: a file got by
  fd_lookup is handed to fd_install. The test installs only a file it
  has just made (operation 5); a file it looks up goes nowhere but to
  the round's put (operation 6).
- fcntl's F_GETFD and F_SETFD: the file got is held across a second
  section of the table's lock. The test puts a looked-up file before
  its next operation begins. (F_GETFL, F_SETFL and the refusals fit
  operation 6, but sys_fcntl is one text.)
- pipe2's make, commit and abort: two files held at once, made before
  either slot is reserved, and put on three ways out while or after a
  slot is reserved. Operation 11 makes one file at a time, after the
  reserve, and commits every file it makes; no state of progA has a
  CPU with two made files in hand.
No relation mends these. The words are fd.lean's own (`fcnt`, `refs`,
`resv`, the lock's owner) and must agree at every step, since other
CPUs' exchanges read them; what a CPU of progA holds is fixed by its
pc; and a second CPU of progA standing in for the call's extra hand
would need a share of the table, which `refs` counts.
What they want is a grain of c13's kind in fd.lean's family (new
operations of the test, their clauses and windows; no emitted byte
changes, the test not being emitted), then this construction again:
(a) "look up; then with the file held, install it, or read or set a
flag; put it unless a slot took it": one operation with a choice,
for sys_dup and sys_fcntl;
(b) "make two files; reserve a slot and then a second; commit both,
or give both back and put both; a reserve that fails gives a first
slot back and puts both": pipe2's three, the dispatcher's copy a
stutter between its halves, the record pipe2_keep stores a set of
locals the second half reads back (pipe2call.lean's `keepBody` is
already that), and `heldR`, `heldF` covering the CPU from the first
reserve to the last commit. `Inv.resv_own` (files/fd.lean) is then of
the joined state at each fd_commit and fd_unreserve by `joined_inv`,
as open_file_count is today.
Owed beside the calls: the same theorem of the program with the
lock's real bodies (fd_inv.lean's refinement, made again for this
test: its map is fd_inv's tables at the arms' lock sites) and under
x86-TSO (fd_tso.lean's). dup2 and dup3 want one more kind of place:
which operation they are (6 or 8) is known only after the call has
compared its two descriptors, so the test picks them into locals of
its own and the call hands them over, an assignment answered by
progA's `choose` with that value, and that the value is below the
choice's bound is a fact of the joined program (the only assignment
to the local is the test's own `choose`).
The vnode side (vncall, cwdcall, resolve): not taken; it does not
fall out by this construction yet. vn_resolve's body is
resolve.lean's statement, whose get is vfs_lookup, trusted C (vfs.c)
whose references are F1b's g7 and g8: there is no statement to put in
the walk's place. When there is, the construction is this one and
should be the easier: vnode.lean's test keeps a vnode in the CPU's
hand across operations, so a get (a walk's result into the hand), a
use that is a stutter and a put (operation 3) are consecutive
operations with no bookkeeping between, and getcwd is
fscontext.lean's sixth operation and then that drop, through
vcount.lean's program, which already passes the hand between the two
modules.
(c16, larger model; done, 2026-11-14, at 54130fd (fd.lean's family)
and 45c18e0 (the five calls joined); sys_dup2, sys_dup3 and
sys_openat owed; cut by the coordinating session 2026-11-14 from
what c10 found)
fd.lean's test gains the two operations c10's paragraph names, (a)
and (b), with their clauses and windows, as c13 added operation 11
(no emitted byte changes: the test is not emitted); then c10's
construction again for sys_dup, sys_fcntl and pipe2call.lean's
three, so that `resv_own` at each fd_commit and fd_unreserve is a
theorem of the joined state; then, if the session has room, sys_dup2,
sys_dup3 and sys_openat, which have their runs already. The lock's
real bodies and x86-TSO for the joined program stay owed after it.
Time, on a cloud container: calls_fd_tab about a minute, calls_fd_sim
half a minute, calls_fd under a second.
STEP 1 DONE, 2026-11-14, at 54130fd: fd.lean's test has the two
operations, with the invariant, the refinement to the real lock and
the x86-TSO form carried to them, and the seven calls c10 joined
carried over the new program. No emitted byte changed (every
"matches" line as it was); the gate was whole (make, the boot test,
test/diff).
Where the operations stand: after the round's drops, chosen by a
second `choose` into the test's own `op` (13, 14, or neither), so the
458 instructions before them are where they were and no clause, no
window and no theorem of the first twelve operations was renumbered.
The six count theorems' statements and c13's five stand unchanged.
fd.lean's program is 806 instructions (459), its concrete form 2457
(1346), the step theorem twenty-seven windows in nine modules
(fd_w1 to fd_w9, three windows each; sixteen in three before: a
module of five passed 4.8 GB under the larger invariant).
What they are. Not c10's sketch of (a) with "a choice", but the
calls' own texts with fd.lean's bodies, test for test: the
thirteenth operation is sys_fcntl's statement (the request and the
O_PATH answer chosen, the dispatch as files/fcntl.lean writes it,
sys_dup being its F_DUPFD arm), the fourteenth sys_pipe2's with its
two second halves (pipe_create as two files made or none,
pipe2_keep's record as five locals kept after the second reserve and
read back before the commit or the abort). The reason is the
simulation they are for, tried on the table's check before any
clause was written (below): a branch fd.lean's program takes on a
local of its own is a branch the joined program must take on the
same local with the same value, so every choice the operation makes
is one the call's text makes, at the same instruction.
The clauses. Each fd.c body inlined again (a lookup, an install, the
flag's read and set, two reserves, three givings back, two commits)
has its first copy's clauses at the same offsets, so each such
clause's range gained the copy's (the lock's sites, the scans'
bounds, what the holder read); the roles likewise, so `holdsL` and
`stake` have no new case. New, twenty-four: `opB` (the first
choice's value is below 13 until the second); the file held and
that it is one (`hfZ`, `hfNZ`, `fHf`); a reserve's answer is a slot
or an error, and past a failed one an error (`rvE`, `raE`, `rbE`,
`raErr`, `rbErr`, `prErr`, `pr0`, `rbB`); the slot and the file a
commit or a giving back names (`fdRb`, `fFa`, `fFb`); the two files
are files (`faNZ`, `fbNZ`, `mkB`); the record (`kT`, `kA`, `kB`,
`kRd`, `kWr`); and `jB`, where sys_pipe2's seven ways out meet: an
error, or both slots held and the record true. `heldF` gained `hf`,
`fa` and `fb`, `heldR` the two slots; at the meeting place a CPU
holds them exactly when its result is no error.
Refuted by the step theorem, one place (fd.lean's family has no
simulator still): `fHf` (the install hands on the file held) was
stated to the store and not around the scan's back edge. Everything
else of the first writing held: the windows over the new
instructions passed as generated, and the old ones passed with the
wider clauses untouched.
Refuted on executions, before anything was proved (the table's
check, an evaluation of the pc map against both programs' texts,
run on a prototype of the joined program over each candidate test):
- my first writing of (a), a lookup and then a `choose` of which
  way to go: fd.lean's program would choose into a local the call's
  text never writes, and the relation is equality of those locals.
  So (a) became sys_fcntl's text, its choices the request and the
  O_PATH answer, which the joined program makes at the same places;
- a local of its own for the round's second choice, for the same
  reason (the seven calls already joined pass it and write nothing):
  it is `op` again, chosen as the value it has, with `opB`;
- the record as a fact of the joined program alone: where
  sys_pipe2's ways out meet, "the record names the slots" is true
  only when the result is no error, which is a fact of fd.lean's
  invariant (`jB`) and not of the text; so the record is the
  operation's;
- a name: the six calls' `pa` (their O_PATH answer, a local
  fd.lean's program must not have) against the operation's, now
  `rf`.
STEP 2 DONE, 2026-11-14, at 45c18e0: sys_dup, sys_fcntl, sys_pipe2,
sys_pipe2_commit and sys_pipe2_abort are in the joined program
(1217 instructions), the dispatcher's copy between the halves; the
gate was whole.
The check first, for each call: every instruction of sys_pipe2's
three is a stutter or a match, with no place argued by name; of
sys_dup and sys_fcntl all but four. Those: sys_dup's two ghosts,
where fd.lean's operation makes the two choices that text does not
(the request F_DUPFD, `glue_cmd0`; the file refuses nothing, and the
walk of the two tests of the request, `glue_pa`), and in each the
test of the install's result, which the call makes on its own local
and the operation on the install's (`glue_br`, `glue_brJ`), equal
there by a check of the text (`cr_inv`). With c10's fifteen and the
six where the old calls pass the round's second choice (`glue_xo`),
twenty-five. The lemmas held as first written.
Proved (files/calls_fd_sim.lean, of every state the joined program
reaches, any number of CPUs, the lock's specification, SC):
`joined` and `joined_inv` as before, of the larger program, so
open_file_count and freed_unnamed cover a CPU inside these five;
resv_own_at (at each fd_commit and fd_unreserve of sys_pipe2's
three, at the store that takes the mark away, the slot is below
FD_MAX, is marked, and is held reserved by this CPU and by no other:
`Inv.resv_own` of the joined state, and no longer fd.h's contract);
call_holds_hf (inside sys_dup or sys_fcntl, from the test that found
a file to its put or to the store that hands it to a slot, the CPU
holds it, it is not NULL, its count is at least one);
call_holds_ab (inside sys_pipe2 and its second half, from the first
reserve to the first put or commit, both files held, each count at
least one). Guarantees.lean's memory-safety row cites the three.
What the model is. The table's calls are fd.lean's statements, by
the calls' texts; pipe_create is the making of two files or of none
(pipe.h's contract as a body); file_is_path in sys_fcntl,
pipe2_flags_ok and the dispatcher's copy are a `choose` (any answer,
as the answer words were); what the environment picks before a call
(the descriptor, the request, the install's flag and lowest slot,
the flag to set, each commit's flag) is any value, the texts' own
arguments among them. calls_texts2 says the texts are unchanged.
Owed after this grain:
- sys_dup2, sys_dup3 and sys_openat: not taken. dup2 and dup3 want
  the place c10's paragraph describes; openat is onto operation 5
  and wants file_open_vnode as that operation's making of a file.
- The lock's real bodies under the joined program. What it wants
  now: the joined test over `acquire` and `release` (calls_fd.lean's
  `test` takes them as arguments already), its literal, and a map
  onto the joined program over the specification by fd_inv.lean's
  `phiOf`, which walks any two statements of one shape and maps the
  lock's bodies by adaptive_spec's tables; then `simOK` in chunks,
  as fd_inv.lean's (some thirty of them: thirteen new lock sites in
  the arms beside the round's). `joined` composes with it by
  Refine.lean's `Reach_refines`.
- x86-TSO for it: fd_tso.lean's footprint over that program, its
  windows read through the composed map. The calls' own
  instructions store nothing (their primitives' bodies are loads,
  choices and ghosts), so the new windows are the arms' lock
  sections, which are fd.lean's own sections at mapped places; the
  check wants `chkWin` and `chkSlot` over the composed map and
  nothing of the call layer.
Time, on a cloud container, 2026-11-14: fd.lean 16 s; a window
about 1 min 40 s, twenty-seven of them; fd_inv about 6 min (the
twenty-five chunks of `simOK`), fd_tso about 6 min; calls_fd_tab
1 min 40 s, calls_fd_sim under 15 s.
(c17, smaller model with care; done, 2026-11-14, at 56a8a26
(sys_dup2), eb3526f (sys_dup3) and 09d7ffc (sys_openat); by c10's and
c16's construction; cut by the coordinating session 2026-11-14; alone
in files/calls_fd*.lean) sys_dup2, sys_dup3 and sys_openat joined to
fd.lean's program, as c16's "Owed after this grain" says: dup2 and
dup3 by the place c10's paragraph describes (which operation they
are is known only after the call has compared its descriptors),
openat onto operation 5 with file_open_vnode as that operation's
making of a file. The table's check first, on each call, before any
lemma. fd.lean's family is not edited: if a call has no run in the
test to simulate onto, stop and say which operation is missing.
DONE, 2026-11-14: all three are in the joined program (1477
instructions; files/calls_fd.lean), so `joined`, `joined_inv`,
open_file_count, freed_unnamed, call_holds, call_file and call_live
cover a CPU inside them; no statement changed, no emitted byte
changed (every "matches" line), calls_texts2 says their texts are
the modules'. Each landed alone with the whole gate (make with no
warning, the boot test, test/diff). fd.lean's family was not
edited; no clause of `Inv` was missing.
The check first, for each call: the evaluation of the map against
both texts was run before any lemma and failed exactly at the
places planned, and the lemmas then held but for tactics. sys_dup2
onto operation 6 (descriptors equal: the lookup and the put) or 8
(fd_dup2): the test picks the descriptors into its own `xo`, `xn`,
the text keeps its table in `dt`, and fd.lean's operation is chosen
by a ghost at the first call on the table; six places (the two
walks, three hand-overs answered by fd.lean's `choose`, the round's
end after fd_dup2) and one each of the six calls' kinds. sys_dup3
onto 8, its refusals stutters, its fd_dup2 sys_dup2's: no new lemma.
sys_openat onto 5: its resolve and five tests a choice of their
answer, file_open_vnode the operation's making (the answer 0 or
ENFILE as one assignment from the exchange, `enfE`), fd_install the
operation's install, the put after a failed install the round's
drop; four places (the walk at the open, the test of the open's
answer where fd.lean tests its exchange, the test of the install's
answer against FD_MAX, the walk to the drop) and a second choice.
Facts it needed and how: of the joined text, by one lemma over
regions of a text (`region_gen`): a table inside the arms
(`tab_inv`), the descriptors below their bound (`xo_inv`), the
open's answer a function of the exchange (`go_inv`); of fd.lean's
text, by the same lemma with `Inv` at the places that enter the
region: the install's answer a slot or an error where its ways out
meet (`r118_inv`), the file made a file to the drop (`f_inv`), the
file dropped a file (`pf_inv`). The last replaced c10's `nz_inv`,
which sys_openat's put (entered by a walk, not a test for a file)
does not satisfy: call_file is now fd.lean's fact read across the
relation, for every call. Not done: the vnode side of sys_openat
(vnode.lean's count across the resolve and the put), which is the
vnode calls' link (c10's paragraph, "The vnode side").
Time, cloud: calls_fd_tab about 3 min, calls_fd_sim about 10 s.
What c18 should read now. The joined program is calls_fd.lean's
`test` over `acquire`/`release`: four more lock sections than c16
counted, at fd.lean's own sections at mapped places (sys_dup2's
lookup and fd_dup2, sys_dup3's fd_dup2, sys_openat's install), so
seventeen in the arms beside the round's. The named places of the
simulation are of the SC program over the specification and do not
change the method: refine the real-lock program to `prog` by
fd_inv.lean's `phiOf` and `simOK` in chunks (over 1477 instructions
now, fifteen chunks or so), then compose with `joined` by
Refine.lean's `Reach_refines`. For x86-TSO, the calls' own
instructions store nothing (chooses, ghosts, the making's
compare-and-swap, which is fd.lean's op 5's own); the windows are
those seventeen sections and the round's, read through the composed
map. The facts of regions above are of locals only and of SC
states of fd.lean's program; c18 needs none of them again.
(c18, after c17; done, 2026-11-14, at a782c56 (step 1) and
00e3172 (step 2); by fd_inv.lean's and fd_tso.lean's method) The joined program over the lock's real bodies,
then under x86-TSO, as c16's "Owed after this grain" says what each
wants.
STEP 1 DONE, 2026-11-14: files/calls_fd_inv_tab.lean and
calls_fd_inv.lean. progR, calls_fd.lean's test over acquire and
release (4107 instructions), refines its `prog` by fd_inv.lean's
method: `phiOf` walks the two statements, the lock's private words
and locals are dropped, `respects` and `simOK` hold. Both were run by
evaluation first and held at every pc as first written. `joined` is
Reach_refines composed with calls_fd_sim.lean's, by the composed map
`mc` (c10's after `rc`'s). Proved of every state progR reaches, any
number of CPUs, SC, as theorems: joined, joined_inv, open_file_count,
freed_unnamed, call_holds, call_file, call_live, call_holds_hf,
call_holds_ab, resv_own_at (namespace Files.CallsFdC), each
calls_fd_sim.lean's statement read through `mc`. Guarantees.lean's
memory-safety row cites them. A trap met: the kernel walking a
4107-instruction listing by index, at each of a chunk's hundred pcs,
passed 6 GB from about pc 4000. The check now runs down the chunk's
own segment (`segAll` over `(P.drop lo).take 100`, read back at a pc
by `segAll_at`) with the map in rows of a hundred (`phiC`); the whole
module takes two minutes.
STEP 2 DONE, 2026-11-14: files/calls_fd_tso.lean, fd_tso.lean's
argument word for word with the composed map `mc` for its `rmap` and
`joined_inv` for its `refines`: the same footprint (`Pend`: by the
abstract place `mc` gives, a section's slots, flags and marks, the
copy's and the teardown's, a solely shared table's count), the same
check of the text (`insCheck`: `chkWin`, `chkSlot`, `chkRefs` read
through `mc`), run by evaluation first over the 4107 instructions and
holding everywhere as first written, so no window outside fd.lean's
own sections and no clause `Inv` lacks. Proved, any number of CPUs,
every TSO-reachable state of progR: calls_tso (the drained view is
SC-reachable, so every step-1 theorem holds of it), slot_pending_tso,
count_pending_tso, unprot_tso, open_file_count_tso,
freed_unnamed_tso, call_live_tso, call_holds_hf_tso,
call_holds_ab_tso (the counts in memory), resv_own_at_tso (of the
view); and table_count of progR under SC on the way. Guarantees.lean's
memory-safety row cites freed_unnamed_tso and call_live_tso. Time,
cloud: calls_fd_inv_tab about 1.5 min, calls_fd_tso about 2 min.
(c19, larger model; done, 2026-11-15, at c080823;
RULED by the owner, 2026-11-15: "1024 seems a
bare minimum") The descriptor table holds what RLIMIT_NOFILE
reports. FD_MAX is 128 and prlimit64 reports 1024 (c11's finding):
F_DUPFD or dup2 to a descriptor from 128 to 1023 fails here and
works on the reference kernel. The table becomes at least 1024
slots. struct fdtable is one kmalloc today (files/fd_alloc.c) and
at 1024 slots is over 10 KiB: how it is allocated is this grain's
to settle (the slab's largest class, whole frames, a kernel
virtual range, or a table in parts), with the lock order and the
allocator's guarantees as they are, or the grain stops and says
what the owner must choose. fd.lean's FDMAX is a definition its
program and proofs name; where a proof evaluates over it, the
grain says what that costs at 1024 and finds another way. The
judge: user/t_file.c gains the lines (F_DUPFD and dup2 at 128, 500
and 1023, the EMFILE or EINVAL edge at 1024, prlimit64's answer),
failing first against the reference kernel; then they pass, and
c11's line comes off syscall/ABI.md.
STEP 2, the allocation, chosen 2026-11-15 before anything is built
on it: struct fdtable stays one object with the fields it has, and
its storage is a run of the kernel virtual area: fd_alloc.c takes
FDT_PAGES pages from the region allocator (kva_alloc), a frame for
each (frame_alloc, owner FRAME_OWNER_FDT) mapped by kva_map, zeroed;
fdtable_free unmaps the run as one batch (kva_unmap_run, one
shootdown), gives each frame back zeroed and frees the run. This is
vm/kstack.c's shape without the guard page and without the cache.
What was found. The slab's largest class is KMALLOC_MAX, 2048 bytes
(an object lies whole inside one frame, so no class can pass
FRAME_SIZE); the table at 1024 slots is 8192 bytes of slots alone.
The frame allocator deals in single base pages and has no run of
contiguous frames to give. The region allocator gives a run of
pages of the kernel virtual area, any length, which its holder maps
from frames it owns: the one interface in the tree that yields more
than a frame of contiguous storage. A table in parts (a header from
the slab naming frames of slots) fits the allocators too, but each
access then loads a pointer the model does not have: fd.lean's
program would gain a load at every slot access, 806 instructions
renumbered and every window proved again, or the indirection would
sit in trusted C between the proved text and the memory it is
about, which the grain forbids.
Against the criteria. The allocators' guarantees are used as their
headers state them (the run's holder alone maps its pages, unmaps
every one before freeing the run and returns exactly what it was
handed; a frame is zeroed before it goes back) and none changes. No
lock class is added and no order changes: fdtable_new and
fdtable_free are called with no lock held (clone before proc_lock,
exit after its release, init, the boot thread; fdtable_copy calls
fdtable_new before it takes the source's lock, fdtable_put calls
fdtable_free after the teardown, which takes none), and what they
take is kvaregion, kva with frame under it, and frame, all of
layers below files, where today they take slab with frame under
it. An allocation may sleep on an adaptive lock and fail (NULL,
ENOMEM to clone) where kmalloc could; the free may sleep where
kfree could, now also across the shootdown's cross-call under
kva_lock, which is how every stack is freed. fork's copy and the
teardown are the loops they were, FD_MAX turns; the storage adds
FDT_PAGES frame_allocs and kva_maps to the one and one batch of
FDT_PAGES to the other. fdtable_free's first act is to take
kva_lock, a locked instruction, so it still drains the closer's
stores before the memory can be handed on (what fd_tso.lean asks of
it). The proved boundary is where it was: the struct's fields and
fd.c's text do not change but for the constant, and the model's
contract of the allocator (a table no one names, zeroed, lock free,
one share; freed with its slots empty) is the same contract.
What it costs, said so it is not found later: a table is FDT_PAGES
whole frames (three, 12 KiB, where a 128-slot table was a 2048-byte
object); each table freed is a shootdown; and the tables' runs lie
among the stacks' in the area, whose free extents come from a pool
of KVA_EXTENTS records, a free beyond which panics (kva_region.h:
"the bound on fragmentation the MVP accepts"), so that bound is
reached at fewer live processes than with stacks alone.
Files outside the grain's list that the choice needs, each the
smallest edit: memory_management/page_alloc/frame.h and
memory_management/INVARIANTS.md (the tag FRAME_OWNER_FDT, a line
each); files/calls.c, three lines: select's sets are 16 bytes each
in the chunk buffer and syscall/dispatch.lean proves its copies
against that length, so select's cut of n is its own constant
(SEL_FDS, 128) and no longer FD_MAX, with its body as it was (the
coordinating session's): a descriptor from 128 up is not seen by
select, which syscall/ABI.md says.
DONE, 2026-11-15, at c080823 (one commit: the constant, the
allocator, prlimit64, the test's lines, the documents); the gate
was whole on it (make with no warning and every "matches" line,
the boot test, test/diff: t_file 211 lines agree).
The judge first: user/t_file.c gained eleven lines (RLIMIT_NOFILE's
soft limit; F_DUPFD and dup2 at 128, 500 and 1023, each then read
and closed; 1024 as F_DUPFD's minimum and as dup2's and dup3's
target; the top full: EMFILE from 1023 and from 1022; a forked
child's view of 1023, of 500 marked close-on-exec and of 128
closed; the same after exec; the closes). On the tree before,
against the reference kernel, eight of them differed (EINVAL and
EBADF here for every descriptor from 128) and three agreed (the
soft limit; 1024 refused: EINVAL, EBADF, EBADF; the child's exit);
all agree now.
The constant: FD_MAX in files/fd.h and FDMAX in files/fd.lean are
1024. The value is written as a numeral in the program's listing
and in the clauses (a slot is `t * 1024 + i`; omega needs the
numeral), so the edit was a script over the family's text, telling
the constant from the pcs that are also 128 by its context, and
fd_regen.py run again; fd.c is emitted by name and did not change
by a byte. Every theorem was rebuilt and no proof line changed:
the six count theorems, c13's five, the twenty-seven windows,
fd_inv, fd_tso, and the joined program's (calls_fd_tab, _sim,
_inv_tab, _inv, _tso); statements as they were, 1024 where 128
stood. No statement was refuted.
What evaluates over the constant: nothing. The slots are counted
by lemma (countBelow_set and its like), never unfolded; the checks
the kernel runs are over pcs and compare the constant as a
numeral. Measured, each module in the same `make` at two threads,
seconds before and after: fd 23 and 15; fd_w1..9 together 385 and
380; fd_inv 50 and 49; fd_tso 16 and 16; calls_fd_tab 239 and 227;
calls_fd_inv_tab 108 and 110; calls_fd_tso 110 and 103; the
family 957 and 912. So nothing was there to mend.
prlimit64 reports FD_MAX by name (proc/sys.c includes files/fd.h);
files/fd.h's comment says so and is true. c11's line is off
syscall/ABI.md (fcntl's bound is RLIMIT_NOFILE on both).
Trusted and changed: files/fd_alloc.c (the storage, as STEP 2
says; its line is in files/INVARIANTS.md), files/calls.c (SEL_FDS).
Not as the brief had it: prlimit64's hard limit is not compared
(this kernel reports the table's size for both, and a hard limit
above it would be a promise it cannot keep; what the reference
kernel reports for pid 1 was not measured).
Owed. (1) select sees descriptors below 128 only; the coordinating
session's, with poll's bound: the sets' size is what the
dispatcher's copies are proved against (dispatch.lean's
`choose "n" 17`) and seven sets must fit the chunk buffer. (2) A
table is three frames whatever it holds, and its free is a
shootdown; if the owner wants a table that starts small and grows
on demand, as Linux's does, that is a new structure in fd.lean's
model (a size word and a pointer the program loads) and a grain of
c13's size. (3) The tables' runs share the region allocator's pool
of KVA_EXTENTS records with the stacks; a bound on live processes
that keeps it from the panic is nobody's yet.
(c20, larger model; done, 2026-11-15, at 17747dd; the panic was
reachable; cut by the coordinating
session 2026-11-15 from c19's owed (3); FIRST, because it may be a
panic a user program can
reach) FINDING, 2026-11-15, before any mend: the panic IS reachable
from an unprivileged user program, within the harness's 128 MB. A
program that forks 285 processes, each asleep, and kills them (every
other one, then the rest) panics the kernel with "kva_region: out of
extent records (KVA_EXTENTS)" in the second pass; with 278 it does
not (QEMU, four CPUs, init=/bin/t_region; the program is
user/t_region.c, in the tree with the mend as the regression). It
needs no alternation: clone takes the thread first (thread_alloc,
whose unit is a new stack, a run of five pages, once the cache of
units is empty) and the table second (fdtable_copy, a run of three),
so first fit lays them stack, table, stack, table; a reaped thread's
unit keeps its stack (thread_free pushes the unit on the cache;
nothing returns a stack but a failed thread_unit_new), and the
table goes back at the process's exit, a free extent of three pages
between two stacks that merges with nothing. One record a table,
so the 256 records go at about 256 processes beyond the units
cached at boot. From the model: kva_region.lean's invariant
(`Stable`: the free extents sorted, none adjacent, disjoint from
the held runs; `extents_merged`) bounds the free extents by the
pool only (`L.length <= 256`, because the records are the pool's);
it has no clause that the extents and the held runs cover the area,
so it gives no bound in the live runs. The bound that is true (not
yet a theorem; it is the mend's): with r runs held, the free
extents are at most r + 1, each but the last being followed by a
held run, and r + 1 is reached. The runs that exist: a stack for
every thread unit (at most THREADS_MAX units beyond the boot's,
since a unit is made only by a creator that holds one of the
THREADS_MAX places and found the cache empty) and the KSTACK_BOOT
made at boot; a table for every process and one for the bare
threads (a process has a live thread, and clone holds its thread's
place before it makes the table: at most THREADS_MAX + 1); the
IOAPIC's page; the boot selftests' few. About 2100 at THREADS_MAX
= 1024, against 256 records.
The region allocator's record pool under the caps. A free
that needs one more extent record than KVA_EXTENTS = 256 panics
(vm/kva_region_prims.h). The runs are the kernel stacks' and, since
c19, each process's descriptor table's; THREADS_MAX is 1024 since
X11c. Free extents are at most the live runs and one, so with a
few hundred processes alive and every other one exiting the pool
can be asked for more than it has. (1) Show it or refute it: a
user program that makes many processes and has alternate ones
exit, on this kernel, and the count from kva_region.lean's own
invariant of how many records a state with r live runs can need.
(2) The mend that keeps the proved boundary: the pool sized from
the caps (an expression in THREADS_MAX: the stacks' runs, cached
ones among them, and the tables'), with the theorem that under
those caps a free never finds the pool empty, so that the panic is
dead code by proof and not by hope; kva_region.lean's proofs at the
new size (say what evaluates over the pool and what that costs).
KVAREGION_MAX = 30 + 7 * KVA_EXTENTS is the section's bound and
grows with it: say what it becomes and which bounds cite it
(CORE_MAX); if that is too long a section the remedy is a
different structure and the owner's to rule on.
DONE, 2026-11-15, at 17747dd (one commit: the pool's size, the
theorem, the test, the documents); the gate was whole on its tree
before the rebase over X11d (make with no warning and every
"matches" line, the new module from no .olean, the boot test,
test/diff: t_region 6 lines agree, and the others as they were);
after the rebase, which brought Lean and no C, the family's
modules and the Guarantees index were built by name.
Reachable: yes, as the finding above says; 285 processes.
The mend. KVA_EXTENTS is no longer a number chosen but the caps'
(vm/kva_region.h): KVA_RUNS_MAX = 2 * THREADS_MAX + KSTACK_BOOT + 1
+ KVA_RUNS_BOOT is the most runs out at once (stacks THREADS_MAX +
KSTACK_BOOT; tables THREADS_MAX + 1; KVA_RUNS_BOOT = 8 for the
IOAPIC's page and the boot exercise's), and KVA_EXTENTS =
KVA_RUNS_MAX + 1: 2098 at THREADS_MAX = 1024, where it was 256.
The theorem (vm/kva_region_pool.lean, new; any number n of CPUs, a
CPU of the model being a place that holds one run):
`pool_never_empty`: with n <= KVA_EXTENTS, in the boot's order
(`BReach`: the boot CPU frees the area only after it has donated
every record, kva_region_init's order), no CPU is ever at pc 135,
the pool-empty primitive. With it `BReach.creach` (these runs are
among the C's, so the count's theorems hold of them),
`area_covered` (conservation, which the count's module said was
owed: whenever no CPU is in a section every address of the area is
in a free extent or in an outstanding run; with the disjointness
already proved, a partition) and `extents_le_runs` (the free extents
are at most n + 1). The theorem needs n <= KVA_EXTENTS; the C's
pool has one record more than that, as the brief asked. How: the
cover is a new invariant over the existing one (`Tight` over
`Stable`, `PInv` over `Inv`, as the count's `CInv` is), the three
sections run again with it, nine outcome lemmas; a free that takes
a record touches neither neighbour, so with the run among them the
extents are still sorted and none adjacent and cover the area with
one holder fewer, and a free extent that is not the last is
followed at once by a held run (`follower`), no two by the same
one: at most n of them, so the pool, which then holds all
KVA_EXTENTS records on the free list, cannot be empty unless
KVA_EXTENTS + 1 <= n. No sorry, no axiom; `#print axioms` shows
what the family's theorems already show (propext, Classical.choice,
Quot.sound). vm/kva_region_sim.py gained BOOT_ORDER=1, the same on
executions (the cover as a sum of pages, every donated record on a
list, the extents at most the holders and one, no pc 135), and its
other two modes pass at the new size.
Where the bound on runs comes from: not proved, read, and said so.
The callers are trusted C: vm/kstack.c's line in arch/x86_64/
INVARIANTS.md and files/fd_alloc.c's in files/INVARIANTS.md each
state the count, and vm/INVARIANTS.md, "Region allocator", has the
reading (a unit is made only by a creator holding one of the
THREADS_MAX places, on an empty cache, and keeps its stack; a
table lives no longer than its process's last thread, and clone
holds the new thread's place before it makes one). What is proved
under them is threads/thread_alloc_cap.lean's cap on the places.
The panic stays in the C (kva_region_prims.h), the model's dead
branch.
The family at the new size: statements unchanged, 2098 where 256
stood (kva_region, _list, _inv, _step, _tso; the count's two
modules do not name it), no proof line changed. What evaluates
over the pool's size: nothing; the records are counted by lemma
(`nodup_length_le`) and the bounds are symbolic in the walk's
length. Seconds, each module in a full make at two threads, before
and after: kva_region 1.1 and 1.2, _list 3.2 and 3.2, _inv 13 and
9.4, _step 8.9 and 12; the new module 7.7.
What it costs elsewhere (arch/x86_64/INVARIANTS.md, "Constants",
has it too). KVAREGION_MAX = 30 + 7 * KVA_EXTENTS, the section's
proved bound, is 14716 model steps where it was 1822; SECTION_MAX,
the run queue's, is 66. CORE_MAX is at least KVAREGION_MAX, so it
is now the allocator's section that CORE_MAX is, by a factor of two
hundred over the run queue's, and every bound that names CORE_MAX
carries it: scheduler/INVARIANTS.md's wake and preemption bounds
(INTR_OFF_MAX + CORE_MAX + S) and the liveness bounds built on TS +
INTR_OFF_MAX + CORE_MAX + 2 * S, and concurrency/INVARIANTS.md's
wait for a core lock, (number of CPUs) times CORE_MAX. It is not a
term of INTR_OFF_MAX: a core lock's section runs with preemption
off and interrupts on, and no masked stretch takes this lock after
boot (X11d's reading). The pool is 2098 records of 24 bytes: 50352
bytes of kernel
data where it was 6144. The bound is met only by a list of about
KVA_EXTENTS extents below the one wanted, but that list is what
the test makes on purpose: after it, each stack made (five pages)
walks every three-page hole.
For the owner to rule on (not changed here): the section is now a
long stretch with preemption off, which is what delays a woken
thread of higher priority (INTR_OFF_MAX + CORE_MAX + S), and no
pool size mends that, because the walk is the structure's. What I would
propose: the two callers that make all but eight of the runs ask
for one size each (a stack's five pages, a table's three), so give
each a slot arena, a fixed stretch of the area cut into equal
slots with the free slots on a list through an index array (the
thread cache's shape, threads/thread_alloc.lean, already proved):
alloc and free are a pop and a push, a section of about ten steps
whatever is out, nothing to merge, and no record pool at all, the
arena having one slot for each run the caps allow. The sorted list
would stay for the boot's few runs of odd sizes, its pool back to
a number of the order of KVA_RUNS_BOOT, so KVAREGION_MAX would
fall below SECTION_MAX's order. The cost is address space reserved
per kind (THREADS_MAX + KSTACK_BOOT slots of five pages and
THREADS_MAX + 1 of three, 34 MB of the area's 512 GB) and a grain
of the region allocator's size for the arena and its proof. A
balanced tree by address would keep one allocator and make the
section logarithmic, at several times the proof.
Seen on the way, not c20's and not mended: with every one of the
THREADS_MAX places held by a user program's threads the kernel as
built panics, "thread_new: no thread for ephemeral": the boot
exercise's spawner (arch/x86_64/boot/start.c, kthread_spawner)
makes eight threads every thirty ticks and scheduler/sched.c's
thread_new panics on thread_alloc's refusal. user/t_thread.c has
done it since X11c: after its last line ("t: clone at the limit:
EAGAIN") the kernel panics, and test/diff passes because it
compares the "t:" lines only. The owner's: the spawner can take
the refusal, or the kernel's own creators can have places kept
for them; and test/diff could fail a run whose serial log holds
"panic:". t_region stays below the cap (400 processes) so that it
tests the allocator and not this. (The coordinating session has
since cut X13 for it.)
Outside the grain's list, the smallest edits, of added lines:
lakefile.toml and vm/Makefile (the module), the root Makefile,
user/Makefile, user/initramfs.manifest and test/diff/run.sh (the
test), README.md and HACKING.md (the tree's entries), the two
caller lines above, vm/kva_region_count.lean's docstring (what it
said was owed is in), vm/kva_region_sim.py.
(c21, larger model; done, 2026-11-15, at 464d4a3 and 5d19ffc; cut
the same day from c19's owed (1); after c20) select sees
descriptors to 1024. FD_SETSIZE is 1024 on the
reference kernel and select here is cut at SEL_FDS = 128 because
its sets are 16 bytes each in the chunk buffer and
syscall/dispatch.lean proves its copies against that length. The
sets become 128 bytes, the dispatcher's copies and their proofs
follow, a failing line of the differential test first (select on a
descriptor at 500 and at 1023).
(c22, larger model; the owner's order of 2026-11-14, "then the
vnode side of the call layer"; cut 2026-11-15; taken, 2026-11-15;
done, 2026-11-15: g7 at 26442dd, the calls at 81e9648, 640cad3 and
a69fba5; sys_stat, sys_faccessat,
sys_readlinkat, sys_chdir, sys_openat's vnode half, resolve and
start_dir in, sys_getcwd owed; below, "OWED" and "TRUSTED")
The vnode side
joined, as c10, c16, c17 and c18 joined the descriptor side. First
g7 (above, F1b's list): vfs_lookup's and vfs_lookup_root's
references as an operation of files/vnode.lean's test in their
shape (the root from the context, the start or the working
directory, the walk, the root put), with its clauses and windows
by files/vnode_regen.py as X7 left it (the clauses carried: the
windows are minutes now, not the hours g7's text says). Then the
calls that take a vnode (files/vncall.lean's stat, faccessat and
readlinkat; cwdcall.lean's getcwd and chdir; resolve.lean's
start_dir and resolve; opencall.lean's vnode half) simulated onto
vnode.lean's program by c10's construction (the table's check
first, on each call, before any lemma; c10's paragraph says why
the vnode side should be the easier: the test keeps a vnode in the
CPU's hand across operations), so that the vnode count's equation
covers a CPU inside a call and a vnode a call is using is live.
Then, as c18 did, the lock's real bodies and x86-TSO if the same
maps carry them; say what is left if not.
STEP 1 (g7) DONE, 2026-11-15, at 26442dd (the gate whole: make with
no warning and 62 "matches" lines, the boot test, test/diff; its
first run of test/diff differed in one line of t_cow, the reference
kernel's own panic message printed inside it, and the second
passed): files/vnode.lean's test has vfs.c's
two lookups as its thirteenth operation, in place of the walk "from
the hand's vnode, the hand's the root too" that stood in for them.
No emitted byte changed (every "matches" line: the test is not
emitted, and walkS, stepS and the rest are the statements they
were).
The operation (`Vn.lkHead`, then the caller's part): the lookup's
start is the hand's vnode or none; `choose` of which lookup;
vfs_lookup: the root from the context with a reference, or no
context (EPERM, nothing taken), then the walk's start, a reference
to the caller's start or the context's working directory;
vfs_lookup_root: the root mount's root by mount_root_get (a mount
not filled: nothing walked, where the C panics) and a second
reference to it for the start; then, for both, the one walk and the
root's put; then what resolve does after its lookup: the start it
handed in put, and the result into the hand. The context's two gets
are fscontext.c's by contract (a vnode with a reference for the
caller): in this module's test any vnode's count incremented, as a
filesystem's lookup is modelled; fscontext.lean proves the get.
In place and not beside: one copy of the walk, its 152 instructions
24 pcs higher (236..387 to 260..411) with every clause's range
moved by a script and checked instruction for instruction against
the old listing; 403 instructions to 440, fourteen windows to
fifteen. A second copy would have doubled every range of the walk's
clauses; nothing called the old thirteenth operation's shape.
The clauses: `heldL`, a third list beside `heldW1` and `heldW2` (the
root from its get to its put, across the walk; the walk's start
from its get to the walk's first instruction; the root mount's root
read and not yet named), so `walk_result` reads as it did; the
result held, where the answer is zero, from the walk's return to
the hand; `lsHv`, `lsNZ`, `rootNZ`, `startNZ`, `startNZ2`,
`startLs`, `startRt`, and the hand empty at the result's
assignment. `rootHv` (the root is the hand's, borrowed) is gone:
the root is the lookup's own.
On executions first (files/vnode_sim.py, which reads the clauses
from the Lean text): held on 400000 steps of three CPUs and 600000
of four as first written, every new kind of event counted. Found by
the windows, one clause missing (a simulator finds a wrong clause
and never a missing one): `rootNZ` had to reach back over the
start's get, where the start's hold depends on it.
Theorems (files/vnode_inv.lean, SC and x86-TSO; the program is
store-free still): walk_result at the walk's new return, as stated
before; walk_start_held and walk_root_held, which were assumptions
of the walk's callers in vnode.lean's header ("started with a
reference it may consume and a root its caller holds until it
returns") and are now of the lookups' text; lookup_result, where
either lookup returns: answer zero and exactly its result held, one
reference to a vnode not released, or an error and nothing of the
lookup's, the caller's start still the caller's; get_live and
put_live with the lookups' gets and the root's put.
Outside this grain's list, and needed: files/vcount.lean,
vcount_step.lean, vcount_inv.lean, vcount_c.lean and vcount_sim.py
have vnode.lean's round in their program by pc, so their literals
were printed again (645 instructions, 901 over the real lock) and
their pc constants moved by the 37 instructions the round grew;
vnode_gauge.lean gained the local `ls` and the list. No statement of
theirs changed, and files/vcount_sim.py held on the new program.
What stays trusted of the lookups: that `lkHead` is vfs.c's text
(hand-written C, read: six lines each), and vfs_lookup_parent, the
same text but for the walk's want_last. vfs_path_of's loop of
vfs_step is not in the test.
STEP 2, the calls. The construction is c10's with one difference of
kind: every callee that touches a count is given the text
vnode.lean's test has for it, an operation whole (`run j`: a ghost
where that program chooses the operation, the operation's own
statement, ghosts for its three jumps home), so every instruction
that touches memory is a match and the named places are of three
kinds for every call: the choice of an operation and the walk to it
(`glue_go`, one lemma for the fourteen), the choice of which lookup
(`glue_pick`), and after a lookup from no start the test for a start
to put (`glue_noStart`, with one fact of the joined text: the hand
is empty there, `hand_empty`). What a call holds is in the test's
two hands (a call is made with both empty); the callers' own names
for the vnode and the file are assigned from the hands.
The check first, before any lemma and before the operation's shape
was fixed (step 1): a prototype of the joined program for sys_stat
and sys_faccessat over a prototype of the test, the map computed by
walking the two listings together, every instruction a stutter, a
match or one of those kinds at the first run; then the same of all
six calls (4430 instructions) before the simulation was written.
Nothing was refuted on the way. Two things the first sketch had
wrong, found on paper: the callers test errors by value where the
test's `r` is 0 or 1 (the answer handed to the caller is `r` times
an errno); and the modules' own models of the tests and the uses,
loads of answer words nobody writes, would answer zero for ever in
one program from one initial state, so each is a choice.
IN, 2026-11-15: sys_stat, sys_faccessat and sys_readlinkat, with
resolve and start_dir inside each (files/calls_vn.lean, 3031
instructions; calls_vn_tab.lean; calls_vn_sim.lean). Proved, of
every state the joined program reaches, any number of CPUs, SC and
x86-TSO (no plain store: ReachT_storeFree, as vnode.lean's own):
joined, joined_inv, vnode_count, file_count, freed_unnamed,
held_live, and use_live (at each use of a vnode by a call, the vnode
is not NULL, is the one reference in the CPU's hand, and its count
is at least one).
IN, 2026-11-15, at 81e9648: those three; the gate whole.
sys_chdir next (3319 instructions): its vfs_lookup is the lookup
from no start; fscontext_set_cwd is a body of this module's own
vocabulary, the hand's vnode kept elsewhere and the hand put, then
one kept elsewhere taken and put (the test's first, third, second
and third operations): what a context's taking over a reference and
dropping its old one is where the contexts' words are the count
`ext`. No new kind of place and no new lemma.
IN, 2026-11-15, at 640cad3: sys_chdir; the gate whole.
IN, 2026-11-15, at a69fba5 (the gate whole): sys_openat's vnode half
(4370 instructions): the
resolve, the tests, file_open_vnode as the test's fourth operation
(vnode.c's own: the file's reference taken and stored, the file put
if its open refuses), the vnode's put, and fd_install as a choice:
the hand's file given to a descriptor (the sixth operation and the
eighth) or an error and nothing. How the two joins meet in one
sys_openat (files/calls_vn.lean's header, "One sys_openat, two
joins"): files/calls_fd.lean has the statement with the resolve a
choice, the open fd.lean's making of a file and the install
fd.lean's own instructions; this side has the resolve and the open
vnode.c's own and the install a choice. Each proves its module's
count across the call and takes the other's steps as any answer;
they are two programs, not one. Guarantees.lean's memory-safety row
cites freed_unnamed and use_live of this program, SC and TSO.
STEP 3. The lock's real bodies: there is no lock on this side.
vnode.lean takes none, and the three calls into locked modules
(fd_file, fd_install, fscontext_set_cwd) are bodies in vnode.lean's
vocabulary, not those modules' instructions, so there is nothing to
refine. x86-TSO: carried by the family's own map, which is no map:
the joined program has no plain store (prog_storeFree, by
evaluation), so ReachT_storeFree gives calls_tso and
vnode_count_tso, freed_unnamed_tso, use_live_tso.
OWED after this grain, exactly (the first item done since, c23):
- sys_getcwd. Its text passed the table's check with the others
  (4430 instructions, fscontext_cwd as the test's second operation
  and its first, vfs_path_of a choice) and was left out for two
  reasons. Its two stores to the caller's own word `len` are plain
  stores, so with it the program is not store-free and the TSO form
  above is lost for every call; model/Lag.lean's windows do not
  carry it either (the loads of `ext` and of a count that follow
  each store are of words other CPUs write: not stable), though
  nothing loads `len`: what is wanted is a lemma that a store to a
  word no instruction reads can be erased, which model/ has not.
  And vfs_path_of (vfs.c, trusted) takes the root, a reference to
  the vnode and one more a step up its loop of vfs_step, and puts
  them: none of that is in vnode.lean's test, so the join would be
  of getcwd with its use a choice that touches nothing. The first
  is a second program for getcwd alone, or the lemma; the second a
  grain of g7's kind (the loop as an operation of the test).
- The three bodies that are another module's as this one sees it.
  With fd.lean's and fscontext.lean's own instructions in their
  place the calls would be joined to one program of the three
  modules: files/vcount.lean's kind of join first (vnode.lean with
  fd.lean as it has vnode.lean with fscontext.lean; the lookup's
  two context gets are then fscontext_root and fscontext_cwd
  themselves, which wants the root kept across a round's end: a
  second hand in vnode.lean's test), then this construction onto
  it, and then the lock's real bodies and fd_tso's and
  fscontext_tso's footprints are needed, as c18 did.
- vfs_lookup_parent's caller (nothing calls it today) and
  proc/exec.c's and proc.c's vfs_lookup(NULL, ...), calls outside
  the call layer's emitted texts.
TRUSTED still, of what was joined: that `Vn.lkHead` is vfs.c's
vfs_lookup and vfs_lookup_root (hand-written C, read: the statement
assumes of vfs_walk nothing, the walk being vnode.c's own text in
the same program; of fscontext_root and fscontext_cwd, that each
answers a vnode with a reference for the caller, which
fscontext.lean proves of them in its own program); that calls.c's
vn_resolve is resolve and its vnode or NULL; that the tests and the
uses touch no count (the prims headers).
(c23, larger model; cut 2026-11-15 as what c22 owes of the owner's
order, "then the vnode side of the call layer"; taken, 2026-11-15;
done, 2026-11-15: 7a94059, b331efd, e59a913; all three steps, the
third as g7 went; below, "PROVED", "TRUSTED", "LEFT")
sys_getcwd joined.
First the lemma model/ has not: a plain store to a word that no
instruction of the program loads or compare-and-swaps can be erased
(the program with those stores as ghosts reaches, under x86-TSO, the
same states off those words), stated once in model/ so that
ReachT_storeFree's consequences carry to a program whose only plain
stores are of that kind. Then sys_getcwd into files/calls_vn.lean's
family with vfs_path_of a choice, as its text already passed the
table's check, the other calls' x86-TSO forms kept (a second program
for getcwd alone if the lemma does not go). Then, if it goes as g7
did, vfs_path_of's loop of vfs_step as an operation of vnode.lean's
test, so that getcwd's use is no longer a choice that touches
nothing. Say what is left. Not in this grain: the join of the three
modules in one program (c22's second owed item), the owner's to
order.
STEP 1 DONE, 2026-11-15, at 7a94059 (the gate whole with step 2: make
with no warning and 62 "matches" lines, the boot test, test/diff
passing at its first run): model/Erase.lean. The statement was tried
first on executions (model/erase_sim.py: three thousand random
programs of two CPUs, every TSO and SC state by exhaustive search)
and held as cut, with two things to say of its form.
Proved, of a program whose text passes `deadStores W` (every plain
store is to a word of `W`, by name, and no load, fetch-and-add,
compare-and-swap or exchange names one), any number of CPUs:
ReachT_erase (a state it reaches under x86-TSO is, off `W`, a state
its erased program, each store a label, reaches under SC; the
buffers hold stores to `W` only), Reach_erase_tso (and every SC state
of the erased program is such a state), ReachT_erase_iff (so the two
reach the same states off `W`, both under x86-TSO, the erased one
being store-free: ReachT_storeFree applies to it, erase_storeFree),
Reach_off and Reach_erase_sc (the same of the program's own SC
runs), and ReachT_dead, the form a client uses, which is
drf_tso_agree's: for a TSO-reachable T an SC-reachable S of the same
program with T's CPUs, T's contexts and T's memory off `W`.
ReachT_dead_transfer carries an SC theorem that reads no word of
`W`.
What differs from the cut: "loads or compare-and-swaps" is read as
"no instruction but a plain store names the word", since a
fetch-and-add and an exchange return the old value too. And what
differs from ReachT_storeFree, necessarily: T.toSC itself is not
SC-reachable and the buffers are not empty; a word of `W` in T's
memory can hold a value no SC state has at T's pcs (one CPU, two
stores, one flushed: EraseCheck.stale_not_sc, proved), so the
agreement is off `W` only and nothing is claimed of `W`.
STEP 2 DONE, 2026-11-15, at b331efd (the same gate): sys_getcwd is
in files/calls_vn.lean's family by the lemma, not as a second
program. files/cwdcall.lean's getcwdS is the sixth call (4431
instructions; fscontext_cwd the test's second operation and its
first, vfs_path_of a choice into a local of its own so that its
place is told from the other uses', clamp_len its own statement).
The table's check passed as c22 said. Its two stores to `len` are
the program's only plain stores and no instruction names that word
otherwise (prog_dead, by evaluation), so the x86-TSO theorems are by
ReachT_dead: vnode_count_tso, freed_unnamed_tso and use_live_tso
stand as they were stated, word for word. calls_tso does not: it
said the TSO state is SC-reachable with every buffer empty, which
is false of a program that stores; it is now the agreement off
`len` (an SC-reachable state with the same CPUs and contexts and
the same memory off `len`, the buffers holding stores to `len`
only), the strongest of its shape that is true. New: path_live and
path_live_tso, at sys_getcwd's use the vnode used is the hand's, the
one reference the CPU holds, and where it is a vnode its count is at
least one ("not NULL" is not claimed: the model's fscontext_cwd may
answer none, where the C's does not). Guarantees.lean's row cites
them. No emitted byte changed. One thing learned: a region's check
over the whole listing as one `decide +kernel` passed 6 GB where the
family's other regions are in chunks of a hundred; it is in chunks.
STEP 3 DONE, 2026-11-15, at e59a913 (the gate whole, on the tree
pushed, its new modules' .olean files deleted first: make with no
warning and 62 "matches" lines, the boot test, test/diff passing at
its first run): it went
as g7 did, with nothing invented. files/vnode.lean's test has vfs.c's
vfs_path_of as its fifteenth operation (`Vn.pathOf`, on the hand's
vnode): the root from the caller's context with a reference, or no
context and EPERM with nothing taken; `cur`, a reference of its own
to the vnode; until `cur` is the root, one more reference to `cur`
handed to vfs_step, which consumes it, and the parent with a
reference or an error; the parent put where the name is not found
(name_in) or the path does not fit (path_prepend), else `cur` put
and the parent stood on; after the loop, by its test or by a break,
`cur` put and the root put. 440 instructions to 598, fifteen windows
to twenty (vnode_w6, vnode_w7 new). Appended, not in place: the
operations before the lookup keep their pcs, the lookup's and the
walk's go up by one (the chain's test for the thirteenth), and the
step is in the program twice, its second copy 144 pcs after the
walk's with the same clauses at the moved pcs. No emitted byte
changed (the test is not emitted; walkS, stepS and the rest are the
statements they were).
On executions first (files/vnode_sim.py, which reads the clauses
from the Lean text; the scratch copy before any Lean was built): the
invariant held at the first run, 400000 steps of three CPUs and
600000 of four, with every new kind of event counted (the path
asked, with no context, a step up, up through a mount, refused, no
name, too long, one component up, its end). The windows then found
no missing clause; what they found was a limit of the method, not
of the invariant: with the path's holds added to the walk's list
entries, the entry for `w` had fifty-four disjuncts and `simp` no
longer rewrote the pc inside it (the `Decidable` instance of the
rewritten condition is not synthesized at that size, and the
closer's fallback hides it: HACKING's two traps together). So what
vfs_path_of holds is a list of its own, `heldP`, a fourth beside
`heldL`, `heldW1` and `heldW2`, and no entry of those changed.
The clauses: `heldP` (the root from its get to its put; `cur` from
its get to its put, in the loop or after it; the step's copy; the
parent from the step's return with answer zero to its put or to
where it becomes `cur`); the walk's clauses of the step at the
copy's pcs; `rootNZ`, `curNZ`, `wNZ`, `hvNZ`, `vHv` over the
operation; `curV` and `dirCur`, that the two gets are of the
caller's vnode and of the vnode stood on.
Theorems (files/vnode_inv.lean, SC and x86-TSO; the program is
store-free still): path_get_live (its two gets are of vnodes not
released), path_step_held (at every instruction of the step it
calls, the root and the vnode it stands on are vnodes it holds a
reference to, and at the step's first instruction so is the
directory handed in: what vnode.lean's header assumed of vfs_step's
second caller, "called by vfs.c's vfs_path_of with a reference it
may consume and a root that caller holds", is now of that caller's
text), path_result (where it returns the CPU holds its hand's vnode
and nothing else, whichever way the loop was left); get_live and
put_live with the copy's gets and the nine new puts.
Outside this grain's list, and needed, as g7 found: files/
vnode_gauge.lean (`Eqv.heldP`); the vcount family, which has
vnode.lean's round in its program by pc: vcount.lean's and
vcount_c.lean's literals printed again (803 instructions, 1059 over
the real lock, eleven chunks) and their pc constants, with
vcount_step.lean's and vcount_inv.lean's, moved by the 158
instructions the round grew; no statement of theirs changed.
files/vcount_sim.py held on the new program, after one mend of its
own: its event "walk to its end" was at a pc g7 had not moved (384
for 408: a branch of the step's put under a mount, which the runs
reach, so the count was not zero and said nothing of the walk's
end); it is at the walk's return now, and a path event is counted
beside it.
In files/calls_vn.lean's family vfs_path_of's body is that
operation and then any result (4761 instructions; the last
operation has two jumps home where the others have three, and the
lookup, no longer the last, three for its two): getcwd's use is no
longer a choice that touches nothing, and vnode_count covers a CPU
at every instruction of vfs_path_of's loop. path_live stands as
stated.
PROVED in this grain, by name: model/Erase.lean: erase_storeFree,
ReachT_erase, Reach_erase_tso, ReachT_erase_iff, Reach_off,
Reach_erase_sc, ReachT_dead, ReachT_dead_transfer,
EraseCheck.stale_not_sc. files/calls_vn_sim.lean, of the program
with sys_getcwd: joined, joined_inv, vnode_count, file_count,
freed_unnamed, held_live, use_live, path_live, prog_dead, calls_tso
(its new form), vnode_count_tso, freed_unnamed_tso, use_live_tso,
path_live_tso. files/vnode_inv.lean, of the test with vfs_path_of:
inv_step over 598 instructions and every theorem it had, with
path_get_live, path_step_held, path_result and the last two's TSO
forms.
TRUSTED still: that `Vn.pathOf` is vfs.c's vfs_path_of (hand-written
C, read against it: the statement assumes of vfs_step nothing, the
step being vnode.c's own text in the same program; of
fscontext_root, that it answers a vnode with a reference for the
caller, which fscontext.lean proves of it in its own program; of
name_in and path_prepend, that they touch no count); that the vnode
vfs_path_of is asked about is one its caller holds (in the joined
program it is the hand's, and may be none where the model's
fscontext_cwd answers none); c22's list otherwise as it stands
(`Vn.lkHead` is vfs.c's lookups; vn_resolve; the tests and the uses
touch no count). And of the word `len`: nothing is proved of its
value under x86-TSO, by design (model/Erase.lean's header); under
SC files/cwdcall.lean's getcwd_tr has it.
LEFT: the join of the three modules in one program (c22's second
owed item, the owner's to order), with which fscontext_cwd,
fscontext_root, fscontext_set_cwd, fd_file and fd_install would be
those modules' own instructions and "not NULL" at getcwd's use a
theorem; vfs_lookup_parent's caller and proc/'s vfs_lookup(NULL,
...); the path's text in vfs_path_of (name_in, path_prepend,
path_root, path_out: bytes, not references) is not modelled;
tools/sim_mutate_report.md's counts for vnode_sim are of the
program before this grain and want a rerun and a rereading
(`python3 tools/sim_mutate.py --all --write`; g7 left them so too).
COMMITS: 7a94059 (the lemma), b331efd (sys_getcwd joined), 0acc6c0
(PLAN), e59a913 (vfs_path_of an operation of the test).
(X15, smaller model; cut 2026-11-15 as what g7 and c23 left of the
mutation report; taken, 2026-11-15) tools/sim_mutate_report.md's `vnode` section is of
files/vnode.lean's test before the lookups and vfs_path_of were its
operations (403 instructions, now 598). Run the harness on `vnode`
alone, as G3 did for `tty_rw` (the other sections as they are, so
that the next `--all` matches its counts), with files/vnode_sim.py's
workload reaching the new operations; read every survivor the
report's way, by rule where a rule settles it and by hand in
tools/sim_mutate.py otherwise; write the section, its budget, its
row of the counts and any gap. A gap (no clause states the property
a change breaks) is written down with the property and the pcs, not
mended: files/vnode*.lean are not edited.
(X14, smaller model; taken, 2026-11-15; the owner's order of
2026-11-14, "the
dispatcher and calls_fd_tab by the build method": c21 did the
dispatcher's, 235 s to 110) files/calls_fd_tab.lean (204 s in the
last clean build), calls_fd_inv_tab.lean (98 s) and calls_fd_tso
(104 s): their `simOK` checks in chunks by index, made linear by
model/Trie.lean as X7 made files/fd_inv.lean's (`all_simAt`,
`rmap_eq`, `all_range'_seq`: "a ten-line change", X7's "Left
alone"). Statements unchanged; seconds and peak memory before and
after; lands only if a third faster.
DONE, 2026-11-15: 8278094 (statements unchanged, no emitted byte,
the axiom pins as they were; the gate whole on the tree pushed: 62
"matches" lines, no warning, the boot and differential tests PASS). Profiled first, each module: the
kernel was all of it (calls_fd_tab 263 of 266 s), and the chunks
grew with their first pc (all_chunk0 2.3 s, all_chunk13 35 s;
calls_fd_inv_tab's 0.6 to 5.5, calls_fd_tso's 0.7 to 6.3): the walk.
calls_fd_tab: the two families of chunks down the listing
(`all_allAt`, `all_absAt`, the checks at an instruction written out
beside the old ones) and the pc map from a trie (`mT`, `m_eq`).
calls_fd_inv_tab already ran down its chunks; what was left was
`rc`'s map, two walks into `phiC`'s rows, and `matchOK`'s read of
the abstract program, `CallsFd.progL[rc.φ p]?`, up to 1477 steps:
both from tries (`rcT`, checked a row at a time, `rc_eq`; `pT`, a
`Tr Instr` from progL's lines, read through `matchG`, a copy of
`matchOK` with the lookup a function, `matchOK_eq`). calls_fd_tso:
the composed map from the two (`mcF`, `mc_eq`). Each module alone,
cold, `lean` as lake runs it, two threads, this container: seconds,
peak resident GB, .olean MB, before and after:

    module                     s before  after   GB         MB
    files/calls_fd_tab            266      57   3.89 1.44   6.2  9.2
    files/calls_fd_inv_tab        120      68   1.96 1.96  15.2 23.5
    files/calls_fd_tso            120      32   1.61 0.94   7.3  7.6
    together                      506     157

(The brief's 204, 98 and 104 were the last clean build's; this
session's first full build had 271, 116 and 130.) Left: in
calls_fd_inv_tab, `progR_eq` (the compiled program against its
literal, 13.6 s) and its peak, which is that evaluation's; in
calls_fd_tab, `matchOK`'s read of fd.lean's 806 instructions, which
`matchG` and a trie of `Fd.progAL` would take (its last chunks are
5 s where its first are 1.5). HACKING.md, "Slow step theorems",
has the two new walks and their remedy.
poll's and select's bodies stay last, through the coordinating
session.
STEP 2, where the sets live, chosen 2026-11-15 before anything is
built on it: in the pack area of the thread's exec buffer
(threads/thread.h, exec_buf::pack), its first 7 * SEL_SET_BYTES
bytes: three sets in, three out, 128 bytes each, and the time left
in the seventh's first sixteen. What was found. The chunk buffer is
not a frame: the exec buffer is one frame and the chunk buffer is
EXEC_BUF_CHUNK = 256 bytes of it (SYS_WRITE_MAX, the file layer's
chunk), which held seven sets of 16 bytes (112) and cannot hold six
of 128 with the time (784). Nothing else uses the chunk buffer
during a select (no file's poll operation moves a byte); the room
is all that is missing. The frame's other parts: the path (256),
the pack's offsets (128), the scratch area (512: the dispatcher's
copies pass each set through it, one at a time, so it is in use),
and the pack, 2936 bytes, which execve fills with the argument and
environment strings and nothing else touches. The pack is idle
outside execve: exec_begin resets `used` before the first string
and execve reads only what that same call packed, so what a select
leaves there is never read; a thread is in one system call at a
time and the buffer is the thread's own. The choices were: (a) the
pack, as taken: no size and no offset in threads/thread.h changes,
no call can newly fail; (b) the chunk buffer grown to 1024 bytes out
of the pack: execve would lose 768 of its 2936 bytes of strings
(E2BIG sooner), a change to another call's behaviour; (c) a second
frame a thread: 4 KiB for every thread, and thread_alloc_unit.c's
storage, outside this grain; (d) kmalloc of the sets a call, as the
reference kernel does beyond 256 bytes of stack: ENOMEM where select
has none now and a sleep on the slab's lock before the wait. The
header named: threads/thread.h, a comment's lines on `pack` (it also
holds a select's sets); no field, size or offset changes. The
dispatcher is not touched by the choice: its copies are to and from
the scratch area, `n` bytes with n at most SEL_SET_BYTES = 128
where 16 stood, and 128 is within SCRATCH_LEN.
DONE, 2026-11-15: 464d4a3 (dispatch.lean's step theorem made
faster, statements unchanged) and 5d19ffc (the sets, the test, the
documents). The gate was whole on each tree (make with no warning
and every "matches" line, the boot test, test/diff under X13's
check: t_poll 43 lines agree where 27 stood, the others as they
were; no panic line in this kernel's serial output of t_poll).
The judge first: user/t_poll.c (select's owner) gained sixteen
lines: a pipe's ends at 1023, 500 and 128, empty, readable and
writable, by select, pselect, poll and ppoll; three sets at once
with nfds 1024; nfds 2048 over sets that long, a bit at 1023 and
one at 1500, by select and by pselect6; nfds 1025 and INT_MAX over
sets of 128 bytes that end where the mapping does; a descriptor
not open at 500; a wait at 1023. On the tree before, against the
reference kernel, every one differed in what select and pselect
answered (0 ready and the bit left set, the wait never ending) and
agreed in what poll and ppoll answered; all agree now.
What the reference kernel does with nfds, measured by a probe that
is not in the test (a bit for a descriptor not open at 40, 100, 300
and 600, nfds 1024): it cuts nfds to the size its table has grown
to, and from there up a bit is neither read nor written. Fresh,
only 40 is EBADF (64 slots); with 70 open, 40 and 100 (128); with
130 open, and after it is closed, the same and 300 is still ignored
(256); after 400 was open, 300 too (512); after 1023 was open, all
four (1024); a forked child is back to 40 alone. Above 1024 it is
the same rule: nfds 2048 with 1023 open reads and writes 128 bytes
and leaves the bit at 1500 as it was. So select's cut here is
FD_MAX: the rule is "the table's size", and this kernel's table has
one size, 1024, which is where the reference kernel's ends once a
descriptor that high has been open and is its FD_SETSIZE. The test's
lines run with 1023 open, where the two agree. What differs, and
syscall/ABI.md says: a bit for a descriptor not open, from the
reference kernel's current size up to 1023, is EBADF here and
ignored there. It did already below 128 (bits 64 to 127 in a fresh
process); it now does to 1023. Matching it wants the size a table
has grown to, which is c19's owed (2), a size word in fd.lean's
model, and not a constant select can pick.
poll and ppoll: no bound the table's growth left behind. A pollfd
may name any descriptor the table holds (the lines at 128, 500 and
1023 agreed before the change). Their bound is the count,
POLL_MAX_FDS = 64 pollfds, EINVAL above it where the reference
kernel's is RLIMIT_NOFILE; it was 64 when the table was 128 and is
the scratch area's 512 bytes, not the table.
The sets: SEL_SET_BYTES = FD_MAX / 8 = 128 bytes each, in the pack,
as STEP 2 says; SEL_FDS is gone and select's cut of n is FD_MAX.
files/calls.c changed in the macros that place the sets, the cut
and their comments; the scans, the wait and poll's body are as
they were. dispatch.lean: the primitive's answer is drawn below
SEL_SET_BYTES + 1 where 17 stood (pc 870, the constant now a
symbol) and the clause for 871..943 is n <= 128; the six sites'
clauses already asked n <= SCRATCH_LEN. Every theorem of
dispatch.lean, dispatch_copy.lean and ucopy_sites.lean was rebuilt,
statements unchanged but for the constant, no proof line changed,
no statement refuted; dispatch.c and ucopy.c did not change by a
byte (the bound is in a call's model, which prints nothing), so
the root Guarantees.lean's rows, which name no constant, stand.
dispatch.lean's seconds (step 3; the module alone in a make at two
threads on a four-core cloud container): 235 before, 110 after
464d4a3, 98 at the new bound. The profile of the old proof (two
windows alone, `-Dprofiler=true`): 7.7 s for pcs 32..63 and 13.6 s
for 864..895, the difference the walk down prog_eq's listing to
the pc, a third of the module, in `simp` and again in the kernel.
Two changes, each generated by syscall/regen_proof.py: a window
cuts its thirty-two instructions out of the listing once (`textN`,
a definition whose value `simp` computes; `window_get`) and its
closer walks those; and a step that goes only to pcs where no
clause of the invariant is in force (568 of the 1023 instructions:
the tests of the call's number, the calls that take numbers) is
`step_quiet`, a `decide` of a Bool on the window's text, the
instruction not evaluated and the old invariant not opened.
`quiet` is the clauses' antecedents as a Bool, written by the
script from InvCpu's text, and `InvCpu_quiet` proves it is those
antecedents. HACKING.md, "Slow step theorems", has the recipe. What
the 98 s are now: the 455 pcs that end inside a clause's range, a
quarter of a second each, half of it the kernel checking the cut
of 119 clauses; model/Clause.lean's carry would take that, at the
cost of the invariant stated a second time as data.
Outside the grain's list, the smallest edits: HACKING.md (the
recipe and the table's line), syscall/dispatch_prims.h (the
comment on sys_select_len's answer), threads/thread.h (the comment
STEP 2 names).
Owed. (1) The reference kernel's cut of nfds by the size its table
has grown to, with c19's owed (2). (2) poll's count: POLL_MAX_FDS
is 64 and the reference kernel takes RLIMIT_NOFILE pollfds, 8192
bytes at 1024, which neither the scratch area nor what is left of
the frame holds; they would go through the scratch area in pieces,
as a long write goes through the chunk buffer, with the dispatcher's
two copies become loops and their sites proved as getrandom's is.
(3) select's and poll's bodies from Lean, now read: four pieces.
The lengths and the cut (select_bits, sys_select_len): arithmetic,
a triple each, and with it sys_select_len's answer at most
SEL_SET_BYTES is a theorem where dispatch.lean draws it by
`choose`. The scans (poll_scan, select_scan): fdcall.lean's shape,
get, use, put, inside a loop over thread-owned bytes (the pollfds
in the scratch area, the sets in the pack as arrays of the model),
by model/Seq.lean's triples: each reference taken is put before
the next, EBADF returns holding none, and a bit is set in a set
out exactly when it was named in and its file's poll operation
answered; the operation is a call through file_ops, a primitive
with the contract files/INVARIANTS.md gives it. The wait
(poll_core's and sys_select's loop over poll_seq, the scan and
poll_block): no lost wakeup against scheduler/pollwait.h, which is
trusted C itself, so its sequence and queue want a model first,
as the terminal's and the pipe's waits have (ldisc_wait.lean,
pipe_wakeup.lean). The time (timeout_ticks, time_left_set,
poll_deadline and the restart's sleep_deadline): arithmetic over
64-bit words with the ticks as a clock, the least urgent. The
first two are a grain of fdcall's size each; the wait is the
larger one and is the pollwait row's.
Not F1b's, seen on the way: test/diff's reference side sometimes
prints the kernel's own line (a segfault notice, a panic) inside a
test's line (t_abi line 34, t_cow line 16), and the comparison fails
on it; a rerun passes.

The pipe's row (files/pipe.c, taken by M2b's session), Owed, in order
(grains; each is one session's; written 2026-11-12 at the wind-down,
at dbf5cb5). What is in: files/pipe.lean is the program (366
instructions, over the lock's specification `absAcquire`,
`absRelease`, the wait a loop on a sequence word) and four layers of
its invariant are theorems of every reachable state, sequentially
consistent: pipe_lock.lean (`pipe_mutex`), pipe_safe.lean
(`touch_live`, `counts_exact`, `free_alone`), pipe_bytes.lean
(`ring_clean`, `read_bytes`, `write_bytes`, `hist_stable`,
`write_atomic`), pipe_wakeup.lean (`no_lost_wakeup_reader`,
`_writer`, `eof_exact`, `epipe_exact`, `poll_read`, `poll_write`);
`all4_reach` gives the four invariants together. files/pipe_sim.py
checks every clause by pc on executions. files/pipe.c is still the
trusted C, mended by hand (the pin). The way a layer was built, for
whoever adds a fact: a structure of facts guarded by pc ranges; a
Bool check per instruction and `decide +kernel` over the program
(`quiet3_table`); a case each for the rest, closed by a macro that
opens the CPU's facts at the pc (`ropen`, `rclose` in
pipe_ring_step.lean; `wstd`, `wclose` in pipe_wake_step.lean). g1,
g2 and g3 can run side by side; g4 and g5 side by side with them; g6
after g2; g7 after g6; g8 alone.
(g1, smaller model, by imitation; alone; done, 2026-11-12, 8641ea3) The debt of a wake is paid.
Append to files/pipe_wakeup.lean: for a reachable `s`, a CPU `k` with
`oweR (s.cpu k) P`, and any `v`: after `step prog s k v`, `oweR` of
`k` and `P` still, or `rseq P` is one more, or `k` is the one to free
`P` (`(view _).fr = P`); the same of `oweW` and `wseq`. About twenty
pcs (197 to 200, 282 to 295; 81 to 83, 222 to 236), each by
`Model.step_exec` and the instruction facts `ii229` ... in
pipe_wake_step.lean; imitate `WI.s291`, `WI.s292`, `WI.s286` there
(the tests on `last` and `rdr` use `(hJ.loc k).last0`, `.rdr0`,
`.rdr1`). Check: `lake build files.pipe_wakeup`, no sorry, the
`#print axioms` guard unchanged.
(g2, smaller model, by imitation; alone; done, 2026-11-12, 2fe4f87) The reference kernel as the
pipe's oracle. Add cases to user/t_file.c (its existing pipe cases
are the model; user/t_cow.c line 110 has two pipes and a fork): a
write of 5000 bytes read back in three reads, the bytes in order
across the ring's wrap; read returns 0 after the last write end
closes with bytes drained; write with SIGPIPE ignored returns EPIPE
after the last read end closes; O_NONBLOCK read on an empty pipe and
write on a full one return EAGAIN; poll on each end reports POLLIN,
POLLHUP, POLLOUT, POLLERR in the four states. No kernel change.
Check: `test/diff/run.sh build/kernel.bin t_file` PASS (the lines
equal the reference kernel's).
(g3, smaller model, by reading; alone; done, 2026-11-12, 4f85091) Whether the pipe's x86-TSO
form is fd_tso's. Read files/fd_tso.lean (`Pend`, `own`,
`drf_tso_foot`) and model/DRF.lean's `Footprint`, and list in
files/INVARIANTS.md, under the pipe, which of the pipe's words are
written only by instructions that drain the buffer (`rseq`, `wseq`,
`plive`, `boxr`, `boxw`, `owner`: fetchAdd, cas, xchg) and read
outside the lock (the wait's loads of the sequence word at pcs 101,
107, 167, 173), and whether `Footprint` admits a word that is only
ever written by a draining instruction and loaded unlocked. No Lean
changes. Check: `make -C files check`. The answer sizes g4b.
Answered (files/INVARIANTS.md, under the pipe): yes, fd_tso's form
fits as it is. The draining-only words (those six, and `current` and
`state`) stay out of `prot`, where `Footprint` asks nothing of them,
and fd_tso's `unprot_tso` is their theorem; the waits' unlocked loads
need nothing. `Pend` is three pieces in fd_tso's manner: a section's
pipe cells, a CPU's own `rbuf` and `wbuf`, and the maker's six
stores, pending to its next read-modify-write, by a state fact as
fd_tso's `Sole` (pipe_life.lean's `alone`), not by pc. So g4b is a
smaller model's, by imitation of fd_tso, over `prog` now or `progC`
after g4. A TSO run of the program (scratch, not kept) agreed.
(g4, LARGER model: a simulation over 366 instructions and the lock's
bodies, where the pc map and the chunks of `decide` need judgment)
The four layers of the program as the C has it. New
files/pipe_c.lean, in files/vcount_c.lean's manner (model/Refine.lean,
a pc map, `sim_ok` by `decide` in chunks as files/fscontext_inv.lean's):
`progC := compile (test adaptive's acquire and release) 0`, every
state it reaches projects to one `prog` reaches, and the theorems of
pipe_safe, pipe_bytes and pipe_wakeup restated of `progC`. Check:
`lake build files.pipe_c`, no sorry.
(g4b, LARGER model unless g3 says fd_tso's form fits as it is; after
g3; done, 2026-11-12, f8a299f) files/pipe_tso.lean: the footprint form of model/DRF.lean for the
pipe (a pipe's cells are its lock holder's, its maker's or its
freer's: pipe_ring.lean's `act`, `foot`, `act_excl` are the
sequentially consistent statement of it), so the theorems hold on
x86-TSO. Imitate files/fd_tso.lean. Check: build, no sorry.
Landed (files/pipe_tso.lean, of `prog`, the lock by its
specification): `pipe_tso`, every TSO-reachable state drained is
SC-reachable, so every theorem of pipe_safe, pipe_bytes and
pipe_wakeup holds of it; `pending_tso` (a buffer holds its section's
pipe's cells, its own rbuf and wbuf, or the cells of a pipe it is
alone with: the allocator's stores, pending to its next
read-modify-write); `unprot_tso`; `touch_live_tso`, `free_alone_tso`,
`no_lost_wakeup_reader_tso` and `_writer_tso` with plive, the boxes
and the sequence words read from memory. The maker's window needed one
fact the SC layers had not stated, `flow` (no step makes a stake but
from a stake, a box or an unallocated pipe), proved by a check of the
text and sixteen pcs by hand. Of `progC` once g4 lands: the same
footprint through g4's pc map, as fd_tso does.
(g5, LARGER model: it joins two proofs) The wait as the sleep queue's.
pipe.lean's `waitBody` is "loop until the sequence word is not `sq`";
the C calls sleepq_wait with the word and `sq`. State and prove, from
scheduler/sleepq*'s theorems (decision 12, the queue's third client),
that sleepq_wait returns only so, and that `pipe_wake` (a fetchAdd
then sleepq_wake_all) wakes whoever sleeps on the channel; then
`no_lost_wakeup_*` with g1 says a sleeper whose condition is true is
woken. Check: build, no sorry.
(g6, smaller model, by HACKING's module recipe; after g2; done, 2026-11-12, 88a6f17) The pipe
emitted. New files/pipe_gen.lean in files/fd_gen.lean's shape (a
`Ctx`, an `Fn` each for `read`, `write`, `release`, `readPoll`,
`writePoll` of pipe.lean, not `test`; ghosts emit nothing); trusted
and named in arch/x86_64/INVARIANTS.md with an axiom line each:
files/pipe_alloc.c (`allocBody`: a frame, the ring, the counts) and
files/pipe_prims.h (the copies between the ring and the caller's
buffer that `rbuf`, `wbuf` stand for; `pipe_wake`; the wait).
files/pipe.c becomes the emitted text; files/Makefile gets the
"pipe.c matches pipe.lean" line. One behaviour changes and ABI.md
says so: the program waits for room for the whole of a write of at
most PIPE_BUF where today's C puts in what fits. Check: the whole
gate (make with every "matches" line, test/boot/run.sh,
test/diff/run.sh with g2's cases).
Landed: files/pipe.c is emitted from the five operations by
files/pipe_gen.lean (imports pipe_tso, so every layer), checked by
files/Makefile's "pipe.c matches pipe.lean"; files/pipe_alloc.c
(pipe_create, pipe_free, the two file_ops tables, which pass
`f->priv` and `f->flags & O_NONBLOCK`) and files/pipe_prims.h (the
struct, the channels, pipe_wake, pipe_sigpipe, PIPE_SIZE and
PIPE_BUF asserted 4096) are trusted, an entry each in
arch/x86_64/INVARIANTS.md. The gate passed whole, the differential
test included, with no difference from the reference kernel (g2's
non-blocking fill writes 1024 at a time, so the whole-write rule
changes none of its lines). Left stale, outside the grain's files:
pipe.lean's docstring still says nothing is emitted (an edit there
rebuilds every pipe module), and HACKING.md's "What builds what" does
not list pipe.lean under files/Makefile.
(g7, smaller model, by imitation; after g6; taken, 2026-11-12,
stopped (below) and replaced by g7a and g7b; the ruling "of up to
PIPE_BUF through a staging buffer" below) files/rw.lean: the chunk a
stream pipe is handed is PIPE_BUF, through a staging buffer of that
size, where it is SYS_WRITE_MAX, 256, today; a differential test of
two writers each writing 4096-byte records of one letter, the reader
finding no record mixed (add to user/t_file.c); and tell the
coordinating session the constant and the site if the dispatcher's
proof carries SYS_WRITE_MAX there (S1b changes it). Check: the whole
gate.
Stopped, 2026-11-12, nothing changed: three things the grain needs
are outside files/rw.lean and one is an invention, not an imitation.
(1) Where the staging buffer of PIPE_BUF lives. The chunk buffer is
256 bytes in the exec buffer (threads/thread.h, struct exec_buf),
which is one frame and full. (2) How it is filled from user memory.
The one copy-in site is syscall/ucopy.lean's `vfs_copy_in_chunk`,
proved with the cap SYS_WRITE_MAX; it panics above that. (3) How
rw.lean tells a stream pipe from any other file. It has no primitive
that says so, and vfs.c's `file_write_chunk` panics above
SYS_WRITE_MAX. Options for (1): (a) a stage frame per thread, kept
with the unit as the exec buffer and FPU area are
(thread_alloc_unit.c, a new FRAME_OWNER_, a field of struct thread
placed so that no offset moves), filled by a second ucopy.lean site
`vfs_copy_in_stage` with cap PIPE_BUF (the chunk copy imitated at a
second cap), and handed over by a vfs.c `file_write_stage` beside a
`file_is_pipe(f)` test; costs a frame per thread. (b) A frame taken
and freed per write to a pipe in vfs.c: no memory per thread, but
the write either fails for memory where Linux's does not, or falls
back to 256-byte chunks and loses atomicity. (c) 4 KiB on the 16 KiB
kernel stack, on a path that sleeps. Recommended: (a). It is a grain
for syscall/ucopy* and threads/ plus vfs.c, with rw.lean's write loop
after it. The dispatcher does not carry SYS_WRITE_MAX to the write
site: its write hands the whole checked range to `vfs_write_user`
(dispatch.lean, `rangeCall`), and its SYS_WRITE_MAX is getrandom's
`chunkLoop` alone. S1b has nothing to change there.
DECIDED by the owner (2026-11-12, about 19:40 UTC): none of (a) to
(c) as put. The stage is a frame taken for one write and given back
at its end: no frame per thread, and a thread holds one only while
it is inside a pipe write of more than SYS_WRITE_MAX bytes. The
locks allow it: a pipe is FILE_STREAM, so calls.c's pos_lock is not
taken; the copy from user memory comes before the pipe's lock, under
which nothing is taken; frame is a leaf below files
(concurrency/LOCKORDER); frame_alloc returns FRAME_NONE and never
waits; and a write interrupted asleep returns ERESTARTSYS through
the write path, which has the exit to free at. As grains:
(g7a, smaller model with care; after g6; done, 2026-11-12, 5a105dc) The staged write. Files:
syscall/ucopy.lean (a second copy-in site, `vfs_copy_in_stage`, the
chunk copy imitated at the cap PIPE_BUF, into a frame's bytes),
files/vfs.c and vfs.h (trusted: `file_is_pipe(f)`, and
`file_write_stage` handing the pipe one piece of up to PIPE_BUF),
memory_management's owner list (a new FRAME_OWNER_STAGE),
files/rw.lean (the write loop), user/t_file.c, syscall/ABI.md.
Change: a write to a stream pipe of more than SYS_WRITE_MAX bytes
takes one frame before its first copy; each piece of up to PIPE_BUF
is copied in whole and handed to the pipe as one piece; the frame is
freed on every way out (done, a fault in the copy, an error or
ERESTARTSYS from the pipe). No frame: ENOMEM if nothing was
written, else the count so far. Writes of at most SYS_WRITE_MAX go
as today, with no frame. First a simulator of the loop that counts
frames taken and freed on every exit, with a mutant that skips one
free failing. Check: the whole gate; the differential test of two
writers each writing 4096-byte records of one letter, the reader
finding no record mixed; and what the reference kernel returns when
its pipe write cannot get a page, cited from its source or tested,
in ABI.md. If the write loop's proof does not go through by
imitation, land the simulator and the trusted helpers, say what is
missing, and stop.
Landed (g7a): files/rw.lean's write loop is the staged write: a
write of more than SYS_WRITE_MAX to a pipe (`file_is_pipe`) takes a
frame (FRAME_OWNER_STAGE) before its first copy, ENOMEM with nothing
written when there is none, moves pieces of up to PIPE_BUF through it
(`vfs_copy_in_stage`, then `file_write_stage`), and gives it back at
the loop's one way out; any other write goes through the chunk buffer
as before. Proved: `copy_within` on the new program (99
instructions, three windows), and `copy_stage_within` (at the
stage's copy `i + k ≤ n`, `k ≤ PIPE_BUF`, `SYS_WRITE_MAX < n`);
syscall/ucopy.lean's eleventh body `vfs_copy_in_stage` with
`stage_within` and `calls_stage`, kept out of `sites`. The
simulator, files/rw_sim.py, reads rw.lean's literal and counts frames
taken and given back on every exit (done, short, fault, error, no
frame, on both paths), about a second, last line "200 runs of 200
writes: 0 failed; exits {...}"; `--all-mutants` (the free skipped,
the stage's fault or error leaving past it, a short write asking for
the stage) fails each. Trusted, an entry in arch/x86_64/INVARIANTS.md:
vfs.c's `file_is_pipe` (FILE_STREAM and no vnode) and
`file_write_stage`. Linux's answer without a page is its
pipe_write's `ret ? : -ENOMEM` (fs/pipe.c, v6.12), cited in
syscall/ABI.md. user/t_file.c's two writers of sixteen 4096-byte
records each: no record mixed on either kernel (the same build with
the old rw.c mixed all 32: the test bites). The gate passed whole.
Owed, outside the
grain's files: syscall/ucopy_sites.lean's join of the stage's copy to
the dispatcher's write (a row like chunk_copy_in through
`copy_stage_within` and `stage_within`), and rw_sim.py's line in
HACKING.md's list of simulators.
(g7b, smaller model; after g7a; done, 2026-11-12, 152d695) The frame's ledger as a theorem:
every run of rw.lean's staged write frees the frame it took exactly
once, in the form memory_management/page_alloc/frame.lean's
conservation is stated for its other owners. Check: build, no sorry.
Landed (g7b, 152d695): files/rw_ledger.lean, proof only, named in files/Makefile's
lake line beside rw_gen. The ledger is rw.lean's ghost `held`, read by
pc as frame.lean's clients read theirs: `LedgerCpu` holds in every
reachable state of any number of CPUs (`ledger`; x86-TSO `ledger_tso`,
the program being store-free). It says `held` is 0 up to the take
(`take_fresh`: no take while a stage is held), and 1 exactly while
the take's frame is held, through every way out of the loop. It is 1
with `fr ≠ 0` at the free (`free_holds`), 0 at the result (`returned`)
and never above 1 (`held_le_one`). `held_writes` and `fr_writes` check
the listing: only pcs 43 and 93 assign `held`, and only 35 and 41
assign `fr`. Two windows, under a minute. Left stale, outside the
grain's files: HACKING.md's "What builds what" does not list
rw_ledger.lean under files/Makefile.
(g8, smaller model, by imitation if a model is found, else LARGER;
alone; done, 2026-11-13, 8e50e25) A bound on the pipe's lock section as a symbolic constant.
Find how files/fd.lean or files/rw.lean states its section's bound
(INVARIANTS.md, "Bounds are symbolic constants"), and state the
pipe's the same way: the longest path from an acquire's exchange to
the release is the copy loop's PIPE_SIZE turns plus a constant
(pcs 65 to 82, 138 to 199, 219 to 255). Check: build, no sorry.
Landed (g8, 8e50e25): files/pipe_bound.lean, proof only, named in
files/Makefile's pipe lake line and in lakefile.toml. The model is
the slab's (slab_thm.lean, `section_boundedA`), not fd's or rw's,
which state none: `section_bounded`, from a reachable state, a run
of one CPU alone through which it is `holding` (pipe_lock.lean: the
acquire's successful exchange to the release) to an end where it
holds still is at most PIPE_MAX = 22 + 6 * PIPE_SIZE of its own
steps. The bound counts the section's own steps; the lock's waiting
is before `holding` and is not counted. Proved by a ranking
(`prank`, `rank_dec`, `rank_le`): a constant per pc outside the copy
loops, checked on the program's text (`const_table`, decide
+kernel), and at the 27 pcs of the loops and the loads before them a
case each, from pipe_ring.lean's facts and the clean ring's length
at the read's load. The write's section is the longest, 22
instructions and at most PIPE_SIZE turns of six (`k <= room <=
PIPE_SIZE`); the read's is at most PIPE_SIZE turns of five (`got <=
ln`, the length where the ring is clean). The pcs: pipe.lean is
unchanged since 7a1a9f1 (2026-11-12, 03:59; g6 emitted it as it was,
g7a changed rw.lean, not this program), so the grain's pcs are the
program's. Where they differ from what holds: "219 to 255" is two
sections of the read end's close, 219 to 233 and 248 to 255, with
the wake and a second acquire between them (234 to 247) outside the
lock; and the sections the grain's list leaves out are bounded too
(the read's other exits 87 to 99, the write's 149 to 165, the write
end's close 276 to 290 and 305 to 312, the polls, and each
acquire's test and jump into its section). Of `prog`, the lock by
its specification: the slab's second half, the same of the program
with the lock's real bodies through the pc map (`run_refines`),
waits for that program (g4, files/pipe_c.lean, not written). The
root INVARIANTS.md names no section bound (SLAB_MAX is in
memory_management/INVARIANTS.md), so PIPE_MAX is named in
files/INVARIANTS.md under the pipe, as SLAB_MAX is under the slab.
V1's row (copy-on-write, item 9's open part), Owed, in order (grains,
written 2026-11-12 at the wind-down; each is one session's). In:
vm/cow.lean's program and its invariant of every reachable state, SC
(vm/cow_inv, cow_lem, cow_step, cow_thm), x86-TSO (vm/cow_tso), the
lock's real bodies (vm/cow_ref, SC), the link to tlb.lean with the
fifth statement (vm/cow_tlb, SC); vm/space's step windows are modules.
Nothing is emitted from the model: vm/space.c's fork, fault and
shared unmap are still trusted. Two things any grain here must know.
A change to a clause of `CpuOK` in vm/cow_inv.lean is three edits:
the clause, its mirror in vm/cow_prog_sim.py (`clauses`; run the
script, it must print `ok`), and `python3 vm/cow_lem_gen.py`, which
rewrites `CpuOK.frame` and `CpuOK.write` in vm/cow_lem.lean; then
`lake build vm.cow_tlb vm.cow_tso vm.cow_ref` (about 35 on the
table's scale, vm/cow_step is the cost). And a step case that ends
with only "declaration uses sorry" is a missing clause (HACKING,
"Rules that follow").
(g1, smaller model, by imitation; alone; DONE 2026-11-12, 8d9688d) The concrete program under
x86-TSO. New vm/cow_ref_tso.lean in vm/space_tso.lean's shape, over
vm/cow_ref.lean's `progC` and `rmap`: the sections by `rmap.φ` (the
abstract ranges are vm/cow_tso.lean's `SecB`), the access table at
abstract pcs (loads of `pte`/`prm` at 27, 56, 61, 97, 127, 129, 178,
stores at 29, 30, 65, 99, 100, 136, 147, 151, 152, 181, each
`Ref.at w (.var "e")`), the footprint's facts through `refines`
(`eE`, `vaR`, `Inv.lock_excl`), and whatever space_tso.lean does for
the lock's own words, done the same way. Statement: `cow_c_tso :
ReachT progC (initT n) T → Reach progC (init n) T.view ∧ BufIn Pend
T`, and `count_mappings_c`, `writable_single_c`, `mapped_live_c` of
`T.view`. Check: `lake build vm.cow_ref_tso`, no sorry; add the root
to lakefile.toml and the name to vm/Makefile's lake line.
Landed as stated (vm/cow_ref_tso.lean, namespace VM.Cow.RefT): the
sections `SecC` are `SecB` at `rmap.φ`; beside `cow_c_tso` and the
three of `T.view`, `cow_buffers_c_tso` (nothing buffered outside a
section, a lock body included), `cow_mutex_c_tso` and
`cow_owner_c_tso` (the owner word in `T.g` names the holder), as
space_tso.lean does for the lock's words: no plain store but to
`pte`/`prm`. vm/cow_ref.lean's docstring still calls this owed (not
the grain's file; a one-line fix for whoever next edits it).
(g2, smaller model, by imitation; alone, beside g1; DONE 2026-11-12, 1640047) The unmap's
cleanness. vm/cow_tlb.lean has `fault_clean` at pc 150; the same at
pc 184 (after the unmap's cross-call) wants the entry empty there,
which no clause says: `unX` stops at 181. Widen `eE` (cow_inv) and
`inE` (cow_lem) and `inEB` (cow_tso) from 181 to 184, add a clause
`unE : (182 ≤ c.pc ∧ c.pc ≤ 184) → g "pte" (c.l "e") = 0`, mirror
it, regenerate, rebuild; then `unmap_clean` in cow_tlb.lean, a copy
of `fault_clean` with 184 and `unE`. Check: the simulator prints
`ok`; the build has no sorry.
Landed as stated (vm/cow_tlb.lean, `unmap_clean`; `unE` in
vm/cow_inv.lean, the three ranges to 184; the simulator prints `ok`
and fails on the clause negated, so pcs 182 to 184 are visited).
(g3, smaller model, by imitation; alone, after g1 or beside it; done, 2026-11-13, 92749c3)
`writable_kept` and `share_clean` of the concrete program. In
vm/cow_ref.lean, by `refines` and `refines_pc`/`refines_local`
(vm/space_sim.lean's `unmap_clean_c` is the pattern for a statement
at a concrete pc; the concrete pc of abstract 69 is read off
`phiTable`). `share_clean_c` needs `CReach` over `progC`:
vm/space_sim.lean's `CReachC` and `creachC_sim` are the pattern
(`sim_step` gives a stutter or one abstract step). Check: build, no
sorry.
Landed (vm/cow_ref.lean, `writable_kept_c`: the protect and the
clear at concrete pcs 156 and 455, abstract 65 and 181, one each by
`decide` over `phiTable`; new vm/cow_ref_tlb.lean, `CReachC`,
`creachC_inv`, `creachC_sim` and `share_clean_c` at concrete pc 160).
One change from the statement's place: the TLB half is a module of
its own, since importing vm/cow_tlb.lean into cow_ref.lean puts
tlb.lean's `VM.Reach` over `Model.Reach` in vm/cow_ref_tso.lean.
`share_clean`'s proof is restated from the three facts its trace gives
(`cached_write_of`, `share_clean_of`), the abstract state reached
being on no `CReach` trace of its own. No C changed.
(g4, LARGER model; after g1) The printer, which is what turns
vm/space.c's copy-on-write from trusted into emitted. Why larger: the
model's steps are not yet the C's functions. `space_fork` walks a
range of pages and maps each into the child under two locks' worth
of protocol, a loop with its own invariant; `space_fault` returns a
result (give the model's fault a word `ok`, which also lets one
theorem say "returned true, so writable", the hypothesis S1b's
uaccess_retry.lean names); `frame_alloc`, `frame_share`, `frame_drop`
and `frame_sole` are inlined in the model and are calls in the C
(model/Lang's `.call` with share.lean's bodies, as vm/space.lean
calls the lock); the copy of a page's bytes is a `prim`. Each of
these renumbers the program, and the pcs are in cow_inv's ranges,
cow_lem's `Sens` and `inE`, cow_tso's `SecB`/`inEB`, cow_ref's
`phiTable`, cow_tlb's `moving`: write the renumbering as a script
first (vm/cow_prog_sim.py already parses `progA_eq`), and check
every clause on executions before any Lean build. Then vm/cow_gen.lean
in vm/space_gen.lean's shape, the emitted text replacing
`space_fork`'s page step, `space_fault`, `unmap_shared_page` in
vm/space.c, and their line in arch/x86_64/INVARIANTS.md ("vm/space.c")
shortened to what stays trusted. Check: `make` with every "matches"
line, test/boot/run.sh and test/diff/run.sh (user/t_cow.c's 17
lines), and the build with no sorry. It can be cut after the first
session into: the `ok` word and the calls (renumbering only, smaller
model once the script exists); fork's loop (larger); the printer and
the swap in vm/space.c (smaller, by imitation of space_gen.lean).
(g5, LARGER model; any time, not blocking) A frame's bytes in the
model: that the fault's copy holds the old frame's bytes and that no
write crosses spaces are checked on executions only (vm/cow_sim.py).
Why larger: it needs a store of page contents and a notion of a
space's write in model/Lang, which no module has yet; decide with
the owner whether it is wanted before memory objects.
For the owner, not grains (asked in this row's reports, unanswered,
none blocking): CR0.WP as a trusted hardware line, still marked
"not yet checked" in arch/x86_64/INVARIANTS.md (recommended: keep);
that a kernel-mode copy-on-write fault is answered by the copy
primitive's retry (recommended: keep; `writable_kept` is why the
retry bound is a race with the caller's own group); the
copy-on-write mark on the entry, bit 10, until mappings have records
(recommended: keep).

M1's row, Owed, in order (grains; each is one session's):
(g1, smaller model, by reading; alone; done, 2b6cf62) The stub's peek against the
read-of-any-value lemma. When B1b's module lands (model/Havoc.lean
or the name it took), read it and time/callout.lean's `due` (pcs 7
and 10, two `choose`), and write three sentences into
time/INVARIANTS.md after "The tick stub's unlocked peek": whether
the lemma's designated loads are these two, and whether
time/callout_tso.lean should cite it. No Lean changes unless the
lemma needs the loads named, in which case stop and say so. Check:
`make -C time check`. Read, 2026-11-12 (time/INVARIANTS.md, after
"The tick stub's unlocked peek"): not these two, pcs 7 and 10 are
already `choose`s for the trusted callout_due, so callout_tso.lean
does not cite it; were callout_due emitted, pc 7 would be a havocked
load (bound NCO + 1) but pc 10's `choose` below 8 is no true bound,
the deadline being ticks + dt. No Lean change.
(g2, smaller model, by imitation; alone; done, 2026-11-13, 232e2a3) scheduler/loop_tso_sim.py
after the first family's deletion: make whole2.lean's program the
default (today the argument `2` selects it), delete the branch that
reads scheduler/whole.lean, and fix the header. Imitate
scheduler/whole2_sim.py's loading. Check: the script ends "every
check held" with no argument. Done: the whole.lean branch had already
gone; the shim accepting a leading `2` went, the usage is `[runs]`,
and 40 runs held. Stale, owed at loop_tso2.lean's next edit (not made
here: eight modules import it): its docstring's "with `2` as its first
argument", which now means two runs.
(g3, smaller model, by imitation; alone; done, 2026-11-13, abfe3cc) time/tick.c's bookkeeping
emitted. New time/tick.lean and time/tick_gen.lean in
time/callout_gen.lean's shape (a `Ctx`, one `Fn`, a header), the
body `ticks[cpu] += 1` as load and store (time/callout.lean's test,
pcs 3 and 4, is the model), then the calls of sched_tick and
callout_tick_stub as `prim`s; tick.c becomes the emitted text and
keeps its declarations in a tick_prims.h. No theorem beyond "the
count is written by its own CPU alone" (`write_where` in
time/callout_tso.lean says it of the test). scheduler/sched.c is not
edited. Check: `make` with "tick.c matches tick.lean", boot and
differential PASS. Done: the brief was wrong about the code. tick.c's
count is the one shared by every CPU (ticks_read, HACKING.md "Three
tick counts"), advanced by fetch-and-add; a CPU's own is ccb.ticks,
advanced in sched_tick, which stays. So time/tick.lean keeps the
fetch-and-add (relaxed, as before) and `write_where` says it is the
program's one write; ticks_read is emitted too. README.md's tick.c
line still reads as trusted C (not this grain's file).
(g4, stopped 2026-11-13 (feea3b7), pcs move, larger model's; smaller model if the simulator is written first; after g3 or
alone) The count of armings. Add three ghost words to
time/callout.lean's program, sets[co], fires[co], cancels[co],
incremented by `.ghost` statements beside the arming store (75),
the timer's disarm (41) and the cancel's (122); state in
time/callout_inv.lean `sets x = fires x + cancels x + armed x`;
time/callout_sim.py already counts the three and checks the sum, so
check there what a `.ghost` compiles to and whether pcs move (if
they do, this is the larger model's: every `st_<pc>` name and range
in callout_loc, _st, _ls, _rmw moves). The clause is kept by every
instruction but those three, each by its own store. Check: `lake
build time.callout_tso callout_gen`, `make -C time check` (the C
must not change), no sorry.
Stopped, 2026-11-13, on the first check: pcs move, so this is the
larger model's. A `.ghost` compiles to its body's instructions
(model/Lang.lean, `Stmt.size` and `compileAt`: `.ghost b` is
`b.size` pcs, and only `.skip` is none), so each increment of a
word is at least one pc (a `fetchAdd` into a ghost local; two with
load and store). time/callout_sim.py is no evidence either way: it
counts in the script, on the stores to `armed` (its lines 109-111),
not by instructions of the program. With one `fetchAdd` beside each
store, the listing goes from 136 instructions to 139: pcs 42-75 move
by one, 76-122 by two, 123-135 by three, and every branch target in
those ranges with them. What moves with them, counting tokens in
42-135 outside the listing (most are pcs; a few are not and must be
read): the per-pc names, 74 in time/callout_loc.lean, 9 in _rmw, 8
in _st, 4 in _ls, and their 95 uses in _thm; the ranges and pc facts,
about 135 numerals in _inv, 84 in _loc, 78 in _mem, 55 in _tso, 42 in
_ls, 20 in _rmw, 13 in _st, 3 in _step; and 53 lines of
callout_sim.py (its asserts on PROG[75], PROG[122] and the windows it
checks). HACKING.md's renumbering recipe (one shift point per
insertion, by script, then the diff read) applies, three points
here. Nothing else was changed.
(g5, larger model: a ranking is to be found) The callouts' lateness
bound: a `Ranked` (model/Progress.lean) for time/callout.lean's
`runDue` and for a ticket's tenure of a list's lock, in
scheduler/whole2_live.lean's shape (`rest`, `lockPart`, `mu_own`,
`mu_other`), then its x86-TSO form by model/SwitchRun.lean exactly
as scheduler/whole2_live_tso.lean does it (that half is imitation).
Simulator first: the ranking checked on time/callout_sim.py's runs.
(g6, larger model: a new composed program and a simulation) M1's
step 3. The sleep queue's wait over the loop's schedule and finish
with the serve a real release: a program beside scheduler/whole2.lean
that inlines scheduler/sleepq.lean's `wait` where whole2 inlines the
run queue, related to sleepq.lean's by a simulation in
scheduler/whole2_r.lean's shape, so that `wake_blocked` holds of the
real block under SC and, by scheduler/loop_tso2.lean's windows with
the sleep queue's added (scheduler/sleepq_tso.lean has them), under
x86-TSO. `pending_running` and `blocked_saved` (loop_tso2.lean) are
the facts it starts from. Follows nothing; nothing here follows it.
For the owner, not grains: whether "a store buffer drains within a
bound" becomes a line of arch/x86_64/INVARIANTS.md (Fq of
`schedule_fair_tso`); the three walker lines and the ctx.S wording
there, still unchecked; whether model/Switch.lean's machine is
folded into model/TSO.lean. g1, g2, g3 can run side by side; g4
after g3 if both touch time/Makefile);
S4, the FPU switch emitted and proved a refinement
(arch/x86_64/hal/fpu*; in: hal/fpu.c is generated, `abs_reach` the
eager program's refinement to the machine with a thread's end in it,
`fpu_tso` the same under x86-TSO, and the lazy restore, which is the
C now, a second refinement, `lazy_refines`, with the eager program
its specification; and, 2026-11-12, composed with the loop's switch:
hal/fpu_loop.lean has the four statements in scheduler/whole2.lean's
program, `rel_reach` the loop's theorems beneath them,
`current_is_self`, and the specification of that program,
hal/fpu_loop_tso.lean the same under x86-TSO over
scheduler/loop_tso2.lean's argument; and, the same day, the save
deferred to the switch, which is the C now: hal/fpu_defer.lean is
the loop's program with the work and a forced save before its switch,
`rel_reach` its simulation onto whole2.lean's with no pc of the loop
moved, hal/fpu_defer_inv.lean, _step.lean and _thm.lean the invariant
and the specification of that program, hal/fpu_defer_tso.lean the
same under x86-TSO, grain (8) below; item 12 has the rest, what
XSAVE and the AVX state would take, and what is the owner's to
decide. Next on this row, assigned 2026-11-12: a thread's making and
its end in the scheduler's real program. New modules that carry
threads/thread_life.lean's exit and reaper's pass to
scheduler/whole2.lean's program with creation in it (thread_create's
bookkeeping and the first enqueue, the record from and back to the
thread cache of threads/thread_alloc.lean), so that the lifetime
theorem is of the program the C is with the wakers' discipline
(threads/thread_wakers*.lean) discharged in it, and the two cases
hal/fpu_loop.lean leaves to the stand-in close: a child's area is its
parent's image, and thread_free's zeroing at a thread's end. The way
in, as for the FPU: the new program simulates whole2.lean's, its own
instructions no step of it, the scheduler's facts read through that,
and the lifetime invariant proved of the new program directly.
whole2*.lean, loop.lean and thread_life.lean's statements are not
edited. In, 2026-11-12: threads/life2.lean, the program (whole2's
with the work at the head of the loop's body: a new thread's first
act, the reaper's pass with thread_free's reset and the cache's push,
thread_create's bookkeeping from thread_alloc, a waker that takes an
enrolled thread by compare-and-swap, the floating-point code,
thread_exit to its call of schedule; one copy of schedule; the
loop's five choices made by the work, so an arrival is only of a
record just made or a thread just taken) and `rel_reach`, its
simulation onto whole2.lean's program; threads/life2_sim.py checks
the lifetime theorem, the cache, the token and the floating-point
clauses with the fork on executions, and four wrong programs fail.
Mended the same day: the waker read a thread's state and then took
its enrolment, so it could take a thread another waker had woken and
that had run and enrolled again, still running, and its arrival
failed (found while stating the invariant, then on executions with a
waker stalled at its take); the read is after the take, and an
enrolment taken too early is given back.
Owed, in order, as grains (written 2026-11-12 at the wind-down; the
pcs are threads/life2.lean's `progL`, 400 instructions, the work 7 to
167, scheduler/whole2.lean's pc p at p + 161: its arrival's
compare-and-swap is 186, its switch 343, the entry 344; every grain
is new modules under threads/ or arch/x86_64/hal/, edits no module
named above, and is decided by a build with no sorry, `#print
axioms` pinned, and threads/life2_sim.py still passing):
(1) [done, 2026-11-13, 9bab433] threads/life2_inv.lean, the key. By imitation, the smaller model.
thread_life_inv.lean's `LL (G) (κ : Fin n → Key)` and every lemma
after it are stated with no program in sight; define `key2 : Cpu →
Key` for this program and `L2 s := LL (gR s.g) (fun c => key2 (s.cpu
c))`. The roles: `rp` is thread_life.lean's pc: p - 13 for 23..37,
25 for 38..42 (thread_free: the reset, its `dead` store at 42), 26
for 43..58 (the cache's push; 58 is `rz = rn`), p - 32 for 59..67,
p - 107 for the exit's 151..161, 55 for 162..164, else 0; `ex` is
154..164, or 168..343 with the local `role` 6 and `self` not id + 1
(one copy of schedule: an exiting thread is known by its role);
`st` 175..339 and `pst` 340..343 with the same; `pub`, `a24`, `a25`
thread_life_inv.lean's formulas on `Scheduler.Whole2.phi (phi p)`.
Then `neutral` and `neutral_step` as there (an instruction that
writes no `readW` word, no `readL` local nor `role`, and whose
successors have the pc's classes keeps `L2`), the table by `decide
+kernel`: 332 or so of the 400 are neutral. Check: the module
builds; `#eval` lists the pcs left. Done: program and pcs as listed
here; 332 neutral (`neutral_pc2`), 68 left (`Xpcs2`, `left_eq`). For
(4): at 38..42 the key reads `rz`, the instructions `ct`; `ct = rz`
is not a clause of `LL`, so the step theorem carries it.
(2) [done, 2026-11-14, 3ffe2de] threads/life2_tok.lean, the token: needs the larger model for
the statement, the smaller for the cases once it is fixed.
thread_wakers.lean's token made of the program's own words. A
worker is in one place: unborn (`born` 0); cached (on the chain from
`chead` through `reap_next`); in a CPU's hand; enrolled (`enr` 1);
its own; exited (`dead` 1). The hands, by pc and local: `ct` at
80..108 (and `u` at 93 with `ub` 0, 94); `tg` with `hv` 1 at
109..182, at 183 with `more` 1, and 184..186; the taker's `wx` at
115 with `wo` 1 and 116..119, tentative until 117 reads BLOCKED
(the thread may still be running towards its block; 121 gives the
enrolment back); the reaper's `ct` at 43..52. Clauses: unborn,
cached or firmly held implies BLOCKED, not exited, not enrolled;
hands are of one CPU and off the cache; enrolled implies not exited
and BLOCKED or still its own on the way to a SCHED_BLOCK switch;
at 184..186 `hv` is 1 and `t` (+5 at 184) is `tg`. Only the
holder's compare-and-swap at 186 moves a BLOCKED thread; an owned
thread is RUNNING (`ownS` through life2.lean's `rel_reach`, as
arch/x86_64/hal/fpu_loop_tso.lean's `loop_of`, `run_uniq`,
`run_ne_next` read loop.lean's invariant). life2_sim.py's `check`
has each clause as executable text; add any clause there first.
Done (landed 2026-11-14). The statement first, on executions:
life2_sim.py's `token` has each clause under its Lean name, 200 runs
hold. threads/life2_tok.lean is the statement (`TC` one CPU's
clauses, `TX` one worker's, `TT` the system's against the cache's
list, `T`) and the lemmas that carry it across a step by what the
step does (`TX.keep` and one lemma per event: woken, fresh, reset,
exited, taken, given, enrolled, pushed, popped); threads/
life2_tok_tac.lean, _w1.lean, _w2.lean and _step.lean are `T_step`:
311 of the 400 instructions by a check of the text, 89 a theorem
each. What changed from the list above, and why. The hands: `ct` at
43..52 and 80..108; `u` at 93 with `ub` 0 and at 94; `tg` with `hv`
1 at 109..182, at 183 with `more` 1 and at 184..186; `wx` at 117
with `ws` 0 and at 118, 119 (`firm`); the taker's `wx` at 115 with
`wo` 1, at 116, at 117 with `ws` not 0 and at 121 (`tent`). "On the
way to a SCHED_BLOCK switch" is a predicate of one CPU by pc
(`armed`: `xop` 1 at 168, `op` 1 at 169 and 170, `idl` the idle
thread at 172, `st` 2 from 175 with `keep` 0 and `dosw` 1 where the
decision reads them, the idle and yield arms excluded, `prevst` 2 at
340..343), and it serves twice: an enrolled or tentatively held
thread is BLOCKED, or run by an armed CPU, or switched from and
being published (`park`), and an exiting thread's CPU is armed
(`arm`). The second is what (4) needs and more than (4) listed:
there is one copy of `schedule`, so an exiting thread must be shown
not to return from it, and loop.lean's invariant does not say that a
blocker's decision is to switch (`keep`, `dosw`); the token carries
it. The cache's chain is the token's cached place (`TT.chain`,
`TT.cached`), so (3) is the lock alone. Clauses the windows found
that the first statement lacked (the simulator finds a wrong clause,
never a missing one): the hands' bounds (`rctW`, `ctW`, `ctN`,
`nz78`, `uW`, `wxW`, `tgW`), that a waker's tentative hand is not
its arrival's target (`tgwx`), the mark's flag (`dead01`), and that
thread_exit's pcs are an exiting thread's (`xex`); `tgW` was false
as first written at 183 on the loop's second pass (stale `hv` and
`tg`, `more` 0) and holds with the hand's own guard. A finding of
the simulator's own checks: the wrong program `noblocked` did not
fail in 200 runs before the token was checked under it (its checks
are off under a mutation); the token's `firm` fails it within 12
runs, and the token is now checked under `noblocked`, `anywake` and
`norecheck`. The token is not proved alone: its step takes from the
lifetime invariant that thread_free's record has exited and is
published BLOCKED (42) and that a running thread that is not exiting
has not exited (166), and gives it `aim_firm` and `arm`;
life2_thm.lean's `inv_reach` proves the two and the lock together.
(3) [done, 2026-11-14, 8e8eac7] threads/life2_cache.lean, the cache in this program: by
imitation of thread_alloc_inv.lean and thread_alloc_step.lean (the
ticket lock `tc_next`, `tc_owner` inlined at 43..56 and 69..85; the
sections 50..55 and 76..84 exclude each other; the chain from
`chead` has no repeat and its members are (2)'s cached). Side by
side with (1) and (2) once (2)'s statement exists. Done: the lock is
thread_alloc_step.lean's `LockInv` at this program's pcs, proved by
pc (`CL`, `CL_step`: twelve instructions by name, 388 by a check of
the text; `cache_exclusive`). Not by imitation: the chain is not
proved by running each section (recipe 13) but by pc, as clauses of
the token, because its members are the token's cached threads and
its link is the zombie lists' word, which exiting threads write
outside the lock; the sections are six and nine instructions.
life2_thm.lean's `cache_ok` is the chain's theorem. The free count
`cfree` has no clause (nothing reads it).
(4) [done, 2026-11-14, a12df62 and 2bcbb2a] threads/life2_step*.lean, the step theorem of `L2` with (2) and
(3), in pc windows: the 68 or so pcs (1) leaves, each by
thread_life_step.lean's macros (`l_local`, `l_br`, `l_sched`) on
`key2`; the exit's mark at 153 and the arrival at 184..186 use (2)
where thread_life_step.lean used `Allowed`; the links written at 51
and 80 are of records not exited, so they touch no zombie list
(`Lists.md`). Also the three facts that send an exiting thread down
the block arm: `xop` 1 at 163, 164, 168; `op` 1 at 169, 170; `idl`
is id + 1 at 172. After (1) to (3). Then threads/life2_thm.lean:
thread_life_thm.lean's five theorems, of `Reach prog (init n)` with
no discipline assumed. Done: threads/life2_sched.lean reads the
scheduler's invariants at this program's pcs across the two
relations (`Sch2`, `sch2`; three of its clauses are whole2's own:
the three RUNNABLE stores are to threads that are WAKING, WAKING and
RUNNING); threads/life2_step_tac.lean, _w1.lean, _w2.lean and
life2_step.lean are `L2_step` (the 68 pcs, thread_life_step.lean's
macros on `key2`; 42 by the token's `ct = rz`, 51 and 80 by its
firm hand, 153 and 184 by `aim_firm` and the hand, 164, 170, 173 and
337 by `xex` and `arm`); threads/life2_thm.lean has `inv_reach` and
the theorems: `recycle_published`, `recycle_unlisted` (the cache's
chain too), `zombie_states`, `exit_marks_running`, `wake_not_zombie`
with `arrival_holds` (the compare-and-swap does not fail), and the
token's (`hand_exclusive`, `firm_blocked`, `unborn_blocked`,
`cache_ok`, `enrolled_parked`, `exit_in_no_hand`, `exit_armed`).
threads/INVARIANTS.md and Guarantees.lean's row "Threads are
conserved" say so. thread_life_thm.lean's "on no run queue" is of
loop.lean's membership word, which this program does not have; of
its real queues it is threads/life2_queue.lean (`queued_not_blocked`,
from whole2_thm.lean's `queued_runnable` of the program beneath;
`recycle_unqueued`). For (5): the
reset's case wants "no CPU runs `ct`" at 39..41, which is
`recycle_published`'s fifth conjunct with the token's `ctrz`. For
(6): the token's and the lifetime invariant's facts are of SC
states; their stable words are `born`, `enr`, `dead`, `chead`,
`reap_next` beside the list (6) has.
(5) [done, 2026-11-14, 0fd0133] arch/x86_64/hal/fpu_life.lean: fpu_loop.lean's `FInv` of this
program, by imitation (its pcs are fpu_loop.lean's + 113 from the
`cli` label at 131; exec's write is 125..128), with two windows
more: a new thread's first act (13 mark, 14 load, 15 area, 16
ghost) and the reset (39 mark, 40 area, 41 ghost, of `ct`, which
needs (4)'s `recycle_published`: no CPU runs it), and the fork:
`start[t] = 1 → sblk[t] = want[t]`, and at 17 `val[self] =
want[self]`. Can start after (1); its reset case waits for (4).
Done: arch/x86_64/hal/fpu_life.lean, of `Reach prog (init n)`
with no discipline assumed, and hal/fpu_life_sim.py, which checks
every clause on executions (three wrong programs fail). The pcs
above are one off: the first act is 12..18 (14 mark, 16 area, 17
ghost, 18 flag), the fork 102..106. Proved: user_registers_life,
area_is_state_life, skip_sound_life, val_step_life, fork_state (at
18, `val` is `want` of the thread), start_block. Weaker than
stated: the fork's clause holds outside the creator's window (104,
105); unwindowed it needs the start flag clear of every cached and
unborn record, true on executions and no invariant's clause. And
off_cpu_saved_life excepts the record being reset, at 41.
(6) [done, 2026-11-14, 709fac2, 43f19b0 and 51e531b] x86-TSO for the
whole, as
arch/x86_64/hal/fpu_loop_tso.lean (model/Switch.lean): the larger
model, for the stable set (the plain loads of `start`, `sblk`,
`reaping`, `reap_next`, `chead`, `state` of another thread at 34 and
116).
Step 1, 2026-11-14: the windows and the stable set, on executions
before any proof. threads/life2_sim.py has a `tso` mode, model/
Switch.lean's machine (a store, a switch's save and a prepared
context to the CPU's buffer; a load and a resume see it; a
read-modify-write drains it), with buffers held and CPUs stalled
where a stale read can be made; hal/fpu_life_sim.py takes `tso` too.
200 runs of 1 to 4 CPUs hold, of the drained view after every step
and every flush: every check the SC simulators make (the lifetime
theorem, the cache, the token, fpu_life's clauses), and of the
machine itself: nothing pending outside the windows, no switch
resumes a thread whose save is in another buffer, a thread whose
save is pending is RUNNING or WAKING in memory. The seven wrong
programs fail there as they do under SC, and two wrong machines
(`nofifo`: any entry may leave a buffer; `early`: a compare-and-swap
that does not drain).
The windows are the least set (every store, the switch, the prepared
context, closed under what does not drain): 248 of the 400 pcs.
Twenty-nine plain loads are in it. Twenty-seven are of words no
other CPU writes while the loader may lag, and the simulator counts
no write under any of them: the CPU's own (control block, registers,
owner: 7, 132, 147, 152, 171, 180, 181, 349 to 352, 392); a FIFO's
head or tail inside an insert, under its lock (209, 214, 253, 258,
374, 379); the words of the thread the CPU runs, `start`, `sblk`,
`area`, `fcpu`, `val` (12, 15, 104, 133, 136, 139: written by the
thread itself, by its maker before the arrival that makes it
runnable, whose compare-and-swap drains the maker's buffer, and by
the reset, of a record no CPU owns); the cache's count under the
cache's lock (53, 81); the link of the zombie at the head of
`reaping` (36: an exiting thread's links are behind its push's
compare-and-swap, the cache's are of other records). Of this grain's
list: `chead` and `reaping` are loaded with nothing pending (50, 76,
27: each follows a read-modify-write), as is the waker's read of
`state` at 116, which follows its take; `born`, `enr` and `dead` are
never loaded, only exchanged or stored.
Two loads are in no stable set, and the simulator counts both (and
no other): FINDINGS.
(a) 34, the reaper's read of a zombie's state, with its own store of
`reaping` (30) pending: the zombie's last CPU stores BLOCKED (390)
meanwhile. Harmless: a stale RUNNING ends the pass and a later pass
frees the zombie; BLOCKED once read stays. And the state reached is
an SC state all the same: nobody reads `reaping` but the holder of
`reap_busy`, so the store can be taken as made at once. But
model/Switch.lean has no store made at once: its SC state lags
behind every pending store, and replays the read late.
(b) 154, thread_exit's first read of `zombies`, with sched_finish's
stores pending (the thread switched from, published BLOCKED): a
reaper's exchange or another exit's compare-and-swap changes
`zombies` before they drain. With a waker's read of that thread's
state (116) on the other side this is the store-buffering shape: CPU
0 stores BLOCKED (pending), reads `zombies`; CPU 1 exchanges
`zombies`, later reads the state: both reads can return the old
values, which no interleaving of the two CPUs gives. So "the drained
view is an SC state of this program" is not to be had by any
commutation. Harmless: the value read is only proposed to the push's
compare-and-swap, which drains and decides.
What the proof is therefore of: a comparison program, life2.lean's
with 30 and 37 exchanges that return what a local already holds and
154 a read of any value below 13 (threads/life2_tso_prog.lean, with
step 2). The simulator runs its machine beside the first (an early
store's flush
no step of it): after every step the CPUs are equal, its buffers are
the first's without their leading stores of `reaping`, its memory
the first's with them applied, and none of its windowed loads is
unstable.
Step 2, 2026-11-14: the theorems under x86-TSO, of life2.lean's own
program on model/Switch.lean's machine, n <= NCPU, no discipline
assumed. The form the bridge gives: of the drained view (every buffer
emptied, saves included), which `life_tso` proves a state the
comparison program reaches under sequential consistency. Proved of it
(threads/life2_tso.lean): `inv_tso` (the lifetime invariant, the
token, the cache's lock, the scheduler's facts); recycle_published,
recycle_unlisted, zombie_states, exit_marks_running, wake_not_zombie,
arrival_holds, hand_exclusive, firm_blocked, unborn_blocked,
cache_ok, enrolled_parked, exit_in_no_hand, exit_armed,
queued_not_blocked and recycle_unqueued, each under its name with
`_tso`, the statement word for word; and of the machine itself
`resume_saved_tso` (no CPU resumes a thread whose save is in another
buffer) and `buffers_tso`. None of the fifteen was refuted. What is
not true and is not claimed: that the view is a state of life2.lean's
own program (finding (b)).
How, in four modules, each under 15 s on a cloud container.
threads/life2_tso_prog.lean: the comparison program and, under SC,
`rel_reach` onto whole2.lean's program and `inv_reach`. At 30 and 37
its step is life2.lean's own, because the exchange returns what its
local holds (`fact_30`: `reaping` is empty at the take, by the
lists' clause, and `hv` is zero there, by the token; `fact_37`: `rz`
is the head of `reaping`); at 154 each invariant is kept whatever is
read (`s154` by thread_life_step's macro; the token and the lock by
their tables' check of a `choose`). threads/life2_tso_thm.lean:
life2_thm.lean's and life2_queue.lean's theorems of that program.
Statements and proofs are those modules' text, copied into a
namespace where `prog`, `inv_reach`, `sch2` and `rel_reach` are the
comparison program's (as is `sch2`'s proof, in life2_tso_prog.lean):
the originals take `Reach prog`, not the invariants, so they could
not be applied; a change to a statement there is to be made in the
copy. threads/life2_tso_stab.lean: fpu_loop_tso.lean's argument of
the comparison program, 233 pcs of windows and twenty-six loads in
step 1's classes (`Stab`, `stable`; `pt_apart` is the new case, a
thread's words against the maker's and the reset's stores, by
`firm_blocked` and `recycle_published`). threads/life2_tso.lean:
`tso_sim`, every step and flush of life2.lean's machine is one of
the comparison program's or, for the flush of a leading store of
`reaping`, none (`Rel`, `sim_exec`, `sim_flush`), and `view_eq`, the
two drained views are one.
What the simulation needed that no bridge had, proved in that module
(no model/ file added or edited): that a CPU with a store of
`reaping` pending holds `reap_busy` in the comparison machine's
lagging SC state (`lag_held`: by model/Switch.lean's
`Run.replay_back`, and a `Run.split_st` for a store's entry beside
its `Run.split` for a save's), which with the lifetime invariant's
`holdU` is why no other CPU's load of `reaping` can see the
difference; and that the value read at 154 is below the `choose`'s
bound (`zombies_lt`: the read is of memory, `zombies` being never
stored plainly; memory is an SC state's; the list's head is a worker
that was made, at most 12). The construction is specific to the one
word and the one read; a second program with such a load would want
it lifted into model/ (a store made at once for a word its lock's
holder alone reads; a read of any value over model/Switch.lean's
machine, as model/Havoc.lean is over model/TSO.lean's).
Step 3, 2026-11-14: arch/x86_64/hal/fpu_life.lean's theorems under
x86-TSO; the same bridge carries them. arch/x86_64/hal/
fpu_life_tso.lean: `FInv` of the comparison program under SC (`P2`:
its facts are step 2's theorems of that program; at 30 and 37 the
step is life2.lean's, and the read of any value at 154 is quiet,
`step154`), fpu_life.lean's theorems of it (their text, copied as in
step 2), and of life2.lean's own program on the machine, of the
drained view: `finv_tso`, user_registers_life, area_is_state_life,
off_cpu_saved_life, skip_sound_life, fork_state, fork_ghost and
start_block, each with `_tso`. hal/fpu_life_sim.py's `tso` mode
checks the clauses there; its three wrong programs fail.
Left: val_step_life, a theorem of one step ("a step changes `val` of
a thread only if ..."), is not carried: under x86-TSO a step appends
to a buffer and a flush changes memory, and which thread's ghost a
flush changes is a statement about buffers nobody has asked for. The
invariant it serves is carried whole.
DONE, 2026-11-14, each step landed with the whole gate (make, the
boot test, test/diff): 709fac2 (step 1), 43f19b0 (step 2), 51e531b
(step 3). In one sentence: every theorem of life2_thm.lean,
life2_queue.lean and fpu_life.lean but val_step_life holds of the
drained view of every x86-TSO state of life2.lean's program, with no
discipline assumed, and the view is an SC state of a comparison
program that differs from it at three instructions. Guarantees.lean's
row "Threads are conserved" cites the `_tso` theorems and says of
what they are; threads/INVARIANTS.md and arch/x86_64/INVARIANTS.md
say the same.
Owed after it, none blocking:
- Stale headers, not edited (an edit rebuilds the family):
  threads/life2.lean and threads/life2_thm.lean still call x86-TSO
  owed, and arch/x86_64/hal/fpu_life.lean's points at this grain.
- threads/thread_life.lean, the module thread_life.c is emitted
  from, has the same two loads (its thread_reap and thread_exit are
  life2.lean's text) and no x86-TSO module. Step 2's construction
  would carry it; its program has no creation, so the stable set is
  smaller.
- The construction lifted into model/, when a second program wants
  it (step 2's last sentences).
- val_step_life under x86-TSO, if a statement of it is wanted.
- tools/sim_mutate.py does not know life2_sim.py, in either mode;
  the seven wrong programs and two wrong machines are run by hand.
For the owner to rule, none blocking:
(i) The form. "Under x86-TSO" here means "of the drained view, which
is an SC state of the comparison program", not "of an SC state of the
program". For this program the second is not to be had (finding
(b)). Recommended: accept the form; it is what the invariants need,
and they are what the C relies on.
(ii) thread_exit's first read of `zombies` (thread_life.c). It is
correct as it is, and it is the one place where this program's
x86-TSO runs are not sequentially consistent ones. Making the read
part of the loop's compare-and-swap (start from a `xold` of
THREAD_NONE and let the first failed compare-and-swap return the
head) would remove the load and make the comparison program's third
change unnecessary, at the cost of one more locked instruction on an
exit that finds zombies waiting. Recommended: leave it; the proof
does not need it.
(iii) thread_reap's two stores of `reaping`. Plain stores are right
(the word is the flag holder's alone). Nothing to change; named here
because a later reader of the bridge will ask why a plain store is
modelled as an exchange.
RULED by the owner, 2026-11-15, on (i) and (ii): "Accepted." The
form stands, and thread_exit's first read stays as it is.
(6b) [blocked, 2026-11-14, larger-model work] (cut by the
coordinating session 2026-11-14 from (6)'s "Owed after it"; smaller
model, by imitation of threads/life2_tso*.lean)
threads/thread_life.lean, the module thread_life.c is emitted from,
under x86-TSO by (6)'s construction: its thread_reap and thread_exit
are life2.lean's text and have the same two loads, its program has
no creation, so the stable set is smaller. New modules only
(threads/thread_life_tso*.lean); thread_life.lean and every emitted
byte as they are. The simulator's `tso` mode first if
thread_life's simulator can take it as life2_sim.py did.
BLOCKED, 2026-11-14, before any module: the grain needs a bridge
model/ lacks. Nothing landed but this paragraph.
What differs from (6). life2.lean's theorems assume nothing (its
program makes its threads); thread_life_thm.lean's are of `DReach`,
the runs the discipline `Allowed` permits (thread_life_step.lean:
an arrival's thread has not exited unrecycled; a thread does not
begin its exit while a wake is aimed at it), and are false without
it (thread_life_sim.py's `lax` mode recycles a RUNNABLE thread).
model/Switch.lean's `Stable` and its lag (`Run`, `Run.replay`,
`LagInv`, `catch_up`) are over every `Reach prog (init n)` state and
every SC step, and the stable set here is a fact of disciplined
states only: the reaper's load of the zombie's link at 23 (behind
its store of `reaping` at 17) is stable because no other CPU stores
`reap_next` of that zombie, i.e. it does not run and exit again,
which is the discipline (`wake_not_zombie`). Without it an arrival
wakes the zombie at 67 and its second exit stores the link at 48.
What is missing, in model/: Switch.lean's bridge under a discipline,
as model/DRFStep.lean is DRF.lean's: `Stable` and `Windows` over a
set `R` of SC states closed under allowed steps, and a `ReachF`
whose steps are allowed. The part DRFStep did not have to solve:
the lag replays a CPU's windowed steps later (at the flush, and in
`catch_up`) in a different SC state from the one the machine took
them in, and `Allowed` is read inside windows (at 65 and 175, the
arrival's `choose`, after the store of `pcount` at 60 and 170; at
46, after thread_reap's store of `reap_busy` at 34; `prim` does not
drain). It reads `dead` of the chosen thread (stored plainly at 25
and 46, so possibly pending) and other CPUs' pcs and locals (which
lag). So either the discipline is stated of the lagging SC state
(the machine's run is disciplined if its lag is: honest, but a
hypothesis nobody can check on the machine), or a lemma shows
`Allowed` is unchanged by the lag for this program, or the owner
moves it into the program. Recommended: the first, as
model/SwitchStep.lean (Switch.lean's text with `Reach` replaced by
`R`, its steps given the discipline, Switch.lean not edited), then
this grain as cut, which is otherwise (6)'s construction.
Not pursued for now (the coordinating session, 2026-11-14; the
owner may overrule): life2.lean's program has thread_life.lean's
thread_reap and thread_exit with creation beside them, and (6)
proves the same theorems of it under x86-TSO with no discipline
assumed. A disciplined bridge would carry the weaker statement of
the smaller program; it is worth its cost only if a second program
needs a discipline under model/Switch.lean's machine.
(9) [done, 2026-11-15, 8b66d15] (cut by the coordinating session
2026-11-15 from X11c's
finding; smaller model with care, by the script that renumbered
thread_alloc's family) life2.lean over the capped allocation.
threads/life2.lean builds its program from thread_alloc.lean's
`alloc` and `free`, which X11c kept as they were for it alone beside
the emitted `allocCap` and `freeCap`: the lifetime theorems, and
their x86-TSO forms, are of the allocation before the count, which
is no longer what the C is. The program takes `allocCap` and
`freeCap`; its 400 pcs move, the windows, the token, the cache's
lock, the step theorems and life2_tso*'s by the renumbering; the
count's words are new words of the program: say where they fall in
the token and in the TSO stable set. Statements unchanged; the old
`alloc` and `free` go when nothing names them.
Done, 2026-11-15 (8b66d15; one whole gate on its tree, 62
"matches" lines, no warning, boot and differential tests PASS; then
the rebase's rule 2). The program is 439 instructions (from 400).
The map, by threads/life2_renum.py (beside the family; HACKING's
"What builds what" names it): old 0..56 stay, 57..68 move by 11,
69..98 by 25, 100 is 135, 101 on by 39 (whole2's pc p is p + 200);
old 99, the bad path's prim `thread_cache_empty`, is gone. New:
thread_free's drop of the live count after its push (57..67),
thread_alloc's take and its test (80..93), the drop of a place no
unit was found for where the prim was (124..134), the capped answer
THREAD_NONE (137) and the name's test (138, 139). The script writes
the listing and life2_at.lean and renumbered twenty Lean modules and
the two simulators from the old tree, with protected spans for
whole2's and loop.lean's pcs; life2_queue names none of this
program's pcs and is unchanged. Tables checked by evaluation
re-checked themselves (the key's 68 pcs by name, the token's,
the lock's, the windows'); a theorem per pc was renumbered, its name
with it (t58 is t69). The new cases: the cache's lock has five
sections, not two (life2_cache.lean: the drop's, the take's and the
second drop's acquire, waits and release, fifteen instructions by
name with the lemmas the push and the pop use; `inCache` and
`cache_exclusive` over the five); the count's word `clive` and its
local `nl` are in no clause of the key or the token (their
instructions are in the frame tables), and in the TSO stable set
nowhere: the count is never loaded in a window (each of its three
loads follows its section's fetch-add), and its three stores open
windows of their own, closed by their releases (Wb recomputed: 240
of the 439 pcs; the reaper's window, old 66..70, ends at the take's
fetch-add; the windowed loads are the same 26, renumbered). A
finding, a renumbering and not a new clause: the token's hand `ct`
from the pop to the target's naming (old 80..108) is not contiguous
any more, because the capped answer at 137 is inside it and `ct`
there is a stale local; the hand is 105..136 and 138..147 (`fct`,
`ctW`, life2_thm.lean's `firm`, the simulator's), and 137 is a new
case of the token (`t137`, 90 pcs by name from 89). What the
lifetime invariant says of a thread_alloc that answers THREAD_NONE:
nothing but the scheduler's facts; no record is in that CPU's hand
from the answer on and it names no target, so it makes no thread.
Every statement under its name; Guarantees.lean's restatement of
`arrival_holds` names the arrival's pc (186 now 225) and its
instance line says the allocation is allocCap and freeCap. The old
`alloc` and `free` are gone from threads/thread_alloc.lean and
thread_alloc.c is byte for byte as it was. Simulators: life2_sim.py
and hal/fpu_life_sim.py run the new program in both modes, 200 runs
each holding, THREADS_MAX 2 in one run of four (1406 capped answers
in 200 SC runs), with the count's checks (never above THREADS_MAX, a
drop from at least one); the wrong programs fail in both modes
(noblocked, anywake, norecheck, nomark; nocopy, noreset, nosblk;
nofifo and early as machines) and nomark1 holds. The TSO mode's
check that both unstable loads (34, 193) are seen now asks for 400
runs: they are rare (400 runs saw 34 twice, 193 three times; 200
saw 34 in none).
(7) [done, 2026-11-12, 2cd5031] The save deferred to the switch,
the simulator first: DECIDED
by the owner (2026-11-12, "go"). The smaller model, by imitation.
Files: a new arch/x86_64/hal/fpu_defer_sim.py from fpu_lazy_sim.py
and fpu_loop_sim.py, and a paragraph here. Change modelled: entry
from user mode no longer saves; the registers stay live across a
system call; the switch saves the outgoing thread's registers if
they are live in this CPU; every kernel read of a thread's save
area forces that save first. The grain lists every such read in
the tree (the signal frame's build, sigreturn's restore, clone's
copy, exec's reset, and whatever else a search for the area's
uses finds), each with its file and line. Check: the simulator's
runs keep fpu_lazy's invariant (a thread in ring 3 runs on its
own registers, and no CPU holds another thread's under ring 3)
and a mutant that drops any one forced save fails. Changes no
Lean and no C.
In, 2026-11-12: arch/x86_64/hal/fpu_defer_sim.py. fpu_loop.lean's
progL, read from the file, with the work replaced and a hook before
the loop's switch: no save at the entry; `sync(x)`, the forced save
(FXSAVE64 into x's area when this CPU's owner is x and x's mark
names this CPU: the same two words, no third), run by the switch on
the outgoing thread on the path that switches, before sched_finish
publishes it; the area's uses as the C has them, through
fpu_area_copy and fpu_area_init, which clear the caller's mark and
then write. 200 runs of 1 to 4 CPUs hold, after every step: a CPU
in ring 3 has its thread's state and holds no other thread's (its
owner and the mark name the thread and the CPU); every kernel read
of an area reads the thread's state; a thread's state is the
registers of the CPU owner and mark both name, else its area,
outside its own CPU's windows; a held thread whose area is stale is
the one that CPU runs; a RUNNABLE or BLOCKED thread's area is its
state; fpu_loop_sim.py's Sched, frame and stable-set clauses. Each
forced save dropped fails: the switch's (`noswitch`) and clone's
(`noclone`) break the ring-3 theorem itself; the signal frame's
(`nosig`) and the same save after the clear (`late`) break only the
read, the handler's reset hiding it from ring 3.
The kernel's reads and writes of a thread's save area (paths from
the root, lines at 2cd5031). Reads of the image, each to have its
forced save: arch/x86_64/hal/signal.c:106, the signal frame's copy
(t the current thread: proc/signal.c:209 and 237); scheduler/
sched.c:164, clone's copy into the start block (the parent's
t->fpu, proc/proc.c:461, t = me() at proc/proc.c:391); and
arch/x86_64/hal/fpu.c:34, the return's FXRSTOR64, which needs none:
it runs only when owner and mark do not both name this CPU, and then
the area is the state (the simulator checks the read). Whole writes
of the caller's own area, which need none (the clear lets the live
registers go, as it must): arch/x86_64/hal/signal.c:120, the
handler's reset; proc/exec.c:354, exec's; arch/x86_64/hal/
fpu_image.c:79, rt_sigreturn's image (from syscall/dispatch.c:480);
scheduler/sched.c:140, a new thread's first act. Not a thread's area
but a clear of the caller's mark: scheduler/sched.c:166, a start
block's reset (thread_create_user, called from arch/x86_64/boot/
start.c:481 alone). The save that goes: arch/x86_64/hal/fpu.c:21,
fpu_user_entered, called at arch/x86_64/hal/user_entry.S:71 and
arch/x86_64/hal/trap.c:31 (emitted from hal/trap.lean's
`fpuCall`); its new place is before ctx_switch at scheduler/
loop.c:84 (emitted). The mark, in the area's frame past
the image: arch/x86_64/hal/fpu.c:29 (read), 35 (write), and
arch/x86_64/hal/fpu_prims.h:90 (the clear, from fpu.c:43 and 51).
The frame: threads/thread_alloc_unit.c:95 (made), 130 and 138 (kept
across a record's reuse, its bytes and its mark not reset). Nothing
else in the tree reads a thread's area (no core dump, no ptrace),
so no save of a thread live on another CPU is needed, which would
take a cross-call.
Added by this grain, and ACCEPTED by the owner (2026-11-12): the
forced save comes
before the mark's clear, at the head of fpu_area_copy and of
fpu_area_init, not inside fpu_image_copy. Both clear the caller's
mark first, so a save after it finds no pair and saves nothing
(`late`), and the read-only copies clear the mark too, so without
the save the live registers are lost (`noclone`: clone's parent
returns to ring 3 on its stale area). At the head of fpu_area_init
it also covers sched.c:166's clear; at the whole writes it costs one
FXSAVE64 that changes nothing. The design as written held on every
run with this placement.
(8) [done, 2026-11-12, 2d9484c, bcfa39b, c50753f] After (7), the larger model's: the third refinement in Lean
(a new hal/fpu_defer.lean beside fpu_lazy.lean, on the same two
words), the hook in the scheduler's switch composed as
fpu_loop.lean composes today's, hal/fpu.c regenerated, and the
forced saves at (7)'s sites. It edits the loop's program, so it
takes its turn with whoever holds scheduler/whole2.lean. Check:
the gate, and a differential case that reads the registers back
across a signal and a fork.
The design constraint, settled first (2026-11-12): the hook moves
no proved pc. scheduler/loop.lean and scheduler/whole2.lean are not
edited, and none of the families over their pcs (whole2*, loop_irq2,
loop_ipi2, loop_tso2, root_live2, root_fair2, threads/life2*,
hal/fpu_loop*) is ported. The program with the save before the switch
is a third program, hal/fpu_defer.lean's: whole2.lean's test with
the work at the head of the loop's body, as hal/fpu_loop.lean has it,
and `sync cur` put before the loop's one switch by a function of the
statement (`withHook`). It simulates whole2.lean's program
(`rel_reach`, model/Sim.lean): the hook's six instructions are no
step of the loop, at the switch's pc (`phi` sends 239 to 245 to
whole2's 182), since they write one floating-point word and three
locals the loop does not have. So the loop's theorems hold of the
program that has the hook, by the same argument that put the work at
the loop's head, and the emitted scheduler/loop.c is loop.lean's
statement with the hook's call printed as part of the switch
(scheduler/loop_gen.lean's `switchC`, the text from
hal/fpu_defer.lean's `hookCall`): what the existing switch step
calls, with the refinement saying so. Sound because the loop's
proofs take nothing from the switch being one instruction of C: its
facts at the switch (the count is 1, `cur` is the running thread,
`next` is claimed) are facts of the state, which the hook's
instructions leave as it is.
What changed from the brief, and why: the third refinement is not a
projection onto hal/fpu_lazy.lean's program, and cannot be: there a
thread's area is its state throughout the kernel, here it is stale
from ring 3 to the next forced save. What takes the area's place is
the state function (the registers of the CPU whose owner word and the
thread's mark name each other, else the area), and the invariant,
proved of the composed program directly as hal/fpu_loop.lean's is,
says that it is the ghost: hal/fpu_defer_inv.lean (`FInv`: `V`, a CPU
that holds a thread has its state in its registers; `area`, a stale
area is of a thread that is running on the CPU that holds it),
hal/fpu_defer_step.lean (`finv`) and hal/fpu_defer_thm.lean
(`user_registers_defer`, `no_other_in_ring3`, `state_is_val`,
`read_is_state`, `switch_saved`, `off_cpu_saved`, `val_step_defer`).
The model is the C's: fpu_area_init and fpu_area_copy both begin with
the forced save, so the whole writes have it too (grain (7)'s
simulator gave it to the reads only); a signal's delivery is a copy
out and a reset in two rounds of the work, with `schedule` allowed
between. hal/fpu_defer_sim.py now reads this program and checks every
clause of the invariant; its mutants are `noswitch`, `nocopy`,
`late`.
The stand-in to say wherever these are cited: `enr` stands for the
queues a waker pops, and the stub's wake of handoff threads
(thread_wakers.lean's `M`) is outside it);
F1b, the vnode count's two shares as one
theorem (in, 2026-11-11: files/vcount.lean, a composition of the two
proofs that re-proves neither; the backlog has what is proved) and
where the path walk arrives (files/; the reference kernel's
answers for forty-one forms of path are in user/t_file.c and agree;
in, 2026-11-12: the four readers of a path's text emitted,
files/path.lean -> path.c, each proved alone in path_run.lean, and
files/naming.lean, what a path names by the reference kernel's rules
and walk_names, the walk's function of the text arrives there under
the boot mount table, and files/walk_inv.lean, vnode.c's walk
computes that function: walk_arrives_names, whenever a CPU's walk
ends, r and w are what the path names, since with the mount
table's readers (files/mtab.lean) and the initramfs's lookup
(files/ifs.lean) emitted and in the program, a theorem of every
state it reaches with no choice left, and walk_arrives_boot for the
table this kernel has; the writes at a computed offset and two
pieces of arithmetic emitted, files/pack.lean; wound down
2026-11-12 at 87ba375: "F1b's row, Owed, in order" above is what is
left, as grains); F3b, the
terminal's line discipline emitted (in, 2026-11-11: devices/tty/
ldisc.lean -> ldisc.c, the five functions that run under the
terminal's lock, each proved to be a pure specification on lists,
in bounds and bounded, as a function run alone; model/Seq.lean is
the form of proof, new; the proof backlog has what is proved and
what is owed; the lock on n CPUs in, 2026-11-12, against the
lock's specification: devices/tty/ldisc_lock.lean; continued the same
day by a second session, still row F3b: each function's own
post-state through the interleaving and "the run alone is what
happens" as one theorem, `section_spec`; the same of the program with
the lock's real bodies, devices/tty/ldisc_real.lean; and under
x86-TSO, devices/tty/ldisc_tso.lean; and no lost wakeup, the
reader's wait and the wake around the discipline, over the sleep
queue's specification to a client stated by name:
devices/tty/ldisc_wait.lean, with ldisc_ready.lean, which found that
TCSETS on an empty queue woke nobody; mended in tty.c; next the
interrupt side stated and the signals on the specification, and
tty_input emitted, devices/tty/tty_io.lean -> tty_io.c; next
tty_read's loop emitted beside it); K1, the slab and
the thread cache emitted, every dynamically allocated kernel object
coming through them (memory_management/slab_alloc/slab*,
threads/thread_alloc*; in for the slab, 2026-11-11: slab.lean ->
slab.c, kmalloc, kfree and the grow, with no two outstanding objects
overlapping, none overlapping a free object's link, a freed object
back on the list of its class, the bad free dead and the section
bounded, read off the program with the adaptive lock's real bodies,
the frame allocator beneath it a one-step specification; the proof
backlog has which of the row's statements are false of this slab,
what is owed and what is the owner's to decide; its x86-TSO form
in too, slab_tso.lean; and in for the thread cache, 2026-11-12:
thread_alloc.lean -> thread_alloc.c, the cache's list, thread_alloc
and thread_free, a record handed out once and not cached while out,
the count the list, the section bounded, a unit made only for a
caller that may block, under SC and x86-TSO; thread_alloc_unit.c
keeps what is trusted; the row's proofs are in, and what they leave
is the backlog's; and, the coordinator adding it to the row, in for
the boot allocator, 2026-11-12: boot_alloc.lean -> boot_alloc.c, the
regions, the bump and the hand-over to the frame allocator, proved
for any map: the regions apart, no page freed twice, none of the
image, the module or a boot allocation, every other usable page
once; boot_map.c keeps the reading of the multiboot structures).
HACKING.md,
"Working in parallel", has what the first two waves taught.
Assignments made since by the coordinating session, under the
owner's instruction of 2026-11-11 to favour certainty of timely
completion (a session takes these from this paragraph, not from a
message): row C2, a bound on the whole cross-call, is B2's session's
(concurrency/xcall_bound*, over xcall.lean's and xcall_irq.lean's
agents, by model/Pace.lean), while its own remaining pieces wait for
the run queue's second family; M1's session has, while its steps 3
and 4 wait for the same, board row M3 (the page walker as an x86-TSO
participant: vm/kva_walk_tso and vm/space_walk_tso, in), the
region count's x86-TSO form (vm/kva_region_count_tso, in) and time/
(the callouts and the tick's bookkeeping emitted; tick.c calls
sched_tick and does not take its body); B1b's session has, with
concurrency/adaptive*, the scan (concurrency/lend*) and the requeue
(scheduler/runqueue*, sched.c), B1 keeping concurrency/turnstile* and
the walk; a session F3b has the terminal's line discipline (devices/)
and a session K1 the slab allocator and the thread cache
(memory_management/slab*, threads/thread_alloc*). The run queue's
level lists become doubly linked for the requeue, and that lands by
expand and contract so that main is never red: the new bodies as a
second module family beside the old (a second runqueue family and a
second whole family, nothing emitted from them), then B2 and M1 port
the modules of theirs that quote scheduler/whole.lean's pcs, then
B1b switches the emission and deletes the first family.
Further assignments (2026-11-12, the same authority), to sessions
whose rows are in: P1's session has the program loader, proc/exec.c,
emitted and proved (no arithmetic on a hostile image's fields wraps
or maps outside the user range; segments that share a page with
different permissions, board row P4; in, 2026-11-12: the walk of
the image, proc/exec_load.lean -> exec_load.c, `exec_elf_load`, with
`no_wrap`, the reads inside the file and their buffers and
`frame_page`, for every image; then, the reference kernel being the
oracle, thirty-three hostile images in the differential test
(user/t_exec.c, tools/mkhostile.py) and the loader reshaped until
both kernels agree on every one: segments placed as Linux's mappings
place them, whole file pages and then zero pages, a later segment's
page and permission over an earlier one's, which is P4; ENOEXEC
where Linux gives it and death by SIGSEGV past the point of no
return where Linux kills; the theorems re-proved of the new program.
Found on the way: Linux reads EI_CLASS and EI_DATA nowhere, refuses
an image with no program headers, and places nothing below
mmap_min_addr. The initial stack's layout is in too (2026-11-12,
proc/exec_stack.lean -> exec_stack.c, `exec_stack_build`): the
counts and every string's size checked before any copy, every write
inside the stack's mapping, the vectors below the strings, rsp
aligned, for any counts and sizes. Owed: a page past the file's end
that raises SIGBUS when touched, which needs vm/; that the loader's
loops end, today exec_page_frame's page bound; the exec buffer's
fill (pack_str) and exec_into's switch, trusted C still); M2b's session has the pipe,
files/pipe.c, emitted and proved (bytes conserved and in order, no
lost wakeup of a blocked reader or writer, end of file and EPIPE;
a checkpoint is in, 2026-11-12: files/pipe.lean, the program and its
flat form, 366 instructions over the lock's specification, and
files/pipe_sim.py, which checks on executions the ring's content and
order through ghost counts of the bytes written and read, a write of
at most PIPE_BUF going in whole, no word of a pipe touched after its
free, and a sleeper whose condition is true having a wake on its
way. Found reading the C: its close freed the pipe under another
closer's wake, a use after free between two CPUs each closing one
end; mended in pipe.c by a pin, and the simulator without the pin
finds it. The invariant's first layer is in (2026-11-12,
files/pipe_lock.lean, `pipe_mutex`: two CPUs inside sections of one
pipe's lock are one CPU, the holder's `l` its pipe and the owner word
its thread; 335 of the 366 instructions kept by one lemma and a
`decide` over the program's text, `edgeOK`, the 31 that exchange an
owner word or test the result a case each). The second is in
(2026-11-12, files/pipe_life.lean, pipe_life_step.lean, pipe_safe.lean:
of every reachable state, `touch_live`, an instruction that reads or
writes a word of a pipe names one that is allocated and not freed;
`counts_exact`, the counts are the ends in hand and in the box and
the closers pinned; `free_alone`, the one who frees has found them
zero and nobody else has anything of the pipe; over the lock's
specification, sequentially consistent). The third is in
(2026-11-12, files/pipe_ring.lean, pipe_ring_step.lean,
pipe_bytes.lean, with `hist` the proof's record of every byte written
to a pipe and `wtot`, `rtot` its counts: `ring_clean`, outside three
windows a pipe's head and len are in range, `wtot = rtot + len` and
the ring holds in order the history's bytes from `rtot`;
`write_bytes` and `read_bytes`, a writer leaves its section having
put its `k` bytes into the history at `wtot` and a reader having
taken its `got` bytes from the history at `rtot`; `hist_stable`, no
step changes the history below `wtot`; `write_atomic`, a write of at
most PIPE_BUF bytes is one section's, whole). The fourth is in
(2026-11-12, files/pipe_wake.lean, pipe_wake_step.lean,
pipe_wakeup.lean, the wait a loop on a sequence word read under the
lock and a wake its count up: `no_lost_wakeup_reader` and `_writer`, a
sleeper whose word is still what it read and whose condition is true
has a CPU between the store that made it true and its wake;
`eof_exact` and `epipe_exact`, a read returns 0 and a write gives up
in a hold in which no end of the other kind is open, in a CPU's hands
or in the box, and `read_waits_right`, `write_goes_on`, they wait or
go on in a hold in which one is; `poll_read`, `poll_write`, what a
poll reports is what the words said under its hold). All four are of
the program over the lock's specification, sequentially consistent.
Owed: the refinement to the lock's code, the emission with pipe_alloc.c
and pipe_prims.h trusted, the x86-TSO form, a bound on the section, cases for the reference
kernel. The program waits for room for a whole write of at most
PIPE_BUF where the C puts in what fits; but the file layer hands a
pipe chunks of at most SYS_WRITE_MAX, 256, so a longer write is
atomic per chunk only until files/rw.lean passes a pipe the whole of
it: ruled 2026-11-12, below, a staging buffer of PIPE_BUF, grain g7
of "The pipe's row, Owed, in order"; this session has stopped at
dbf5cb5, 2026-11-12, at the owner's wind-down);
S4's session has the audit of `this_ccb()->current` read in thread
context, which is two loads a migration can come between, with a
masked accessor in threads/thread_prims.h, and the handler's initial
FPU state as the reference kernel has it (hal/signal.c). A small
session mends two races in the boot test (the vm selftest's count of
free frames; two exact-line checks). Checkpoints: a module whose
every statement is proved may land before its headline theorem,
checked by the build, with its clause here saying what is owed
(HACKING.md, "Working in parallel").
From the owner (2026-11-12, 04:30 UTC), two things. First, the
decision the plan board lists first, on the wait of a cross-call, is
RATIFIED as recommended there (the first of its three options); the
session that analysed it, B2's, writes the decision's text into the
decisions below, beside "Cross-calls, realised", and the work as
small grains under row C2. Second, the week's usage is nearly spent:
the work turns to small, well-scoped sessions on the smaller model,
one grain each, and every session in flight on the larger one winds
down: it finishes the piece in hand to a proved, pushed checkpoint,
writes its row's "Owed, in order" in its clause here as grains (each
a paragraph: the files, the statement or change, the module to
imitate, and the check that decides it: a simulator, the
differential test, or a build with no sorry), and stops. New work
is taken from those lists.
From the owner, later the same day (2026-11-12, 15:00 to 16:40 UTC),
each recorded where its row reads it: the cross-call's masked wait
confirmed again (f974d81); the release that wakes one confirmed, and
fairness restricted to threads that use their slices (b93a2f2,
4a44b52, 9a0c412); a writable filesystem is in the MVP, so the walk
to a parent stays and is proved (2ed5ee9); the FPU save deferred to
the switch is a go (49384cb, grains (7) and (8) of S4's list); and of
the page walk's hardware lines in arch/x86_64/INVARIANTS.md, (a) is
confirmed and (b) is the owner's belief, with the remark that INVLPG
and a write of CR3 are write fences, so the difference is hard for
software to observe; (c), the accessed and dirty bits, is confirmed;
and with CR0.WP set ring 0 obeys read-only, confirmed; the local
APIC timer's delivery is timely up to a model-dependent limit, and
a store buffer is drained eventually (TIMER_SLOP and Fq there, both
symbolic and without a number). Still the
owner's: the microkernel write-up. Copy-on-write's three choices in
its first landing are ACCEPTED by the owner (2026-11-13, about
00:30 UTC, "plausible"): the kernel's own write fault on a shared
page is answered from the copy primitive, which breaks the share
and tries again, not by the handler resuming the write; the mark is
a software bit of the entry (PTE_COW) until mapping records exist;
and a copy out to user memory retries at most four times.
(The files and vm layering was answered on 2026-11-13: "Layer
cycle", among the decisions.)
Answered since (19:40 to 21:20 UTC): the slab's per-frame state is
confirmed (K1's row); the forced FPU save's place is as S4's grain
(7) put it;
the pipe's staging frame is taken per write (b9e08f7, g7a and g7b),
and NT at rt_sigreturn is kept as the reference kernel keeps it
(P1's G6).
From the owner, 2026-11-13, about 16:00 UTC: files/calls.c is
rewritten into get, use, put (F1b's g9, c1 first); and one
larger-model session may run for the heavy lifts beside the small
grains. It started on the lending walk's w4, then w5 (B1's row).
The lock order checked at run time: DECIDED by the owner
(2026-11-12, 21:45 UTC). A debug option that can be turned off,
and is left on in all testing. Nothing checks the order when the
kernel runs today: concurrency/LOCKORDER says debug-build
assertions read it, and none exists. The lending walk's
termination and freedom from deadlock assume the order of the
sleeping locks, so those come first. Owed, in order, as grains:
L1 (smaller model with care; alone; done, 8219a74). The
sleeping locks. Files:
a new trusted concurrency/lockorder.h and lockorder.c,
concurrency/adaptive.h, threads/thread.h, the Makefiles,
arch/x86_64/INVARIANTS.md (the trusted list), concurrency/
INVARIANTS.md, concurrency/LOCKORDER's first lines, HACKING.md.
Change: under a build option LOCKORDER_CHECK, on unless the build
says LOCKORDER_CHECK=0, each thread keeps the set of adaptive
classes it holds (one word; enum adaptive_class is already in
LOCKORDER's order). Taking a lock of class c panics, naming both
classes and the caller, if the thread holds a class at or after c,
or the other of kva and space, which never nest; a release clears
the bit; a try that fails sets nothing. Also panics: an adaptive
lock taken from an interrupt stub, and a thread that returns to
ring 3 or exits with the set not empty. The check is trusted C
around the emitted calls and moves no pc of any emitted program:
concurrency/adaptive.c stays byte for byte what adaptive.lean
prints, and every "matches" line stays. The word in struct thread
goes where no offset the assembly or a proof names moves
(hal/asm_offsets.h). With the option off the build is today's.
Check: the whole gate with the option on, which is then the
default for `make`, the boot test and the differential test; a
boot exercise that takes two classes out of order in a build made
for it and sees the panic; and one build with LOCKORDER_CHECK=0
that compiles and boots.
The way chosen (L1). The link, not a header: under the option the
root Makefile passes ld.lld --wrap for adaptive_acquire,
adaptive_release, thread_exit, user_return_prepare and
intr_dispatch, so every reference from another object (emitted C,
trusted C, entry.S) is bound to concurrency/lockorder.c's
__wrap_<name>, which checks and calls __real_<name>, the
definition. No source of an emitted file is read differently: with
the option on, all 101 objects but lockorder.o have the .text they
have with it off, and with it off kernel.bin is byte for byte
today's. Two words end struct thread's line 2 (lock_classes, the
set; lock_entries, the intr_dispatch entries the thread is inside),
where the record's size, 896, and every offset stay. "From an
interrupt stub" is masked inside an entry: a fault from ring 3
unmasks and may take space, and the boot CPU takes frame masked on
its idle thread before it first unmasks (start.c), outside any
entry; both are let through. The lock has no try, so nothing to
leave unset. `make lockorder-selftest` is the boot exercise.
L2 (smaller model; after L1; done, 6487b37). The core locks
the same way, per CPU, from LOCKORDER's ranks for them, with the
count of core locks held that the cross-call's assertion wants ("an
initiator holds no core lock"): a spinning lock taken out of rank
order, or an adaptive lock taken or a cross-call issued with a core
lock held, panics. Same rule: trusted C around the emitted calls,
no pc moved. If a core lock's order in LOCKORDER is not total, list
the pairs it leaves open and stop there.
The way chosen (L2). L1's link, four more names: corelock_acquire,
corelock_release, corelock_serve and xcall_issue. The order over
the core classes is total (no two share a layer and a rank):
kvaregion, kstack, tcache, callout, sleepq, rq, console; no pair
is left open. A core lock has no class word, and struct corelock
gains none (the CCB's line offsets): lockorder.c reads the class
from the address, over every instance there is (sleepq_lock[],
each CCB's rq_lock and pin_lock, callout_lock[], kva_region_lock,
thread_cache_lock, and the two that are static where they are
defined, console_lock and kstack_lock, which the link takes from
copies of printk.o and kstack.o with that one symbol made global,
their sections byte for byte the object's); an address in no class
panics. Each CPU keeps the core locks it holds in the order taken,
and their count, in lockorder.c's own array, written by its CPU
alone and masked. A lock is a CPU's: preemption is off from its
acquire to its release, and the sleep queue's lock held across the
switch is served on the same CPU by the thread switched to. The
acquire's check is made before the acquire, under a preemption
reference of its own, so the CPU checked is the CPU that takes it.
Panics: a class before one held, or the same class held (but for
sleepq at a higher index, the requeue's nesting, lower first); an
adaptive lock taken, or a cross-call issued, with any core lock
held on the CPU; a core lock released or served that the CPU does
not hold. Interrupts: rq (schedule, sched_finish, the wake list's
drain, make_runnable_here) and callout (callout.c) are taken
masked for the whole section; sleepq, kvaregion, kstack, tcache and
console are not, and an interrupt may arrive inside their
sections. That is safe for the record: no stub takes a core lock
today (the tick's, the reschedule's, the cross-call's handlers and
the two devices' posts reach only the wake list's lock-free push,
an IPI and the handoff), the reschedule at an interrupt's exit runs
only with the preemption count zero, which a held core lock rules
out, and since the record is written masked a stub that one day
took a core lock would nest above the interrupted context and be
checked against what it holds. The check did not fire on the
kernel as it is: the boot test and the differential test pass with
it on. Not checked, and left open in LOCKORDER's reading: a core
lock taken holding an adaptive one, against the mixed order of the
two kinds (frame, of memory_management, under kstack, of vm, would
break the layers; nothing does it that the tests reach). `make
lockorder-selftest` boots four kernels: L1's, and three that take a
console-class lock and then an rq-class one, a cross-call, a
tty-class adaptive lock, each passing on its panic.
Cut by the coordinating session (2026-11-13, 04:35 UTC), the rows'
own smaller-model grains being nearly all done; the owner may strike
either:
X1 (smaller model, by imitation; alone; done, 47aabb0). lib/string.c
emitted. Done: memcpy, memset, memcmp, strlen and strncmp are proved
in lib/string_run.lean and emitted; their object calls nothing.
strstr stays trusted in lib/strstr.c: it returns char * from a
const char *, and the printer has no cast that drops const (wanted:
a cast Expr, or a Ctx.convert the caller can set).
Files: a new lib/string.lean and string_gen.lean, lib/string.c
(then generated), lib/Makefile, the root Makefile's check line,
lakefile.toml, arch/x86_64/INVARIANTS.md's trusted list. Six
functions (memcpy, memset, memcmp, strlen, strncmp, strstr), each
its specification over the model's bytes, as files/path.lean's four
readers of a path's text are (path_run.lean) and syscall/ucopy.lean's
copies: the bytes written are exactly the range's, nothing outside
it is written, and the value returned is the function's of the bytes
read. The compiler may call memcpy and memset on its own: the
emitted bodies must not be compiled back into calls of themselves
(keep the flags the trusted file is built with). If strstr's two
loops do not go by imitation, emit the other five, leave strstr
trusted with its line, and say so. Check: the whole gate.
X2 (smaller model; alone; stopped on a finding, 2026-11-13). The lock order's mixed case, which L2
left unchecked: a core lock taken while an adaptive one is held is
legal in general, so the check is of LOCKORDER's layers only (a
core lock of a layer before the held adaptive lock's is out of
order). In concurrency/lockorder.c as L1 and L2 are, no emitted
byte changed. Only if LOCKORDER orders the two kinds against each
other; if it does not, write that and stop. Wanted: the owner's
word, 2026-11-13.
X2, FOUND (2026-11-13), and stopped; nothing of the check landed.
LOCKORDER does order the two kinds against each other: its rule
("a thread holding a lock in one layer takes locks only in later
layers, or in the same layer at a higher rank") names no kind, and
vm (kva and space 0, kvaregion 1, kstack 2) and devices (tty 0,
console 1) rank both kinds in one sequence. The check written: in
corelock_acquire's wrapper, after the core check and in the thread's
own context (not masked inside an entry, not before the scheduler),
a core class whose (layer, rank) is at or before that of an
adaptive class the thread holds panics "core <c> taken holding
<a>"; the release wrapper clears the class's bit before the release
proper, whose first write frees the lock, so the turnstile chain it
takes is not checked against it; `make lockorder-selftest` case 5,
console under the demo lock, panics as wanted (cases 1 to 5 PASS),
and `make` has no warning and every "matches" line. It fired on the
boot test, every run, threads 11 and 12: "core rq taken holding
demo", caller sched_pick. Kernel threads hold demo (arch, last
layer) across demo_lock_round's spin, which calls nothing (start.c);
the tick preempts them: entry.S calls sched_irq_exit after
intr_dispatch (so outside the entry count), which calls
schedule(SCHED_YIELD), which takes the run queue's lock (scheduler)
in sched_pick. Any adaptive lock of a layer after scheduler (demo,
and tty, devices) held at a preemption does the same. Not a
deadlock (a core holder takes no adaptive lock, L2), but against
LOCKORDER's text as written. For the owner: whether a preemption's
or block's run-queue and sleep-queue locks count as taken by the
preempted thread (then demo and tty are out of place, or must not
be held preemptibly), or LOCKORDER says the switch's locks are
exempt (the check then skips sched_irq_exit and the switch). The
diff, 97 lines in lockorder.c and .h, the Makefile, concurrency/
INVARIANTS.md and HACKING.md, is the description above; redone in
minutes once the rule is decided.
RULED by the owner, 2026-11-15: "scheduler's spin locks are honorary
leaf locks everywhere." So a preemption's or a block's run-queue and
sleep-queue locks (the scheduler's core-lock classes) do not count
against what the preempted or blocking thread holds: they sit below
every lock of every layer, taken last and holding nothing while
held but each other in their own order.
X9 (done, 2026-11-15: f9eb07b) (smaller model; alone in concurrency/LOCKORDER, lockorder.c and
.h): X2 redone under that rule. LOCKORDER says it in the owner's
words, with which classes are the scheduler's (by their layer, not
by a list that can go stale); the mixed check exempts exactly those
classes and no other; `make lockorder-selftest` gains a case that a
scheduler class taken holding an adaptive lock passes and keeps case
5 (console under the demo lock panics); the boot test is silent.
concurrency/INVARIANTS.md and HACKING.md say so.
X9, DONE (2026-11-15, f9eb07b). LOCKORDER says the rule in the
owner's words, naming the classes as the scheduler layer's core
classes. Audited: under sleepq only rq and, in a requeue, a higher
sleepq are taken (the futex's copy-in, preemption off, takes no
lock); under rq nothing; both are leaves. lockorder.c: a core lock
at or before (layer, rank) of an adaptive class the thread holds
panics "core <c> taken holding <a>", in the thread's own context,
the scheduler layer's classes exempt and no other; and any other
core class taken under a scheduler one panics (the leaf half).
`make lockorder-selftest` 1 to 6 PASS (5: console under demo
panics; 6: rq under demo passes). The gate: `make` no warning, 62
"matches"; boot and diff PASS, silent about lock order. No proved
module or Guarantees row needed a change (runqueue2.lean already
has rq innermost). For the owner: the ruling's "adaptive or core"
also admits rq under a core lock, but case 2 (rq under console)
still panics, as the brief kept it; no kernel path meets it (a
core holder is not preempted, does not block, and console wakes
nothing).
X3 (done, 2026-11-13: ec48882, ad0184f) (a trial, on the owner's word of 2026-11-13; smaller model with
care; alone, in a directory of its own). An exhaustive check of
liveness on the model's own programs, beside the simulators' random
runs. Lasso (github.com/verse-lab/Lasso, the LTL model checker
under the Veil framework; its verdicts are proved in Lean of a
successor function with finitely many reachable states) is run over
model/Sem.lean's `step` for a small instance. Not a proof framework
for this tree, and nothing the build cites: Veil's temporal proofs
end in "eventually" where model/Progress.lean ends in a bound. In
tools/lasso_trial/, a lake package of its own that requires this
one by path and Lasso at a pinned commit (342cf40, with the Lentil
it pins); the root lakefile, the root `make` and the gate do not
know it. Decided by, in order: (1) it builds, LEAN_NUM_THREADS=2;
(2) concurrency/corelock.lean's `prog` at two and at three CPUs:
under weak fairness of each CPU's step, a CPU that has begun to
acquire comes to hold the lock: no violation; and a mutant of the
program that must starve a CPU is reported with its loop; (3) a
program of some hundreds of instructions where a simulator has a
must-fail case for a wait that never ends: devices/tty/tty_rw.lean
with the settings' mutant its simulator catches (tty_rw_sim.lean's
header), the unmutated program beside it; (4) a table: program,
CPUs, the instance's bounds, product states, wall time, peak
memory, or where a run was given up; (5) a verdict in a paragraph
here: whether this earns a place in HACKING's "check on executions
first", for which sizes, and what a `choose` and a `call` cost it.
A "no violation" is a run of compiled code, a check as the
simulators are, not a theorem.
X3's results (2026-11-13; tools/lasso_trial/, its README says how
to run each line; four cores, `LEAN_NUM_THREADS=2`; each run under a
watchdog giving up at thirty minutes or 4 GB resident).
(1) Builds: Lasso, Lentil, batteries and aesop fetched and built in
5 min 05 s, 1.9 GB peak; the import of tty_rw.lean through the tree
by path, 2 min 08 s, 3.4 GB. Lasso's README example (the token ring)
runs and answers as its README says. Added outside the tree: `St`,
a canonical finite form of a `Sys n` (pcs, each CPU's nonzero
locals, memory's nonzero words, sorted arrays), deriving `Hashable`
and `DecidableEq`, `BEq` the decidable equality's; the successor is
Sem.lean's `step` on `St.toSys`, read back with the support the
instruction's write and assignment add (a program with `switch` or
`ctxinit` is refused: contexts are not encoded); each step carries
the edge atom `step<i>`, and weak fairness of CPU i is `□◇ step<i>`
(a CPU is always enabled). `FiniteReach` is not proved, so a "no
violation" is not Lasso's theorem either. (2) The core lock,
`(⋀ WF(stepᵢ)) → ⋀ □(begunᵢ → ◇holdᵢ)`, begun pcs 1 to 7, hold
`inCrit`; tickets grow forever, so every word and local is taken
modulo K (n + 1 for the program, 2 (n + 1) for the mutant, argued in
CoreLock.lean); the mutant serves two tickets per release (pc 9
adds 2); the control is the program with no fairness. (3) tty_rw's
`progR`, `□(answerableᵢ → ◇¬waitᵢ)`, answerable the simulator's own
check (wait pcs 359 to 365, no CPU in a call, `Spec.ready`); the
mutant `del 515`, the settings' wake, as the simulator's `edit`
makes it; `choose` bounded per pc (f any, n 1, c 'a', r 0, start 0,
req TCSETS, arg 0, ICANON 0 or 1, VMIN 1, other settings 0, bounds
of at most 4 whole, the rest 0); memory unbounded.
(4) The table: program | CPUs | bounds | reachable states | product
states | wall | peak | answer.
corelock | 2 | K 3 | 2,548 | 8,749 | 0.14 s | 74 MB | no violation.
corelock mutant | 2 | K 6 | 516 | - | 0.05 s | 70 MB | violation, stem 72, loop 9.
corelock, no fairness | 2 | K 3 | 2,548 | - | 0.05 s | 71 MB | violation, stem 128, loop 5.
corelock | 3 | K 4 | 653,195 | 3,536,683 | 3 min 30 s (count 5 s, check 204 s) | 3.06 GB | no violation.
corelock | 3 | K 8 (first try) | - | - | 3 min 41 s | 4 GB | given up in the count.
corelock mutant | 3 | K 8 | 40,821 | - | 0.30 s | 90 MB | violation, stem 371, loop 13.
corelock, no fairness | 3 | K 4 | 653,195 | - | 5.1 s | 443 MB | violation, stem 181, loop 5.
tty_rw mutant, check alone | 2 | as above | - | - | 10 min 31 s | 4 GB | given up, no answer.
tty_rw, count | 2 | as above | more than 16,000,000, 9,000,000 still to expand | - | 1 min 36 s | 4 GB | given up.
tty_rw, check alone | 2 | as above | - | - | 10 min 58 s | 4 GB | given up, no answer.
tty_rw, probe | 2 | as above | the first 3,000,000 breadth-first | - | 27 s | 0.8 GB | seq at most 2, ring length at most 2, 38,260 pc pairs.
Lasso reports product states only with an `.empty`, and nothing of
a search in progress. Four CPUs were not tried: three took 3 GB.
(5) Verdict. It earns a line in HACKING's "check on executions
first" for small closed protocols, a lock's tens of instructions at
two and three CPUs, beside the simulators and not in place of them:
exhaustive where they sample, fairness stated once and not
scheduled by hand, a counterexample a stem and a loop of pcs that
read at once, two CPUs in under a second and three in minutes. It
does not for a program of hundreds of instructions: tty_rw at two
CPUs never finished, and did not find in ten minutes the settings'
mutant the simulator finds in seconds. The program is infinite as
written (the sequence word counts forever, the ring holds 4096
bytes), and even its first three million states, every word at most
2, are 38,260 pc pairs times the locals. What a `choose` costs: one
successor per value, and since most bounds are 2^64 every instance
needs bounds picked by hand per pc, which become an unchecked part
of the claim; a value that grows (a ticket, a sequence word) needs a
quotient argued by hand per program (modulo K here), which the
checker does not check either. What a `call` costs: nothing as a
call, since the flat program is all the checker sees, but every
callee's locals become state of its CPU, dead or not (the
encoding keeps every local the model keeps), and a trusted call
written as a `choose` adds branches. The check itself is the cost:
at three CPUs 204 s and 3 GB against 5 s for a plain search of the
same states. Recommended: tools/lasso_trial as it stands, for a
liveness check before a ranking proof of a protocol under about
fifty instructions with finite or quotiented values, two and three
CPUs; the random simulators for everything larger.
X4 (on the owner's word of 2026-11-13; done, 2026-11-13, commits 77191a2 (root:
backed 0, backed in part 10, not backed 3) and 6ed0132 (scheduler: backed
0, backed in part 12, not backed 4); smaller model with care;
alone; the coordinating session reads the result). The index of the
root's Guarantees. A new Guarantees.lean at the root (a lakefile
root, a line in the root Makefile's check, README's tree, HACKING's
table, and one sentence in the root INVARIANTS.md that names it).
It proves nothing new. For each Guarantee of the root INVARIANTS.md,
in that file's order: its text in a comment; then, for each theorem
of the tree that backs a part of it, a theorem here whose statement
is that theorem's statement written out again in full, hypotheses
and instance bounds included, and whose proof is the theorem's name
(so a change upstream breaks the index and is read again); then an
entry in one table `index` (a structure: the Guarantee's name; a
status of three, backed, backed in part, not backed; the theorems
by name; the instance the theorems are of, as the Lean has it (CPUs,
threads, levels, tables); the trusted links, each a _prims.h
contract or a line of arch/x86_64/INVARIANTS.md by its heading; and
"not covered", in a sentence each). A Guarantee, or a clause of
one, with no theorem is an entry that says so: no sorry, no axiom,
no theorem stated to stand in for it. The build prints the count of
each status. Written from the Lean statements, not from the
INVARIANTS files' "Proved" notes: where it is not plain that a
theorem backs a clause, the clause is "not covered" with the reason.
Known before starting, to be confirmed or corrected from the Lean:
the theorems are of test programs at fixed sizes, not of the linked
kernel; bounds count model steps of the CPUs waited on; no theorem
states freedom from deadlock of the whole; the scheduler's wakeup
latency is three stretches and not one statement. No proved file,
no emitted byte changes. Second, if the first is in: the same for
scheduler/INVARIANTS.md's Guarantees, in scheduler/Guarantees.lean.
X5 (on the owner's word of 2026-11-14, "do A and C"; smaller model;
alone in the Makefiles; done, 2026-11-14, at c8ca688). `make -j`
without races, and every proof root named. Found by reading the
Makefiles (2026-11-13): a rule with several targets (`a.c b.c:
FORCE`) runs its sub-make once a target,
side by side under -j, on the same x.c.tmp; `$(USER_PROGS)` the
same; several `lake build` at once in one workspace; and seven
lakefile roots were named by no Makefile until the coordinating
session's gate built them by hand. The mend: one `lake build` of
every root as the root make's first step, so that lake sees the
whole graph and the later lake lines find nothing to do; one phony
generation target a directory, its outputs depending on it (no
`&:`, GNU make 3.81 must still work); every lakefile root named by
a Makefile, and a check in `make` that fails when one is not;
files/Makefile's vncall.o gains resolve_prims.h. LEAN_THREADS stays
the one cap on lake's and lean's pools (mk/flags.mk) and its default
stays 2; -j is for the C and the generators. The check: from a tree
whose proofs are built, with the C objects, the generated C's stamps
and build/ removed, `make -j8` five times over gives build/kernel.bin
and every emitted C file byte for byte as serial `make` does, zero
warnings, every "matches" line; then the gate. HACKING's "Rules that
follow" and "Memory" say which knob is which.
X5, done (2026-11-14, c8ca688). The races, by rule: (1) the root
Makefile's generated-C rules, thirteen with several targets each,
ran a directory's sub-make once a target, side by side under -j on
the same x.c.tmp (and serially ran each `check` once a target: 548
"matches" lines for 62 files, now 62); now one phony gen-DIR target
a directory. (2) `$(USER_PROGS)`, one `make -C user` a program; now
one user-progs target. (3) The generator lines' `lake build`, in
the sub-makes and across directories, and Guarantees' beside them:
lake 4.35 has no lock. Now the sub-makes are .NOTPARALLEL, the
gen-DIR targets are chained order-only in serial order, Guarantees
waits for all of them, and the first step builds every root, so at
most one lake process runs at a time and the later ones find
nothing to do. (4) Roots named by no Makefile: model.DRFStart and
concurrency.turnstile_tso, now prerequisites of the generators that
import them (hal's fpu, concurrency's turnstile); tools/lean-
roots.py check fails `make`, naming the root, when one is not. (5)
Header prerequisites missing from subdirectory .o rules (the root
build uses -MMD and was not affected): vncall.o's resolve_prims.h
and fifteen others. (6) The sub-make lines, run through $(GEN),
warned under -j that the jobserver was gone; they carry `+`. No
`&:`, nothing GNU make 3.81 lacks. Checked on four cores: serial
`make` zero warnings and every "matches" line; five times, with
build/, the objects and the temporaries removed and the generators
touched, `make -j8` (about 3 s each) gave build/kernel.bin and the
62 emitted files byte for byte as serial `make` did, zero warnings;
the gate passed. A no-op `make` took 5.0 s before, 1.2 s after,
serial or -j8.
X6 (on the owner's word of 2026-11-14, "do D with Fable"; larger
model; taken, 2026-11-14; done the same day, below). The older step
theorems by the newer method. Measured
2026-11-14 on a clean build (four cores, LEAN_THREADS 2): of the
first 81 modules, half the module-seconds are in seven and 78% in
step-theorem windows, which run one tactic an instruction where most
instructions are routine (files/fd_w1.lean: 26 of 30 cases are
`fd_local`); threads/life2_inv.lean (`neutral_step`, a table by
`decide +kernel`) and life2_tok settle those by one lemma and a
check of the text. The slowest of the old windows are redone that
way, statements unchanged, slowest first by the clean build's
profile (the coordinating session gives the list), each with its
time before and after. Where the lemma is the same across two
programs it goes to model/, once.
X6, the diagnosis (2026-11-14, before any rewrite). The hypothesis is
half right. The windows do run one tactic an instruction and most
instructions are routine, but the seconds are not in the number of
cases: they are in the shape of the closer that every case ends in,
routine or not. Lean's profiler on scheduler/loop_w1 alone, one thread:
48 s, of which simp 38 s, the other tactics 6 s, the kernel's check 0.3
s; nothing in the statement's elaboration, the walk of the program's
list, or the kernel. concurrency/turnstile_step alone: 222 s, simp 167
s, the other tactics 35 s, the kernel 2 s. The closers (`cpuok_closer`
in scheduler/loop_tac.lean and in concurrency/turnstile.lean, `sp_ok` in
vm/space.lean, the last bullet of `t_local` in
concurrency/turnstile2_step.lean) all take the old state's CpuOK apart,
split the new one's into its N clauses, and then for each clause's goal
run a `simp ... at *` and a `simp_all` over all N old clauses, none of
them yet reduced at the pc (a range such as `2 ≤ 5 ∧ 5 ≤ 5` is still
there for `simp_all` to decide, N times over): N squared simplifications
a pc, with N = 57 (loop), 83 (space), about 40 (turnstile). A pc costs
four to eight seconds whatever its instruction is.
What was tried on copies, the statements and the lists of cases
untouched: the old clauses cut once, before the split, by one `simp
only` with the pc, the role definitions, `Nat.reduceLeDiff`,
`Nat.reduceEqDiff` and the propositional units, so that the clauses out
of force are gone and the rest are plain facts; then each clause's goal
simplified alone, and the old closer's last step (`simp_all <;> omega`;
in space `first | omega | assumption | ...`) on what is left. Seconds
alone on one thread, before and after: loop_w1 45 and 8, the twelve
windows together about 800 (lake's figures in this build) and 131;
turnstile_step 222 and 25; turnstile2_step 415 (lake's) and 53; the six
space windows about 1,000 (lake's) and 85. Every case passes as it is
written. A variant that adds the cut and leaves the closer otherwise as
it was: loop_w1 13, loop_w9 25 (against 8 and 14).
So the table of neutral instructions (threads/life2_inv.lean's
`neutral`) is not what these families need first. It would take the
routine pcs, sixty to eighty in a hundred, off a cost the cut has
already divided by six to ten, at the price of each invariant stated a
second time as data (a range and a read set a clause) with the proof
that the two agree; by seconds saved an hour it comes after carrying the
cut to every family whose closer has this shape. The order taken: the
loop's windows (under most of scheduler/ and threads/, so one landing),
space, turnstile and turnstile2, then vm/cow_step, the sleep queue's
windows and the rest of the coordinating session's list, each diagnosed
the same way before it is touched. Not yet looked at:
scheduler/whole2_dw, syscall/dispatch, boot_alloc_inv, the lend walk,
vnode and fscontext.
X6, done (2026-11-14; 9783d01 to 06a86e4, the gate whole on that tree:
62 "matches" lines as before, no warning, the boot and differential
tests PASS). No statement changed, no emitted byte, no axiom pin. The
hypothesis held in part. Most cases are routine, but in eleven of the
thirteen modules below the cost was not their number: it was a closer
that did N squared simplifications a pc, at routine and special pcs
alike (scheduler/loop, vm/space, vm/cow, turnstile, turnstile2,
whole2_j, the frame allocator: every clause's goal given every old
clause unreduced; the lend walk's step: every goal trying the clauses in
turn), and in lend_walk2_count eleven hard cases that split on undecided
numerals (its 228 routine cases cost 15 s together). There the remedy is
model/Cut.lean, the old clauses reduced once at the pc before the split,
with every case as it was written. The table of the text
(model/Frame.lean) was what was wanted in scheduler/whole2_dw, two facts
evaluated at each of 239 instructions, and took a last third off
lend_walk2_count. Seconds, each module alone on this container (four
cores, two threads, `lean` as lake runs it, cold), peak resident
gigabytes and .olean megabytes, before and after:

    modules                       s before  after   GB        MB
    scheduler/loop_w1..12            801     146   1.0 0.7   29   29
    vm/space_step_a..f               969      88   2.1 1.2   29   34
    vm/cow_step                      508      71   3.7 3.1   61   61
    concurrency/turnstile             85      23   1.5 1.2   19   19
    concurrency/turnstile_step       137      17   1.8 1.0   11   11
    concurrency/turnstile2_step      399      35   4.0 1.6   21   22
    concurrency/turnstile2_step2     112      10   1.4 0.8    9    9
    scheduler/whole2_j                93      37   2.2 1.5   38   39
    scheduler/whole2_jf               89      33   2.1 1.5   35   36
    scheduler/whole2_dw              229       4   3.8 0.8   79    1
    page_alloc/frame                 104      26   1.9 1.6   17   17
    concurrency/lend_walk2_step      277      80   4.7 2.5   62   63
    concurrency/lend_walk2_count     199      20   1.8 1.4   38   21
    together                        4002     590

(The loop's 801 is lake's figures in this session's first build, w1 and
w7 alone being 48 and 84 against 45 and 85 there, and its sizes those
two windows' scaled; a second run of three of the "after" rows came
within a tenth. Against the coordinating session's figures for the same
modules, about 3,800, the saving is about 3,200 of its build's 8,536
module-seconds.) HACKING.md, "Slow step theorems", is the recipe: how to
tell which of the two a module needs, the closer, the table, the traps
met.
Left alone, and why. files/fd*.lean: c16's until it was done (806
instructions now, nine window modules, by far the build's largest cost),
then diagnosed and not taken. fd_w1's first window alone, one thread,
traced: thirty pcs in about 100 s, the kernel 5 of them; an arm of
`fd_local` is 1.7 s, of which `loc_close` 0.8 (LocOK's 110 clauses, each
goal cut alone in about 7 ms and then closed at once), `glob_close` 0.4
and `open_k`, the holder's and the view's closers the rest. Nothing
there is a square: fd_step's `open_k` already reduces the old clauses
once. What is left is the number of pcs times the number of clauses,
which only the table removes (some four fifths of the 806 pcs are
`fd_local` or a branch of it), and that is LocOK, GlobOK, the holder's
clauses and the view restated through classes of the pc, with
files/fd_regen.py emitting a case only for the pcs that fail the check
and a gate of the nine modules a try: a row of its own (X7, below). The
windows generated by scheduler/sleepq_regen.py and the vnode's and
fscontext's (about 320, 390 and 170 s in this build): the same, closers
already linear; sleepq_w3 alone on one thread is 153 s, simp 66, the
other tactics 50, the kernel 7, with no one cost to remove; a table
needs LocOK, GlobOK and the holder's clauses as data (HACKING says how
an invariant is written so that it is). memory_management/boot_alloc_inv
(164): one CPU, 77 clauses closed by name, linear already; the table
likewise. syscall/dispatch (263): its closer is cut; a thousand
instructions in one module with the model and the emitter's source,
where S1b's constant is also owed; not profiled past that. vm/space.lean
(186) and concurrency/adaptive.lean: their special steps use the old
closers inside modules that are not to be edited; vm/kva.lean (110) has
space's closer and three modules above it, a quarter of an hour by
vm/space_step_tac.lean's pattern, not on the list. lend_walk2_level
(84): lend_walk2_step's change gave 54 s with four cases to mend, under
a third, and was taken out again. threads/thread_life_step (83) and
scheduler/runqueue2_thm (67): read, not profiled; the first is a table
already for 195 of its 271 instructions. The turnstile2_w* modules carry
copies of turnstile2_step's closer (15 to 35 s each) and were not
touched. files/walk_own took 266 s in this build and was on nobody's
list: its dispatcher's `match` on the pc (HACKING, recipe 16) is the
suspect, not looked at.
X7 (the owner's "do D with Fable" carried on, 2026-11-14; larger
model; taken, 2026-11-14; done the same day, below). The table,
where X6 left it. After X6
the descriptor
table's family is the largest cost in the build by far: c16 made
its step theorem twenty-seven windows in nine modules (fd_w1 to
fd_w9, about 1 min 40 s and 4 to 4.7 GB each by c16's and the
gate's figures), with fd_inv and fd_tso about 6 minutes each; four
such windows at once pass 16 GB, which is why LEAN_THREADS stays 2
on the cloud containers. X6 found fd's closers linear already, so
what is left is model/Frame.lean's table: the invariant's clauses as
data (a range and a read set a clause, HACKING, "Slow step
theorems"), the routine instructions settled by evaluation, the
special ones as they are. First the fd family, by its generator
(files/fd_regen.py); then, as far as the session reaches, the
others X6 named as wanting the same: the sleep queue's windows, the
vnode's, fscontext's, boot_alloc_inv, and files/walk_own (266 s, on
nobody's list; diagnose it first). Statements unchanged; seconds
and peak gigabytes before and after for each; a family lands only
if it is a third faster or a third smaller in memory.
X7, the diagnosis (2026-11-14, before any rewrite). X6's guess is
right as far as it goes, and the table alone is not enough. Lean's
profiler on one window of files/fd_w5 alone (pcs 360 to 389, one
thread): 80 s and 2.0 GB resident, so a module of three windows on
two threads holds two at once, which is the 4 GB and more; simp 29
s, the other tactics 27 s, the kernel 5 s, instance search 5 s. By
macro, a pc of any kind costs about 2.3 s: `loc_close` 0.85 (the new
record's LocOK split into its 107 clauses, each cut and closed
alone), `open_k` 0.6 (140 old clauses taken apart and cut at the
pc, of which a dozen to two dozen are in force), `glob_close` 0.35
(33 clauses), the three held lists 0.3, the stakes 0.1, and the
walk down the listing to the instruction 0.15. Nothing is squared
and no one step is the cost: the cost is that every pc handles
every clause, in force or not, carried or not. A table of the
instructions that change nothing the invariant reads (model/
Frame.lean; threads/life2_inv.lean's `neutral`) was tried on the
text first, by a script that reads the roles, the 140 clauses, the
stakes and the held lists out of files/fd.lean and checks each
routine instruction against them: of the 635 pcs closed by
`fd_local`, 265 pass (the rest begin a clause's range, assign a
local a clause in force reads, or branch on what a role tests), so
the table by itself takes a third of the pcs and leaves 541 at
full price. What is wanted is the same data used at every pc: the
invariant's clauses as a list (each an antecedent that is a
formula of pc tests and local tests, the locals its fact reads,
and the fact), a check by the kernel that a clause in force after
the step was in force before it with nothing it reads written,
and one lemma that such clauses are carried; a pc then proves
only the clauses the check does not carry (one to five), from only
the old clauses in force, both lists known to the generator from
the text. The neutral instructions are the case with no clause
left, and those go to a table with no tactic at all. The data is
generated from fd.lean's text and tied to LocOK, GlobOK, `stake`
and the held lists by theorems, so the script is trusted for
nothing.
X7, done (2026-11-14; 51be792, 2a26e8e, 7bdfa0e, 3382ccf; the gate
whole on each of the two trees pushed: 62 "matches" lines, no
warning, the boot and differential tests PASS). No statement changed,
no emitted byte, no axiom pin. Three things were found and two
methods made, both in model/ as new files that nothing else imports:
model/Clause.lean (with its reader, model/clause_gen.py), a per-pc
invariant as data with the lemma that carries the clauses a step
cannot change; and model/Trie.lean, a check the kernel runs over a
listing without the walk to each index. HACKING.md, "Slow step
theorems", has both recipes and the traps. Seconds, each module alone
on this container (four cores, two threads, `lean` as lake runs it,
cold), peak resident gigabytes and .olean megabytes, before and
after:

    modules                    s before  after    GB          MB
    files/fd_w1..9                1228     315   4.9  1.2   120   14
    files/fd_inv                   401      40   5.3  1.3    10   13
    files/fd_tso                   367      14   5.0  0.9     8    8
    files/fscontext_w1..2           98      50   2.7  1.0    57   14
    files/vnode_w1..5              267      89   2.4  0.8    71    8
    together                      2361     508

(GB and MB are the largest module's of each row. The data modules
the windows now import, fd_data, fscontext_data and vnode_data, are
8, 2 and 2 s more and 0.6 GB. Lake's figures for the same modules in
this session's first full build, beside its own experiments, were
3,350 s; in the gates after, 500.) The descriptor table's windows:
of 806 pcs 288 are closed by the kernel's check alone, and the other
518 prove one to five clauses each, 0.6 s a pc where every pc was
2.3; a step that moves a reference opens the one entry of a held
list that changes and leaves the list folded. fd_inv and fd_tso
were not the closers' kind of
cost at all: their `decide +kernel` chunks indexed the 2457
instructions and the pc map's table by a walk from the head at every
pc, quadratic, and are linear now with the chunk theorems' statements
as they were.
Left alone, and why. The sleep queue's windows (213 s, 3.8 GB):
profiled (scheduler/sleepq_w3 alone: simp 67 s, the other tactics 55,
the kernel 9), the same profile as fd's and the same closers, so
the clauses carried is what it wants; not done, because its
invariant is not all in the reader's fragment: facts read the pc
through a function (`lk1 c`: one local inside a range, another
outside), which a clause's frame proof refuses, and beside LocOK and
GlobOK it has HoldOK over a witness and the views' equality. LocOK
and GlobOK alone could be carried with the clauses that read `lk1`
split in two by its range; a session's work with fd_regen.py as the
pattern. memory_management/boot_alloc_inv (179 s, 5.2 GB): profiled:
tactic execution 141 s, simp 4; the time is `omega`, called 77 times
a pc by `pull` to decide each clause's range and again by `closer`'s
first alternative on each clause's goal. Tried: the ranges by
`decide` after `rw [hp]`. It compiles all but six cases, whose
clauses' guards need a fact from the context that only `omega`
finds, and a guard that tries `decide`, fails fast on a false
numeral test and falls to `omega` otherwise passed the 6 GB limit
as written; left with the old proof. The remedy is its clauses as
data too (they are `range → fact`, 77 of them, one CPU), which
needs model/Clause.lean's lemma stated for its `I pc l g`.
files/walk_own (213 s, 5.7 GB, the largest peak in the build now):
profiled: all simp. Read and not changed: it is 141 small theorems
and a dispatcher, and the suspect stands, the `simp only [Jg, hp,
Jp]` that refutes or opens the `match` on the pc at every pc
(HACKING, recipe 16); a table of `Jp`'s arms by pc, proved once,
would replace it. files/calls_fd_tab (c17's and c18's, 182 s in the
last gate) checks `simOK` in chunks by index as fd_inv did; when
c18 is done, `all_range'_seq` and the trie are a ten-line change
there (fd_inv.lean's `all_simAt`, `rmap_eq`).
LEAN_THREADS=4 on a 16 GB container: not yet. The four largest
peaks measured are now walk_own 5.7, boot_alloc_inv 5.2 and the
sleep queue's windows 3.8 and 3.6: 18.3 GB together (calls_fd_tab
not measured). With walk_own and boot_alloc_inv brought under 3 GB
it fits: the next are vm/cow_step 3.1 and lend_walk2_step 2.5
(X6's table), and nothing of the descriptor table's is above 1.3.
X8 (the owner's "do D" carried on, 2026-11-14; three grains of the
smaller model with care, side by side, each alone in its module;
cut by the coordinating session from X7's "Left alone, and why",
which says for each what was profiled, what was tried and what the
remedy is). Statements unchanged, no emitted byte; seconds, peak
resident gigabytes and .olean megabytes before and after, measured
as X6 and X7 measured; a module lands only if it is a third faster
or a third smaller in peak memory. The aim beside the seconds: the
largest peaks under 3 GB, so that LEAN_THREADS=4 fits a 16 GB
container.
X8a done, 2026-11-14 (35a897e).
X8a: files/walk_own (213 s, 5.7 GB): a table of `Jp`'s arms by pc,
proved once, in place of the `simp only [Jg, hp, Jp]` at every pc.
Profiled first (the module alone): all simp, and all of it the
`match` on the pc, opened by `simp only [Jg, hpc, Jp] at hJ` in
`wopen` (some three quarters), by `simp only [Jp]` on the goal (a
fifth) and refuted in the dispatcher; the closers were small beside
it. files/walk_jp.lean states `Jp` at each pc 0 to 304 by `rfl`
(`False` at a pc in no arm), and each case rewrites with its own
pc's lemma and its successors' (walk_own's `wopen'`, `wdef'`, `wbr'`,
`wclose'`, `wcloseh'`). Each module alone, cold, two threads, `lean`
as lake runs it: seconds, peak resident GB, .olean MB:

    module            s before  after    GB          MB
    files/walk_own        224    10.3   5.79  0.89  37.9  11.8
    files/walk_jp           -     2.6      -  0.51     -   0.5

Statements unchanged (the 154 theorem headers compared). Owed:
files/walk_regen.py still writes the old form (outside the grain);
walk_own's header says so. walk_jp is a root in lakefile.toml and on
files/Makefile's PLEAN, as tools/lean-roots.py now asks.
X8b done, 2026-11-14 (13a06be). The 77 clauses as data in
the module itself (`bCl`, `I.all`, `I.of_all`; `I.carry`, which is
model/Clause.lean's `AllCl.carry` for `I pc l g` with the CPU read
as `⟨pc, 0, l⟩`: the lemma fitted, no new lemma file), written with
the windows by memory_management/boot_alloc_regen.py from the
module's text. Profiled first: tactic execution 158 s of 210, simp
5; one window cut showed `pull` and `closer` two thirds of a pc. A
pc now names the clauses in force by `decide`, the kernel checks the
ones the step cannot change, and only the excepted are proved (115
of 227 steps none). The module alone, cold, two threads, `lean` as
lake runs it: 210 s to 33, peak 5.4 GB to 1.2, .olean 62 MB to 15.
No statement, emitted byte or axiom pin changed.
X8b: memory_management/boot_alloc_inv (179 s, 5.2 GB): its 77
clauses as data, model/Clause.lean's lemma stated for its
`I pc l g` (in a new file if Clause.lean's own statement does not
fit: Clause.lean is not edited).
X8c: the sleep queue's windows (213 s, 3.8 GB), by
scheduler/sleepq_regen.py with files/fd_regen.py as the pattern:
LocOK and GlobOK carried, the clauses that read `lk1` split in two
by its range; HoldOK and the views' equality as they are.
X8c, done (2026-11-14; 7633dec; the gate whole on the tree before
the rebase: 62 "matches" lines, no warning, boot and differential
tests PASS). No statement changed, no emitted byte, no axiom pin.
Profiled first (old sleepq_w3 alone: simp 85 s, the other tactics
68, the kernel 10, on two threads): X7's diagnosis stands. LocOK and
GlobOK are data (scheduler/sleepq_data.lean, generated by
sleepq_regen.py, each clause proved its field's); each pc's window
names the old clauses in force and cites the kernel's check of
which clauses its step cannot change, and proves the rest; HoldOK
and the view by the old closers. tk1, cr1 and fr1 are two clauses
each, the range conjoined with lk1's (163..281, `lo`) and its
negation (`i`), a mechanical rewrite with three lemmas a field;
sqiZ, a conjunction whose fact reads the pc, is two clauses; the
reader's tokenizer gained `%` (wI, kI, rI, rJ) from the script,
model/clause_gen.py untouched. Only pc 2 (`br .tt`'s impossible
arm) takes the old closer. Each module alone, cold, two threads,
`lean` as lake runs it; seconds, peak resident GB, .olean MB:

    modules                    s before  after    GB          MB
    scheduler/sleepq_w1            101      48   4.2  2.3    70   44
    scheduler/sleepq_w2             92      49   3.7  2.5    72   47
    scheduler/sleepq_w3             90      48   3.1  2.1    52   33
    together                       283     145

(sleepq_data is 3 s and 0.6 GB more, sleepq_step 6 s.) With the
checks inside the windows w3 was 108 s: a `decide +kernel` in a
proof waits for the window before it; the checks are theorems ahead
of the windows (HACKING.md, "Slow step theorems").
X11 (RULED by the owner, 2026-11-15: "Go ahead and bind
INTR_OFF_MAX once X10 reports"). INTR_OFF_MAX bound by theorem.
The coordinating session cuts its grains from X10's table when that
is in: one Lean definition of the constant as the largest of the
masked stretches' bounds, in the tree's constants and the number of
CPUs; a theorem a stretch that each ends within it, the missing
ones by the methods X10 names; the index's "Interrupt latency" and
"Stubs are bounded" rows citing them; and the list of what stays
trusted (that the stretches listed are all of them; that a model
step is a bounded number of instructions) written where the
constant is defined and in arch/x86_64/INVARIANTS.md.
X11, cut from X10's table (2026-11-15). X10 found more than a
missing proof: as the kernel stands no uniform INTR_OFF_MAX is true.
Four masked loops have no constant (its item 5): the pass's drain of
the wake list, a trip a thread woken onto the CPU; the callout
list's walk, a trip an armed callout on the CPU; the sleep queue's
requeue over its counts and the kick's retry; thread_exit's retry of
its push. And the kernel caps neither threads nor callouts. That is
the owner's to rule (below). What does not wait on it, two grains of
the smaller model, side by side, new modules only:
X11a taken, 2026-11-15; done the same day (5fba439). New modules,
proof only, in arch/x86_64/hal (the five handlers are hal's):
stub_line.lean, the method: a program whose text has no way back
(`lineOK`, by evaluation: no back edge, no switch) ends within its
longest path (`rank`) of its CPU's own steps, along any run that
leaves that CPU's pc and locals between them (`Run`,
`ends_within`), with Progress.lean's `Ranked` (`ranked`). Each
stub's handler is one program with its callees' bodies in it:
timer_stub.lean, `timer_stub_bounded`, STUB_TICK_MAX = 46 (tick.lean's
`stub` text with sched_tick and callout_tick_stub put in,
callout.lean's `due`, the post and its wake, the EOI);
resched_stub.lean, `resched_stub_bounded`, STUB_RESCHED_MAX = 5;
serial_stub.lean and keyboard_stub.lean, `serial_stub_bounded`,
`keyboard_stub_bounded`, STUB_SERIAL_MAX = STUB_KBD_MAX = 20;
spurious_stub.lean, `spurious_stub_bounded`, STUB_SPURIOUS_MAX = 0;
stub_post.lean the shared handoff_post with sched_stub_wake in it
(thread.lean's `wake`, wakelist.lean's `push`). stub_max.lean:
STUB_MAX, the largest with STUB_WAKE_MAX, is 46, the timer's
(`max_is_tick`), each at most it (`*_le_max`), `stubs_bounded`. No
stub loops or waits: the finding is none. Nothing emitted: the
trusted bodies (sched_tick, sched_resched_stub, sched_stub_wake's
tail, callout_tick_stub, the five handlers, apic_eoi,
smp_send_resched) are counted by reading, since each is a few lines
in a file of other trusted functions and emitting would split it;
their one axiom line is arch/x86_64/INVARIANTS.md's STUB_MAX under
"Constants". The fetch-or of handoff_post is one instruction of any
result (model/Lang.lean has no fetch-or). Not covered: the
cross-call stub (X11b), the gate and exit around a stub (entry.lean),
INTR_OFF_MAX itself; Guarantees.lean's "Interrupt latency" row still
says no stub but the wake's is bounded (outside this grain).
X11a: the stubs, each as a program with its prims' bodies in it and
a ranking by model/Progress.lean as wakelist_irq.lean's stub_ranked
has: the tick (row 10: tick_stub, sched_tick, callout_tick_stub,
the handoff's post, the wake, the EOI a prim of one step), the
serial's and the keyboard's (13), the resched (11: sched.c's is
trusted C, two stores and the EOI; emit it if that is a short body
as hal/trap.lean was, else count it by reading and give it its
axiom line). Each theorem: the stub ends within its own constant of
its own steps, by name (STUB_TICK_MAX, ...), none waiting.
X11b, done (2026-11-15; 97b5d76; the gate whole: make with no
warning and every "matches" line, boot and differential tests PASS).
New modules only, no emitted byte, no axiom. Units: own = the CPU's
own model steps on every schedule; aw = steps of the agents awaited
under xcall2_bound.lean's `arrive IPI`, any IPI: the level itself, or,
while it spins on a pending link, that request's issuer's thread
level, at pc 23 in its push window. Each counts the steps at the
stretch's masked pcs, the unmask included.
  push window (28): XCALL_PUSH_MAX = 4 own, `push_bounded`; from the
    first masked instruction to the unmask 3 (`push_run`); stub idle
    and every step allowed (`push_moves`). concurrency/
    xcall2_masked.lean, by model/Window.lean (a forward-only window).
  poll (29): XCALL_POLL_MAX n = POLL n - 4 = 3 + H (n - 1) aw, from
    pc 34, `poll_bounded`: xcall2_call.lean's `finOwn` less 4, by its
    `fin34`, `fin_other` and `fin_self`'s walk case (`poll_self`;
    `fin_self` assumes no target owes, which its walk does not use,
    so every poll is bounded, not only the last). No new ranking.
  cross-call stub (12): XCALL_STUB_MAX n = 7 + H (n - 1) aw, its
    first instruction to its return, `stub_bounded`: the walk of
    xcall2_bound_t.lean's `wS` (at most n - 1 requests, each H with
    its PENDING wait), the way in budgeted at H a request; by
    `walk_step` and `fin_other`'s argument for the stub level
    (`stub_self`, `stub_other`). A handler's run is H's one step:
    arch/x86_64/INVARIANTS.md's xcall_handlers.c line, which now
    says so (the TLB handler's at most TLB_FLUSH_RUN_MAX INVLPGs
    beside the count).
  XCALL_MASKED_MAX n = max of the three = XCALL_STUB_MAX n = POLL n
    (`push_le`, `poll_le`, `stub_le`, `masked_max_eq`).
  fpu_sync (25): FPU_SYNC_MAX = 6 own, `sync_bounded`, at its four
    places in hal/fpu_defer.lean's text (pcs 13, 25, 36, 239, six
    instructions each; `sync_run` 5 to its last), arch/x86_64/hal/
    fpu_masked.lean.
  row 23: thread_self, one load in fpu_defer.lean (pc 7):
    THREAD_SELF_MAX = 1 own, `self_bounded`, and its line in
    threads/INVARIANTS.md (two loads in the C). Axiom lines, by
    reading: preempt_disable, two loads and a store
    (concurrency/INVARIANTS.md; corelock.lean's prims have no
    effect); thread_may_block, the index and three loads
    (threads/INVARIANTS.md); the sleeper's reads, two loads
    (arch/x86_64/INVARIANTS.md, boot/start.c).
Guarantees.lean: "Interrupt latency" now backed in part (the six
theorems; INTR_OFF_MAX still unbound, the stretches not composed:
X11c's cap and X11d's bound open); "Stubs are bounded"
cites the three cross-call theorems.
X11b: the cross-call's rows alone and the short masks: the push
window (28) by a section bound of its three instructions; the poll
(29) and the cross-call stub (12) as corollaries of
xcall2_call.lean's measure (fin_self, fin_other, the stub's W), in
awaited steps, named; fpu_sync (25) and row 23's short masks by
ranking where a model has them, by an axiom line where none does.
FOR THE OWNER (X10's items 1 and 5): (A) cap what the loops run
over (a kernel-wide bound on threads, enforced at creation, and
with it on armed callouts and waiters), so that INTR_OFF_MAX is a
true expression, large and linear in the cap; or (B) make each
loop's masked work a batch of fixed size (the drain takes at most K
and leaves the rest for the next pass; the callout walk and the
requeue likewise unmask between batches), so that the bound does
not grow with the number of threads, at the price of changing four
proved programs. And the statement's scope: from the first unmask
after boot (boot runs masked for a PIT period), panic and halt
excepted, in model steps of the CPU and of the CPUs it waits on.
RULED by the owner, 2026-11-15: "Cap for now, batching as a
responsiveness improvement. The applications we might want Punix
to run may include real time." So (A) now, and (B) a row of its own
afterwards (below, X12); the scope as written.
X13 (done, 2026-11-15, e0d23df f455eb8; smaller model; cut by the
coordinating session 2026-11-15 from
c20's second finding; FIRST: a panic a user program reaches, and a
hole in the tests that hid it). (1) The kernel at the cap. Since
X11c a user program that holds all THREADS_MAX places panics the
kernel: the boot exercise's spawner (arch/x86_64/boot/start.c,
kthread_spawner) calls thread_create every 30 ticks and thread_new
panics on THREAD_NONE ("thread_new: no thread for ephemeral").
user/t_thread.c's last line already does it. The mend, the
conservative one: the spawner, and every other caller of thread_new
after boot, takes a refusal and goes on (the exercise skips a
round); thread_new's panic stays only for creators that run before
any user program can (say which, by reading). Whether the kernel's
own services should have places reserved is the owner's, later.
(2) The tests. test/diff passed all along because it compares only
the tests' own "t:" lines. test/diff/run.sh, and the boot test if
it has the same hole, fail when this kernel's output has a panic,
an unexpected trap or a halt line anywhere, with the line shown;
the reference side's occasional kernel lines (PLAN, "seen on the
way": t_abi line 34, t_cow line 16) are not this. Show the new
check failing on the tree before (1) and passing after.
X13 done, 2026-11-15 (e0d23df the tests, f455eb8 the mend; one
whole gate on the rebased tree, c20's t_region in it: 62 "matches"
lines, no warning, boot test PASS, differential test PASS with
every program's lines agreeing, t_thread 13 and t_region 6).
(2) first. test/diff/run.sh fails a program when this kernel's
serial log has "panic:", "unhandled" or "halt" anywhere in a line
(`kfault`; the reference side is not read for it), and prints the
lines. test/boot/run.sh looked for 'panic:' in its plain case only;
the selftest=kbd and keyboard (init=/bin/sh) cases did not look at
all. The three now run `no_fault`; div0, stop and overrun, which
provoke a panic, stay as they were. On the tree before the mend the
check failed on t_thread in 1 boot of 6, not every boot: the
program stopped at its first refusal while the spawner's last
ephemerals held a few places, and once they were reaped the next
round had them back. So t_thread now holds the limit for a second
(every 10 ms it takes again what was given back), which no
spawner round survives; then the check failed 3 boots of 3:
  program: t_thread
    this kernel reported:
      panic: thread_new: no thread for ephemeral (THREADS_MAX
      alive, or no unit)
After the mend, 3 of 3 and in the gate:
  program: t_thread
    13 lines agree
The two lines added after the limit's, both kernels agreeing:
"t: at the limit a second later: still here" and "t: after the
clones exit: a clone made, a thread made, joined 3" (the clones
are let go through their futex and exit; a bare clone and a
pthread made and joined, each tried for up to three seconds, since
the places come back here only after the reaper's pass).
t_region (c20) under the check: 6 lines agree, no line reported;
its mend was in before this gate.
(1) The callers, by reading (grep of thread_create*, thread_new,
thread_alloc). One runs once user programs exist: the boot
exercise's spawner (start.c, kthread_spawner), now through
thread_create_try (sched.c, new: THREAD_NONE with nothing made);
a refused round ends there and is skipped, the first refusal is
reported once (not under "init=", whose quiet_reports the
differential test sets), and its "spawned" count is of threads
made. clone (proc.c) asked thread_alloc itself already (EAGAIN).
thread_new's and thread_create_user_frame's panic stays for the
rest, each made before init exists, so no user program holds a
place when they ask: bring-up's reaper (thread_alloc_unit.c,
thread_reaper_start), each CPU's timer thread (callout_init_cpu,
from start_kernel and from ap_start), the serial and keyboard
threads (from the vmtest thread, before init); the exercise's
vmtest, A to F, sleeper, spawner (start_kernel) and remote
(thread_create_on); ring3_selftest's two user threads
(thread_create_user, vmtest, before proc_start_init); init's
first thread (thread_create_proc, proc_start_init). Twenty with
four CPUs, and the spawner's eight a round, against 1024. One caveat, by reading: an AP
makes its timer thread in ap_start, and smp_start waits a fixed
four ticks for the APs, not for their arrival; an AP that came up
after init would ask at a time a user program can hold every
place. It does not happen in QEMU (every boot reports the four
before vmtest runs), and nothing here changes it.
(4) For the owner, later: should the kernel's own services have
thread places reserved for them? What exists today that would want
one, by reading: no kernel service makes a thread after boot. Every
kernel thread is made before init (the list above); the one maker
after it is the boot exercise's spawner, a test, which now skips.
Interrupt threads, the timer threads and the reaper are made once
at bring-up and never again. A reserve would matter only when a
service comes that makes threads on demand (a work queue, a
per-device thread at hot-plug, a late AP's timer thread).
Outside the grain's list: scheduler/sched.h (thread_create_try's
declaration, added lines) and threads/INVARIANTS.md, which owns
sched.c's "every thread is made from a record thread_alloc
returned".
X11c done, 2026-11-15 (fb63c42; one commit and one whole gate on
its tree, 62 "matches" lines, no warning, boot and differential
tests PASS, then the rebase's rule 4 on the rebased tree: the
steps were not landed and gated one by one, a clean `make` here
being over an hour).
The value proposed: THREADS_MAX = 1024, the idle threads apart; the
owner's to change, in threads/threads_max.lean and thread.h, and no
proof reads it. Why: nothing else in the kernel limits threads but
memory (a 64-bit pid counter, room for 2^24 kernel stacks in the
kernel virtual area, a slab of no fixed size), and a unit is never
given back, so the most threads ever alive stay pinned at about 26
KB each: 26 MB at the cap, a fifth of the 128 MB the tests boot
with. It is the reference kernel's own default at that size (memory
over eight kernel stacks), so the two kernels refuse at about the
same place. And it multiplies a masked stretch: the drain is TB n =
40 + 53 n awaited steps a thread, a quarter of a million model steps
at the cap on four CPUs; a real-time configuration wants it smaller
until X12. arch/x86_64/INVARIANTS.md, "Constants", has this.
Enforcement: thread_alloc takes a place first (thread_live_take: the
count thread_live read under the cache's own lock and, below the
cap, stored one higher), answers THREAD_NONE at the cap, gives the
place back when it then finds no unit (thread_live_drop), and
thread_free drops after its push; emitted (thread_alloc.c). The
bad path is gone: thread_alloc with no unit answers THREAD_NONE
where it stopped in thread_cache_empty, the kernel's own creators
panic on that answer in sched.c's thread_new, and clone asks for
its record before it makes anything and answers EAGAIN (proc.c;
sched.c and sched.h gained thread_create_user_frame_in, the
smallest edit outside the grain's list). Proved
(thread_alloc_cap.lean, any number of CPUs, each a thread's life):
the count is the lives with a place and at most THREADS_MAX
(`live_capped`), the lives holding a record at most THREADS_MAX
(`threads_capped`), a thread_alloc at the cap goes to its
THREAD_NONE (`capped_none`), a drop is from at least one
(`drop_real`); under x86-TSO of the drained state
(`live_capped_tso`, `threads_capped_tso`). The family's theorems
stand, renumbered by a script (119 instructions from 80); the take's
and the drops' sections are inside the lock and argued a pc at a
time, not as runs, and `section_bounded` covers them (TCACHE_MAX
still 8). thread_alloc_sim.py runs the new program with the cap
small. The judge: a line of user/t_thread.c, bare clones until one
is refused, EAGAIN on both kernels; the real cap is reached (the
test makes 995 of them beside the threads already alive, in 128
MB), so no small-cap build was needed. A finding
on the way: threads/life2.lean builds its program from
thread_alloc.lean's `alloc` and `free`, so those two statements are
kept as they were, for it alone, beside the emitted `allocCap` and
`freeCap`; the lifetime theorem is of the allocation before the
count. Owed: life2 over the capped statements (its 400 pcs move).
The four statements.
(1) Wake lists, proved: a CPU's wake list and the chain a drainer
walks hold at most THREADS_MAX threads, of whole2.lean's program
(scheduler/whole2_cap.lean, `wake_list_capped`,
`drain_chain_capped`) and of wakelist.lean's for any n
(wakelist_cap.lean).
(2) Callouts, proved with a trusted count: a CPU's callout list
holds at most CALLOUTS_MAX = 2 * THREADS_MAX (time/callout_cap.lean,
`armed_capped`, `armed_capped_tso`). Who arms: a thread, for itself,
one of its two callouts (its record's sq_timer, sleep_ticks' on its
stack); callout_set has those two callers and no other, by reading.
Nothing arms without limit; nothing enforces the two. New there:
that a listed callout is one of the instance's (`ranged_reach`).
(3) Sleep queues: a queue holds at most THREADS_MAX waiters, proved
(scheduler/sleepq_cap.lean, `queue_capped`); that is what a requeue
scans, once a trip, its trips being its counts (FUTEX_BATCH, the
caller's). The kick's retries: REFUTED, stopped here. One retry is
one requeue of the kicked thread by another CPU between the kick's
read of the index and its lock, and nothing limits them
(scheduler/sleepq_kick_sim.py: one kick, two thousand rounds, four
threads, every clause holding). FOR THE OWNER, the choices: (a) a
requeue does not move a thread whose mark is set (it wakes it, or
leaves it), so a kick goes round at most once after its mark: a
change to sleepq.lean's requeue and its proofs, and to what
FUTEX_REQUEUE does to a waiter being timed out or signalled; (b)
the kick gives up after a fixed number of rounds and its caller
tries again at the next tick (X12's batching; the timeout is then
late by ticks, not lost); (c) leave it and state the masked bound
under a discipline on requeues. Recommended: (a), the smallest
change that makes a bound true.
(4) thread_exit's push: NOT TRUE as asked, stopped here, no
theorem. Records are recycled, so the exits that win against one
push are not at most THREADS_MAX: between two takes of the reaper
at most THREADS_MAX - 1 (the zombie list has no repeats and the
pusher is not on it), and the takes inside one exit have no
constant. threads/INVARIANTS.md, "The exit's push", has the count
and why the per-take half is not yet a theorem (a listed thread's
number is bounded only while it is not BLOCKED). The remedy is a
push that cannot lose, the wake list's exchange push, which is
X12's item; until then X11d cannot bound row 16's thread_exit
without a fairness assumption.
The instances' sizes: whole2's twelve, wakelist's NTHREADS = 64,
sleepq's NTH = 4 and the callouts' NCO = 4 are the cap's stand-ins,
each compared with it by one `decide` and said so in its
INVARIANTS; the theorems' statements are in THREADS_MAX. Not made a
parameter: the twelve inside whole2_live.lean's SCHED_MAX and
DRAIN_MAX (`12 * TB n`), which needs `rest` and `LH_len` to take the
list's bound and rebuilds whole2_live and what imports it.
X11d, as launched (2026-11-15, the coordinating session): rows 15
and 20 in the cap now, with whole2_live's twelve made the list's
bound; the definition and the chain's theorem with the two stretches
X11c could not bound stated as its named exceptions (the kick's
retries, thread_exit's push), each to be struck when its ruling's
grain lands. The owner is asked both (X11c's (3) and (4)).
X11d should read: threads/threads_max.lean; thread_alloc_cap.lean's
header; the four *_cap.lean headers (each says what its loop runs
over and what is not stated: the requeue's trips are a ranking over
sleepq.lean, quadratic in the cap at worst); scheduler/
INVARIANTS.md, "What the cap on threads bounds"; time/INVARIANTS.md,
"Who arms"; threads/INVARIANTS.md, "The exit's push". Rows 15 and
20 can be bounded in the cap now; row 19's kick and row 16's
thread_exit wait on the two rulings above.
X11c (larger model). The cap. A kernel-wide bound on threads,
THREADS_MAX, a named constant whose value the grain proposes from
what the kernel can hold (its kernel-stack range, its pid space)
and records in arch/x86_64/INVARIANTS.md's "Constants" with how it
was obtained; the owner may change the number. Enforced where a
thread is made (the thread cache's allocation, the emitted program
and its proofs; clone and fork answer as the reference kernel does
at its own limit, EAGAIN, a line of a differential test showing the
edge on a small cap set for the test if the real one cannot be
reached). Then, as theorems of the programs that have the loops,
what the cap bounds: the threads on a CPU's wake list; the callouts
armed on a CPU (who may arm one, and how many each); the waiters a
requeue runs over; the exits that can win against thread_exit's
push. Each as a statement the masked loops' bounds can cite, with
the instance's fixed sizes (twelve threads, NTHREADS) said to be
the cap's stand-ins or made the cap.
X11d (larger model; after X11a, X11b and X11c; taken, 2026-11-15;
done the same day, cfb2774: "X11d done", above).
The bound. (1) The four masked loops bounded in the cap: the pass
(schedule_bounded with the drain's twelve a parameter, X10's row
15), the callout's sections (row 20), the sleep queue's requeue and
kick (19), thread_exit's push (16). (2) The other prefixes and
suffixes of row 16, straight-line. (3) One Lean definition,
INTR_OFF_MAX n, in the tree's constants, the number of CPUs and
THREADS_MAX, and the chain's theorem: from the first unmask after
boot, panic and halt excepted, a CPU that masks is unmasked again
within it, across a switch into the thread switched to's suffix,
in model steps of the CPU and of the CPUs it waits on; each
stretch's own theorem a lemma of it. (4) The root INVARIANTS.md's
"Interrupt latency" says the scope and the unit as ruled;
arch/x86_64/INVARIANTS.md's "Constants" gives the expression; the
rows with no model (X10's item 3) each have an axiom line with a
count by reading; Guarantees.lean's rows cite the theorems and
list what stays trusted (X10's item 4).
X11d done, 2026-11-15 (cfb2774, the checkpoint 3a86ffe; one landing and one whole gate on
its tree: make with no warning and every "matches" line, the boot
and differential tests PASS; the steps were not gated one by one, a
clean `make` here being over an hour, as X11c found). No emitted
byte changed; no sorry, no axiom.
What landed. (1) The pass in the cap: whole2_live.lean's SCHED_MAX n
and DRAIN_MAX n are THREADS_MAX * TB n where they were 12 * TB n
(SCHED_MAX n = THREADS_MAX * (40 + 53 n) + 419 + 318 n); the one
place the list's length is read is the drain's exchange (`own_66`),
by `LH_len`, now "a wake list is within the cap" by whole2_cap's
`twelve_capped`. Edited: scheduler/whole2_live.lean (it now imports
whole2_cap), a comment in whole2_ql.lean and whole2_cap.lean's
header; rebuilt: whole2_live and what imports it (whole2_live_tso,
loop_irq2, root_live2, loop_ipi2, whole2_ql, _qt, _qv, the
scheduler's and the root's Guarantees), minutes in all.
scheduler/whole2.lean is not edited: threads/life2* rebuilds
nothing. The two simulators' ranking has the cap too
(whole2_sim.py, whole2_rq_sim.py; both rerun, every check held).
(2) The callout's sections (row 20), time/callout_bound.lean, new:
from its ticket's service to past its unmask a CPU takes at most
CALLOUT_SET_MAX = 22 + 6 * CALLOUTS_MAX of its own steps in
callout_set, CALLOUT_CANCEL_MAX = 21 + 5 * CALLOUTS_MAX in
callout_cancel, CALLOUT_RUN_MAX = 19 in a round of the pass
(`set_bounded`, `cancel_bounded`, `run_bounded`), for any number of
CPUs and on every schedule: a ranking (`seg_ranked`) that is the
list from the cursor on, which no other CPU's step changes while
the lock is held (`list_other`). (3) The ends around a pass (row
16), arch/x86_64/hal/masked_ends.lean, new: nine programs written
from the trusted C's text, the pass a prim, each ending within its
longest path (`ends_bounded`, ENDS_MAX = 13, preempt_enable's;
`exit_bounded`, EXIT_ONCE_MAX = 17). (4) The definition and the
chain's theorem, arch/x86_64/hal/intr_off_max.lean, new: as the
checkpoint below has them, unchanged. (5) The documents: the root
INVARIANTS.md's "Interrupt latency" (the scope, the unit, the
chain) and "Stubs are bounded" (STUB_MAX, XCALL_STUB_MAX n);
arch/x86_64/INVARIANTS.md's "Constants" (the expression, each term
marked proved, read or owed) and "Masked stretches with no model"
(a line a stretch, and the chains' line); Guarantees.lean's
"Interrupt latency" row (backed in part; the theorems restated; the
trusted list; the two exceptions; the stale sentence about the
other stubs gone) and two sentences of "Stubs are bounded";
scheduler/, time/ INVARIANTS.md.
The row-19 finding. The requeue does not run masked: the
sleep-queue lock is taken unmasked (sleepq.c), so there is no
masked requeue to bound. Its section is in INTR_OFF_MAX as what a
masked kick waits behind (SLEEPQ_SECTION_MAX, read off sleepq.lean:
no theorem).
What the chain's theorem is of, exactly: `chain_bounded` says the
sum of the links' constants along every shape is at most
INTR_OFF_MAX n. It is arithmetic. It is not a theorem that a CPU of
any program is unmasked within INTR_OFF_MAX n: each link's bound is
a theorem of its own program (or read, or owed), and the chaining
is the trusted link, stated as such in the module, the index and
arch/x86_64/INVARIANTS.md. No composed program was built.
OWED, in the order they cost the bound: (a) the two exceptions'
grains (the kick's rounds, the exit's push); (b) the sleep queue's
sections as a theorem (a ranking over sleepq.lean; the requeue's
trips and scans), which is the largest term's factor; (c) the
callout lock's wait as a theorem (whole2_live's tenure argument
over callout.lean, about four hundred lines), with (d) the notice
before a section; (e) a composed program with a gate, a stub, a
pass and a tail, which would make the chaining a theorem.
The largest term, for X12: n * KICK_ROUNDS_MAX * (n - 1) *
SLEEPQ_TENURE_MAX n, the callout lock's wait behind kicks waiting
behind the sleep-queue lock (16.1 of 16.3 million model steps at n
= 4). What makes it large is structure, not the cap alone: the
callouts' pass runs a callout's function under the callout lock,
masked, and the function takes the sleep-queue lock, whose tenure
is a requeue's section or a blocking thread's whole pass. Batching
the drain alone leaves it; X12's first cut is the function out
from under the callout lock (or a kick that gives up), then the
requeue's scan, then the drain.
X11d's checkpoint (2026-11-15; the definition and the statement,
written before the gate; the modules compile and are not yet landed:
arch/x86_64/hal/intr_off_max.lean, masked_ends.lean,
time/callout_bound.lean, and whole2_live.lean's twelve made the cap).
The definition, in model steps of the CPU and of the CPUs it waits
on, n the number of CPUs:
    INTR_OFF_MAX n = max (ALONE_MAX n)
                         (HEAD_MAX n KICK_ROUNDS_MAX EXIT_LOSSES_MAX
                          + PASS_MAX n + TAIL_MAX)
A masked stretch is one of two shapes. Alone: masked and unmasked by
one piece of code with no pass between (the system call's entry, a
ring-3 fault to its unmask, the cross-call's push window and poll,
fpu_sync, thread_self, the short masks, the lock-order check,
user_enter); ALONE_MAX n is the largest. Through: a head, from the
mask to the scheduler's entry; a pass; a tail, from the pass's
return in the thread switched to, to its unmask. The heads, each a
sum of links' constants: an interrupt (ENTRY_ASM_MAX + DISPATCH_MAX
+ max STUB_MAX (XCALL_STUB_MAX n) + IRQ_EXIT_MAX); a fault to a
fix-up or a ring-3 fault's way back; the system call's exit; the
plain callers (ENDS_MAX: the idle loop, the yields and blocks,
preempt_enable, the handoff's block); make_runnable_here (with WORK
n); a callout's segment (CALLOUT_SEG_MAX n KICK_ROUNDS_MAX +
PREEMPT_ENABLE_MAX); sleep_ticks (SLEEP_TICKS_MAX more); thread_exit
(EXIT_ONCE_MAX + EXIT_LOSSES_MAX * EXIT_TRIP). The tails: the
interrupt's exit (ENTRY_ASM_MAX + USER_RETURN_MAX), the system
call's, the plain callers' (ENDS_MAX + 2), thread_start's.
    PASS_MAX n = SCHED_MAX n + FPU_SYNC_MAX,
    SCHED_MAX n = THREADS_MAX * TB n + 2 + B108 n   (TB n = 40 + 53 n)
    CALLOUT_SEG_MAX n k = n * (CALLOUT_ENTER_MAX
                               + CALLOUT_SECTION_MAX + KICK_MAX n k)
    CALLOUT_SECTION_MAX = 22 + 6 * CALLOUTS_MAX
    KICK_MAX n k = 64 + k * (12 + (n - 1) * SLEEPQ_TENURE_MAX n)
    SLEEPQ_TENURE_MAX n = SLEEPQ_SECTION_MAX + PASS_MAX n
    SLEEPQ_SECTION_MAX = 30 + (FUTEX_BATCH + 2)
                              * (SQ_TRIP + SQ_SCAN * THREADS_MAX)
The statement (intr_off_max.lean):
    theorem chain_bounded (n) {rounds losses}
        (kick_rounds : rounds <= KICK_ROUNDS_MAX)
        (exit_losses : losses <= EXIT_LOSSES_MAX) (c : Shape) :
        c.cost n rounds losses <= INTR_OFF_MAX n
where c.cost is the sum of the constants of c's links, its kick
going round `rounds` times and its exit's push losing `losses`
times; chain_bounded_at is the same for any two constants in place
of KICK_ROUNDS_MAX and EXIT_LOSSES_MAX, and chain_bounded_free the
stretches with no kick and no loss, which need neither hypothesis.
What it is of. No one program has a whole chain, so the theorem is
in two parts. (1) Each link ends within its constant, a theorem of
the link's own program in its own unit: the pass (schedule_bounded,
now in THREADS_MAX), the stubs (stubs_bounded, stub_bounded), the
callout's three sections to their unmask (callout_bound.lean, new:
set_bounded, cancel_bounded, run_bounded, own steps on every
schedule), the ends around a pass (masked_ends.lean, new:
ends_bounded, exit_bounded, straight-line), the push window, the
poll, fpu_sync, thread_self, the gate's asm (kernel_path,
user_path); or a count by reading with an axiom line (the router,
user_return_prepare, user_entry.S's edges, user_fault, the fix-up's
walk, the lock-order check, the short masks); or OWED, a model and
no theorem: the sleep queue's sections (SLEEPQ_SECTION_MAX is read
off sleepq.lean's requeue) and the callout lock's wait (at most n -
1 tenures ahead, the ticket lock's order: proved of the run queue's
lock, not of this one). (2) chain_bounded: the sum along every
shape is at most INTR_OFF_MAX n; arithmetic, proved. Trusted
between them: that the stretches are these shapes (X10's table is
complete; a stretch crosses a switch only into a tail listed;
callout_set inside sleep_ticks does not schedule, need-resched
being clear at a release under a mask taken with the count at 0
unless the masked code woke a thread); that a model step is a
bounded number of instructions; that awaited steps become time
under Fq and IPI_MAX. The two exceptions are the two hypotheses:
KICK_ROUNDS_MAX = 2 and EXIT_LOSSES_MAX = 0 are the values the
recommended remedies would make theorems (X11c's (3)(a) and X12's
push), the owner's to change, read by no proof. Not in the theorem:
panic, the stop and the halt; boot before a CPU's first unmask; the
message for an unexpected vector (a printk masked behind the
console and the UART: a device, no constant).
At n = 4 with those values INTR_OFF_MAX is 16 339 591 model steps;
the head is 16 079 715 of it (sleep_ticks behind the callout lock),
the pass 259 745, the tail 131. The largest term is the callout
lock's wait behind kicks: n * KICK_ROUNDS_MAX * (n - 1) *
SLEEPQ_TENURE_MAX n, a sleep queue's tenure being a requeue's
section (408 174: FUTEX_BATCH + 2 trips, each a scan of up to
THREADS_MAX waiters) or a block's hold across its pass. With no
kick the whole is 309 439: the pass, and four callout sections of
12 310. A finding for row 19: the requeue never runs masked (the
sleep-queue lock is taken unmasked); it is in the bound only as the
holder a masked kick waits behind.
THE OWNER'S RULINGS OF 2026-11-15, 17:40 UTC ("1-5 are all exactly
correct as you proposed"; "The whiteboard is also always available
to pull work from. Please do so until otherwise ordered."). (1) The
first cut of batching, now: X12a below. (2) Slot arenas for the
kernel stacks and the descriptor tables (c20's proposal): v6a below,
the wiring after it. (3) The lending walk: the waive is left as it
is and E1 stated of unwaived threads (w13's (a)); the enrolment
count is a 64-bit word with no wrap as a stated assumption; G8 goes
(its heading above, "G8 (the owner has confirmed the wake-one
release", with w13's "What G8 should read"). (4) The descriptor
table, the vnode count and the contexts joined in one program: c25,
after G8, since both rest on the adaptive lock's real bodies. (5)
poll's count to RLIMIT_NOFILE: c24 below; a descriptor table that
grows on demand: c26, after the arenas, since a table is then one of
two sizes of slot. Open with the owner: (6), whether threads keep a
fixed cap (the owner's question; the coordinating session's answer
is that the cap is a count and not a table, that two masked loops
still run to it after X12a, the pass's drain and the callout list's
walk, and that the rest of X12 takes both away).
RULED, 2026-11-15, 18:10 UTC, on (6): "I take your recommendation on
the thread cap: boot-time configurable, post-batching." So, in
order: X12a; the rest of X12 (the pass's drain in batches, the
callout walk unmasking between batches), after which no masked
bound names THREADS_MAX; then the cap a number fixed at boot from
memory (the count's compare reads a word, the record pool and the
arenas are sized at boot, the theorems' statements already in the
symbol), with a margin of places for the kernel's own threads.
(n1a, smaller model; the owner's question of 2026-11-15; taken,
2026-11-15, "How
little could we implement and have Nebula ... serve as the system's
user-level networking stack?") A survey, no kernel change. On the
reference kernel, under strace: a static Go hello-world, a Go
program with a timer and a goroutine blocked on a pipe, and Nebula
itself (slackhq/nebula, its `service` package over gVisor's
netstack): every system call each makes, with its flags, against
syscall/ABI.md, so the list of what is missing is measured and not
remembered; what the Go runtime does with none of epoll, eventfd,
sched_getaffinity; whether it runs with AVX hidden (no XSAVE here).
Then the same three on this kernel as far as each gets, and where
each stops. Then the pieces a frame device needs under QEMU (PCI
configuration by ports, virtio-net or e1000, an interrupt thread as
the terminal's, a descriptor that reads and writes one frame and
polls), each with its files, what would be proved and what trusted,
and its size. The grains cut; questions for the owner with a
recommendation.
DONE, 2026-11-15: doc/net-survey.md holds the tables; the probes'
sources and the script that builds and traces them are user/go
(not in the gate). Measured with go1.27.4 from the module proxy
(Nebula v1.12.0 asks for Go 1.27), static, cgo off: (a) hello, (b)
timers, (c) two gVisor netstacks over fdbased endpoints on a
SEQPACKET socketpair, (d) two Nebula `service` nodes in one process,
(e) Nebula as shipped with TUN. All ran on the reference kernel
(e on this machine only). 28 calls absent here in all: (a) 2
(sched_getaffinity, pread64 of the cgroup files), (b) 6 (adds
epoll_create1, epoll_ctl, epoll_pwait, eventfd2), (c) 10, (d) 17
(the UDP and netlink socket calls), (e) 27. Present but differing,
and fatal: mmap's PROT_NONE reservations counted in USER_MMAP_MAX
(the runtime reserves about 1.2 GB of addresses it never touches),
MAP_FIXED EINVAL (every heap commit is MAP_FIXED inside a
reservation), and exec's 16 MB image limit (EXEC_MAX_PAGES) against
the 32 MB .bss array crypto/internal/fips140/drbg.memory that every
program importing crypto/rand carries. Harmless: sched_getaffinity
ENOSYS is one CPU; hints ignored are survived; MADV_NOHUGEPAGE and
PR_SET_VMA answers are ignored; no vDSO means clock_gettime and
getrandom as system calls; AVX is used only with OSXSAVE, so the
SSE paths run. The stops on this kernel, nothing mended: (a) after
"syscall: 204 is not implemented", "fatal error: failed to reserve
page summary memory" in mallocinit (the 512 MB reservation, ENOMEM),
exit 2; (b) "panic: init: exec of /bin/timers failed: 12" (ENOMEM,
the 32 MB .bss), before an instruction runs; past those, the first
MAP_FIXED, then epoll_create1 at the first pipe ("runtime:
netpollinit failed"). Nebula as shipped wants the kernel's UDP for
its outside, TUN, interface ioctls and netlink for its inside, and
the kernel's TCP for every application. The `service` package
replaces the inside and the applications' sockets (in-process), not
the outside: nebula.Main calls udp.NewListener, a kernel socket,
with no factory. With the kernel giving only frames, the Go to write
is an outer netstack on the frame device (static address first),
a udp.Conn over gonet.UDPConn and a listener factory in nebula.Main
(a patch, about 220 lines), local addresses from that stack instead
of netlink, DNS by net.Resolver's Dial (stdlib), DHCP (none in
gVisor). Other programs reach it by (A) linking the stack in, Go
only, one owner of the device; (B) a kernel socket layer forwarding
each call to the stack's process; (C) a musl client library over
AF_UNIX with descriptor passing; (D) the kernel's own stack.
The frame device: PCI by ports 0xCF8/0xCFC, virtio-net (rings
proved, its transport and DMA trusted), an interrupt thread as the
serial port's, /dev/net0 reading and writing one frame (gVisor's
fdbased on a non-socket fd: readv, writev, ppoll, an eventfd stop,
fstat S_IFCHR). getrandom's xorshift on the TSC is not fit for
keys; QEMU -cpu max offers RDRAND and RDSEED (measured). Nebula
refuses certificates with a 1970 clock: s2a's epoch is enough.
The grains, in order (each its differential lines first, failing):
n1b (smaller) mmap for the Go runtime: MAP_FIXED inside the
caller's own PROT_NONE reservation (no address is reused), and
reservations bounded by addresses, not by USER_MMAP_MAX. n1c
(smaller) exec: .bss beyond the file mapped as zero pages outside
EXEC_MAX_PAGES (or the limit raised). n1d (larger) epoll_create1,
epoll_ctl, epoll_pwait and eventfd2 over the poll wait queue,
edge-triggered as the runtime asks. n1e (smaller)
sched_getaffinity, the online CPUs. n1f (smaller) (a) and (b) in
test/diff, so the Go runtime is in the gate. n1g (smaller) getrandom
from RDSEED through a ChaCha20 DRBG emitted from Lean (owner's Q4).
n1h (smaller) PCI configuration by ports and a bus-0 scan, one
trusted line. n1i (larger) virtio-net: the rings proved, the
transport and the interrupt thread (level INTx or MSI). n1j
(smaller) /dev/net0, the frame descriptor. n1k (smaller, Go in
user/) the daemon: (d) on an outer netstack over /dev/net0, Nebula's
outside patched onto it, static configuration. Then the owner's Q1.
Questions for the owner, each with a recommendation. Q1: how other
programs reach the network; recommended (A) now, the daemon alone,
then (C) when busybox or C programs need it, since its kernel part
(AF_UNIX, SCM_RIGHTS) serves more than the network and is smaller
than (B); (B) only if unmodified binaries must. Q2: virtio-net or
e1000; recommended virtio-net (the smaller trusted surface, the
rings provable, virtio-rng after it on the same transport). Q3:
carry a patch to Nebula (the listener factory) in user/ and offer it
upstream, or fork; recommended the patch. Q4: a new trusted line,
RDSEED's output unpredictable, for getrandom; recommended, with
virtio-rng mixed in once n1i lands. Q5: MAP_FIXED, a divergence of
syscall/ABI.md today: recommended only inside the caller's own
reservations, so "addresses are never reused" stands.
RULED, 2026-11-15, 20:15 UTC: "networking is a go as recommended".
Q1 the daemon alone, then a C client library over local sockets;
Q2 virtio-net; Q3 the patch carried in user/ and offered upstream;
Q4 RDSEED trusted, through a generator emitted from Lean; Q5
MAP_FIXED only inside the caller's own reservations. The grains go
in n1a's order as slots free: n1b, n1c and n1e first (a Go program
starts), n1f (the Go runtime in the gate), n1d (epoll and eventfd,
larger model), n1g, n1h, n1i (larger model), n1j, n1k.
(n1k, smaller model; taken, 2026-11-16)
n1k done, 2026-11-16 (ea177eb, and fe02abc for this paragraph; no
kernel change: no Lean, no kernel C, no emitted byte; its gate on
the tree it was done on: make with no warning and every "matches"
line, the boot test and the differential test PASS). user/go/netd is this system's network: one Go program
that owns /dev/net0 and is a Nebula node (doc/netd.md).
What it is. The outer stack: gVisor's netstack on fdbased over
/dev/net0, MAC and MTU by n1j's ioctls, 10.0.2.15/24 with the
gateway 10.0.2.2 (flags, or /etc/netd/netd.conf in the image), ARP,
ICMP and UDP; netd pings the gateway first. Nebula's outside: a
udp.Conn over the stack's gonet UDP (udpconn.go, after Nebula's
udp_generic.go), made by the patch's listener factory, the underlay's
addresses from the stack's NIC (unicast only: gVisor lists the
broadcast address among a NIC's own) where Nebula would ask netlink.
Nebula's inside: its `service` package, so the overlay address is
the daemon's own: it answers ping there (the inner stack's echo),
serves a line on overlay TCP 7000, and with -fetch reads a peer's
line and prints it. Built by user/go/netd/build.sh (go1.27.4 from
the module proxy, static, cgo off); started as init=/bin/netd.
The patch: user/go/netd/nebula.patch against Nebula v1.12.0 (the
version is in build.sh, which copies the module to build/netd/nebula
and applies it; go.mod's replace names that copy), 127 lines, 47
added and 4 removed in five files: udp.ListenerFactory and the
optional udp.LocalAddrsLister (udp/conn.go); MainWithListener, Main
being it with nil, which is udp.NewListener as before (main.go); the
lighthouse's local addresses from a LocalAddrsLister when the Conn is
one, else netlink as before (lighthouse.go), through a new
nicfinder.FilterAddrs (the same loopback, link-local and allow-list
filter); NewUDPStatsEmitter's `.(*StdConn)` assertion checked (no
gauges, not a panic, for a factory's Conn with stats on). No
behaviour change without a factory: Nebula's own tests of udp,
nicfinder and the root package fail and pass alike with and without
it (udp's two IPv6 cases fail on this container either way, no IPv6).
Not offered upstream yet: that is the owner's to send.
The judge, test/netd/run.sh, outside the gate (the gate has no Go
toolchain; the owner has been asked). It builds netd, and cmd/nebula
and cmd/nebula-cert as shipped at v1.12.0; makes a CA of two hours
and two node certificates of one with nebula-cert into build/netd-
judge at every run (no key is kept or committed); runs the host's
node (TUN nebjudge0, 192.168.100.1/24, the lighthouse, UDP on
127.0.0.1:4242) and serve.py's line on 192.168.100.1:7001; boots the
kernel (-cpu max -smp 4 -m 512M, -netdev user,ipv6=off, virtio-net at
slot 4) with netd as init in an image of its own (bin/netd, /dev/
net0, /etc/netd; not the gate's manifest, which is unchanged). The
guest dials out: its datagrams to 10.0.2.2:4242 leave QEMU's slirp
from the host's loopback to 127.0.0.1:4242, and the answers come
back through slirp's mapping; the host reaches the guest only
through the tunnel. Each check, on this kernel (b68a901 built
NOCHECK in a worktree, then the gate's build/kernel.bin: every run
PASS, two of them on the gate's kernel with the checks as committed;
the first run of the reference kernel stopped at its missing
af_packet module, below): the guest's clock (its "netd: time" line
within a minute of the host's) ok; the gateway answers the outer
stack's echo ok; the handshake completes (the guest logs "Handshake
message received" with certName=host, the host with certName=guest)
ok; the host pings 192.168.100.2 (five echoes, ping.py) ok; the host
fetches "hello from the guest" from overlay TCP 7000 ok; the guest
fetches "hello from the host" from 192.168.100.1:7001 ok; a hundred
echoes host to guest over the overlay, sent 100, received 100, ok;
the lighthouse's map (nebula ctl list-lighthouse-addrmap) has the
guest's reported address 10.0.2.15:4242 and no other, which only the
patch's path gives (the host saw the guest as 127.0.0.1) ok. PASS.
The reference kernel, `test/netd/run.sh -linux`: the same netd
binary, with an AF_PACKET socket bound to eth0 standing in for
/dev/net0 (-dev packet:eth0; eth0 up with no address, so Linux's own
stack does not answer for it). Alpine's linux-virt has virtio_net
and af_packet as modules: test/netd/refmods.py takes them, with
failover and net_failover, from Alpine's netboot initramfs of the
same version (checked against the bzImage's version string), and
test/netd/refinit loads them by finit_module and execs netd. Every
check as above, PASS. What differs there: fdbased on a socket reads
and writes by recvmmsg and sendmmsg, and the one-iovec option is off.
What stops it, exactly, and what was done in Go.
(1) exec: "panic: init: exec of /bin/netd failed: 12" (ENOMEM), the
image's file-backed pages 4382 (8.0 MB text, 8.7 MB rodata, 0.4 MB
data) past EXEC_MAX_PAGES (4096, proc/exec.c), with n1c's zero pages
not counted; n1d's paragraph had seen it for nebsvc. Around it:
build.sh builds with inlining off (-gcflags=all=-l), 4013 pages, 83
to spare; a Go that grows or a Nebula that adds a dependency passes
it again. The mend, a grain cut: n1k2 (smaller) exec maps a
read-only segment's file pages from the initramfs's own bytes, one
frame shared and no copy (the initramfs stays in memory), as n1c
did for zeros, so EXEC_MAX_PAGES counts only the writable data, the
tails and the stack; exec_load.lean's loop calling a new primitive
beside exec_zero_page, its pcs renumbered, one trusted line (the
initramfs's pages never written while mapped); a judge of a 20 MB
text in test/diff. Or, the smallest, EXEC_MAX_PAGES raised to 8192
with that judge. Then build.sh's NETD_GCFLAGS default goes.
(2) writev is a frame an iovec (n1j): fdbased's
MaxSyscallHeaderBytes 16, one iovec a write, as n1j's probe; n1j2
(taken) gathers them; when it lands the option goes (outer.go,
`oneIovec`) and this paragraph says so.
(3) prctl (157) ENOSYS, once at start: the runtime ignores it.
Nothing else: no other ENOSYS line, no dropped-frame count, no
kernel message during a run.
Trusted (doc/netd.md, "What it trusts"): the frame device's whole
frames, getrandom (n1g's RDSEED line) for every key and sequence
number, the clock for the certificates, Nebula v1.12.0 and gVisor as
the proxy serves them under go.sum's checksums, the patch as read,
the CA and node files in the image (made per run by the judge); not
the outer network (Nebula's handshake and firewall; the judge's
firewall is open). Left: DNS on the outer stack (net.Resolver over
it), DHCP (gVisor has none), IPv6, the owner's Q1 (C) client library
(doc/netd.md says what the daemon would offer, and the kernel's
AF_UNIX and SCM_RIGHTS it needs), the patch offered upstream.
(n1b, smaller model; taken, 2026-11-15)
n1b done, 2026-11-15 (5fd2cf4; its gate: make with no warning and
every "matches" line, the boot and differential tests PASS, each on
its first run). The judge first: user/t_mmap.c, in test/diff, 43
lines agreeing with the reference kernel; before the change this
kernel stopped at its first line (the 512 MB reservation, ENOMEM).
What landed, all in proc/sys.c (trusted C, no hardware fact; its
guarantees proc/INVARIANTS.md's, its ABI syscall/ABI.md's):
(1) a PROT_NONE reservation costs addresses and no frames, and is
bounded by the mmap area's addresses down to the heap's ceiling
(brk_start + USER_BRK_MAX), not by USER_MMAP_MAX, which now counts
the pages mmap ever gave frames at the call without MAP_FIXED;
(2) MAP_FIXED only where every page of the range is the caller's
own, reserved or mapped, inside [mmap_next, USER_MMAP_TOP), and
EINVAL otherwise (a hole a munmap left, past a reservation's end
into one, anywhere never mapped), where Linux maps over anything:
the documented difference, and the judge's three lines that check
each kernel gives its own answer. What is there is replaced by a
reservation or by zeroed frames had before the old pages go, so a
committed page reads zero at its first touch and ENOMEM leaves the
range as it was; the frames are taken at the call, where Linux
takes them at the touch (no fault-path change: vm/space.c is
untouched). mmap_next and mmap_pages do not move: no address is
handed out twice by the kernel's choice. (3) madvise(MADV_DONTNEED)
gives a mapped page's contents up, a fresh zeroed frame under its
permission (a frame a fork shares stays the other space's); ENOMEM
for a page neither mapped nor reserved, the advice still taken for
the rest, as on Linux. Also: a length above the user half is ENOMEM
(page_up wrapped to zero pages before).
Proved and trusted: no theorem changed. None of the Lean is about
the choice of a range; the one precondition the emitted code has of
its caller, space_map on an empty entry (space_bad_map otherwise),
holds because MAP_FIXED and DONTNEED unmap first, under the group's
mm_lock. The statement that changed is the documents' "addresses
are never reused": now "mmap hands out no address twice; MAP_FIXED
re-maps addresses already the caller's own" (syscall/ABI.md).
The Go hello-world (user/go/hello, go1.27.4) on this kernel now runs
to its end: "syscall: 204 is not implemented" (sched_getaffinity,
n1e), then "t: hello from go", exit 0. Left: n1c's exec limit for
the programs that import crypto/rand; frames taken at the commit
rather than at the touch, if a long-running Go heap needs it.
(n1c, smaller model; taken, 2026-11-15)
n1c done, 2026-11-15 (0b22237; its gate on the tree it was done on:
make with no warning and every "matches" line, test/boot PASS,
test/diff PASS; after the rebase onto n1b, lake build of exec_load,
make NOCHECK=1, test/boot PASS and test/diff PASS, 16 programs, each
on its first run). Landed: a PT_LOAD segment's memory past its file
bytes (the .bss) is zero pages that take no frame at exec. Each maps
one shared zero frame (proc/exec.c), copy-on-write when the segment
is writable, so a page's first write gives it a frame of its own by
the fork's fault path (vm/space.c, space_fault) and a read shares
the zeros, as Linux's zero page does. The partial page where the
file bytes end is zeroed past them, as before. EXEC_MAX_PAGES (4096)
now bounds the frames exec makes: pages filled from the file, the
tails, the stack. EXEC_ZERO_MAX_PAGES (65536, 256 MB) bounds the
zero pages, since each still takes a page table's entry and a
table-frame shortage panics in hal/mmu.c's table_below; otherwise a
segment's memory size is bounded by the user half's addresses (it
ends at or below the stack's base, proved). n1b landed eager commits
(zeroed frames), not an untouched zero mapping; with one (a range
the fault path fills, no entry until touched) the zero pages would
switch to it and EXEC_ZERO_MAX_PAGES would go, leaving the addresses
as the only bound. Proved (proc/exec_load.lean, re-emitted
exec_load.c): the zero loop calls a new primitive, exec_zero_page,
per page in place of exec_page_frame and exec_frame_zero; the
listing is one instruction shorter, and every theorem keeps its
statement at the renumbered pcs (no_wrap, ehdr_within, phdrs_within,
field_index, fill_within, frame_page, now of the zero page at 115,
tail_page, zero_tail, set_result, load_inv_tso). No theorem read
EXEC_MAX_PAGES: only the docstrings did, as the bound that ends the
loops, and those now say what each bound counts and that the loops'
ending is said, not proved. exec_load_sim.py agrees, 100000 images.
Trusted: exec_zero_page, exec_page_frame never returning the zero
frame (it unmaps one there and makes a frame), and the zero frame
written by nothing after its publication, held by a reference never
dropped (arch/x86_64/INVARIANTS.md, "proc/exec.c"). Judges:
user/t_bss.c (48 MB .bss and three pages and a part of data; reads
and writes the first, middle and last pages; a fork's child writes
an untouched page and the parent still reads zero) and
user/t_bssexec.c (a child execs it, then init does), 8 and 18 lines
in test/diff, agreeing with the reference kernel. Before the change,
t_bss stopped at "panic: init: exec of /bin/t_bss failed: 12" and
t_bssexec printed "t: child exit 112" and "t: execve failed, errno
12". The timers probe (user/go/timers, go1.27.4) now runs past exec
and, with n1b, past mallocinit; it stops at "syscall: 291 is not
implemented", "runtime: epollcreate failed with 38", "fatal error:
runtime: netpollinit failed" (n1d's), after 204 (n1e's). Left: the
switch to an untouched zero mapping if vm/ gets one; a file page
wholly past the file's end is still a zero page, not SIGBUS.
(n1e, smaller model; taken, 2026-11-15)
n1e done, 2026-11-15 (139a216). sched_getaffinity (204):
the online CPUs for the caller or any live thread (nothing pins a
user thread; sched_setaffinity stays ENOSYS). The judge is
user/t_thread.c's ten affinity lines, both kernels under -smp 4
-cpu max -m 128M; ENOSYS on every line before. Measured on the
reference: the raw call answers len cut to 32 (its cpumask_size(),
NR_CPUS 256: 8 for 8, 16 for 16, 32 for Go's 8192), EINVAL for len
0, 4 or 12 (too short, or not a multiple of 8), ESRCH for 99999 and
-1, EFAULT for NULL, 1 and a kernel address, in the order EINVAL,
ESRCH, EFAULT; len and pid taken as 32 bits (2^32+8 is 8, pid 2^32
is the caller). CPUMASK_LEN = 32 here to agree. Proved: the
dispatcher's new case (syscall/dispatch.lean, regenerated by
regen_proof.py, 1020 instructions) checks the pointer after the
primitive, cuts the count to CPUMASK_LEN and copies out at a new
site, pc 1009, which sites_checked covers, dispatch_copy's
copies_stay carries through the HAL's copy and ucopy_sites pairs
with the scratch copy-out body (65 rows, 75 sites). Trusted: the
body sys_sched_getaffinity (proc/sys.c) and proc_thread_live
(proc/proc.c, tkill's walk), proc/INVARIANTS.md. The Go
hello-world on this kernel (with n1b and n1c in) prints "t: hello
from go" and exits 0; a probe printing runtime.NumCPU and
GOMAXPROCS (not checked in) prints 4 and 4; prctl (157) is ENOSYS
and survived. The gate: make (no warning, 66 "matches"), boot test
PASS, differential PASS; after the rebase, NOCHECK, boot and diff
again: t_cow differed on the first run, the reference kernel's
register dump inside its lines 16 and 17 ("< t: write to a
re[    2.508578] RBP: 0000000000000000 R08: 5e57544d484aff64 R09:
8080808080808080"), and agreed on the second.
(n1g, smaller model; taken, 2026-11-15)
n1g DONE, 2026-11-15 (ca51fdf, the emitted C in the two after
it; its gate: make with no warning and every "matches" line, the
boot and differential tests PASS, again after n1e's rebase).
getrandom's bytes come from ChaCha20 under fast key erasure, keyed
from RDSEED. Where it lives: random/, a directory of its own (a
kernel service with a lock and state, not a routine of lib/), in a
language of its own, random/wlang.lean: 32-bit words with +, ^ and
rotations, which model/Lang.lean lacks (no bitwise operation),
printed to random/random.c by random/random_gen.lean.
What landed. random/chacha.lean: RFC 8439's block function as the
RFC writes it (qr, quarterRound, innerBlock, initState, blockSpec,
the state a list of words), the RFC's vectors of 2.1.1, 2.2.1,
2.3.2 and A.1 #1 and #2 checked against it by evaluation (#guard;
also against OpenSSL when written), and the program
chacha20_block is printed from. random/drbg.lean: random_take
(under random_lock: the key in force to the caller, the key
replaced by words 0 to 7 of its block 0, the count advanced, 1
when it reaches RANDOM_RESEED_REQUESTS = 4096), random_blocks
(outside the lock: blocks 1 to m of that key, the copy wiped) and
random_reseed (under the lock: the key xored with eight seed
words, the count 0). random/random_glue.c (trusted): the source
at boot, a request of at most 256 bytes (the dispatcher's chunk),
the byte copy out, the reseed when due, and the emitted block run
on RFC 2.3.2 at every boot (a panic on a difference).
arch/x86_64/hal/rdseed.c (trusted): the CPUID tests and RDSEED and
RDRAND with bounded tries. proc/sys.c's random_fill_chunk calls the
glue; the xorshift is gone. The lock is class random, devices 2, a
leaf (concurrency/LOCKORDER; concurrency/lockorder.c knows it).
What is proved. blockBody_spec: the program's out[0..16) is
blockSpec of the key, counter and nonce it is given, for every
memory; the in-place quarter round is 2.2's because the four
indices are distinct (qr_place). take_spec, reseed_spec,
blocks_spec, and request_spec, the two in sequence: each word of
the n bytes asked for is a word of block p / 64 + 1 of the key in
force at the take (counters 1 to 4, never 0), the new key is block
0's words 0 to 7, and the caller's copies are zero after; so no
output block is a key's block, and the state after a request holds
block 0's words and the count, nothing of the output. take_section:
the section is RANDOM_SECTION_MAX = 1069 steps (CHACHA_BLOCK_STEPS
= 1051 of them the block), reseed's 9, random_blocks takes no lock,
none nests a lock or loops on a count it does not fix; words_locked:
the key and the count are named only inside the sections. Axioms
pinned: propext, Quot.sound, and Classical.choice where by_cases.
What is not proved. Unpredictability, which rests on the axiom
line; that block 0 does not reveal the key (fast key erasure's
cryptographic half); the composition under the lock as one theorem
(argued from corelock's mutual exclusion and words_locked:
random/wlang.lean has no CPUs); the printer's correspondence; that
the wipes reach registers and spills.
What is trusted, the axiom lines (arch/x86_64/INVARIANTS.md): "RDSEED
r64 (RDRAND r64) sets CF when r64 holds a valid word of the entropy
conditioner (of the DRBG it seeds) and clears CF, with r64 zero,
when none was ready ... a valid word is unpredictable to user
programs, whatever they have seen of earlier words; on real
hardware a belief about the part, not a fact of the manual",
"RDSEED and RDRAND exist where CPUID says so: CPUID.(EAX=07H,
ECX=0):EBX bit 18 and CPUID.01H:ECX bit 30", and the entries
hal/rdseed.c (tries RDSEED_TRIES = 1024, RDRAND_TRIES = 10) and
random/random_glue.c (with RANDOM_WIPED, the compiler barrier).
The sources, chosen: RDSEED, else RDRAND, else the time stamp
counter with the boot line "random: WARNING: no RDSEED or RDRAND
answered; getrandom is seeded from the time stamp counter and is
not fit for keys". QEMU -cpu max has both on both kernels; the
harness's -cpu did not change. The flags, chosen: checked first in
the dispatcher (the getrandom arm's condition now has the flags
below GRND_FLAGS_END = 6 of the low 32 bits, the same instruction
count, so no pc moved there; a new last case returns EINVAL, three
instructions before ENOSYS, after n1e's arm), then EFAULT, then the bytes; seeded
before any user program, so no flag waits and none is EAGAIN, the
reference kernel's answers once ready. Without RDSEED and RDRAND
the answers are the same and the boot warns: a divergence in
syscall/ABI.md (the reference kernel waits, GRND_NONBLOCK EAGAIN);
answering it would need the arm to read kernel state, an insertion
in the dispatcher's middle, owed if wanted. The judge: user/t_random.c
in test/diff (lengths 0, 1, 32, 256, 257, 4096; two draws differ;
the flags each way, the upper half ignored, EINVAL before EFAULT;
EFAULT outside the user half and in an unmapped page; 4096 bytes not
constant and 40 to 60 per cent ones).
Cost: CORE_MAX's lower bound is now RANDOM_SECTION_MAX = 1069 steps
(one block under a core lock), ten times KVAREGION_MAX's 107. A
per-CPU generator (no lock) or a shorter section is the mend if
that matters.
Left: virtio-rng mixed in (after n1i); /dev/urandom and /dev/random
as files are not needed by Go or Nebula: the survey's traces open
no /dev path but /dev/net/tun (e), and the runtime and crypto/rand
use getrandom.
(n1h, smaller model; taken, 2026-11-15)
n1h done, 2026-11-15 (e4dfd1d; its gate: make with no warning and
every "matches" line, pci_cfg.c's among them, the boot test PASS
three times and the differential test PASS). The kernel reads PCI
configuration space and knows what is on bus 0; nothing is driven.
What landed: devices/pci/ (pci.lean, pci_gen.lean, pci_cfg.c
emitted; pci.c, pci_prims.h and pci.h trusted; Makefile;
INVARIANTS.md), the scan's call in start_kernel just after
smp_start, on the boot CPU before the first thread is created (see
below for why not before), the lock class pcicfg (devices 3, core,
a leaf; n1g's random took 2) in concurrency/LOCKORDER and, outside
the brief's list, in concurrency/lockorder.c (enum core_class and
core_class: an unregistered core lock panics the run-time check at
its first acquire; added lines only), a virtio-net device at slot 4
of this kernel's boot test (test/boot/run.sh, no backend; test/diff
unchanged) and seven checked lines there.
Proved (devices/pci/pci.lean; size_probe and addr_inj's axioms
propext, Classical.choice, Quot.sound): each of the five emitted
functions ends from any locals, writes no memory and computes its
Lean function (addr_tr, port_tr, kind_tr, base_tr, size_tr); the
address word is below 2^32 with bit 31 set and bits 30..24 and 1..0
clear (addr_lt, addr_enable, addr_reserved), its fields recovered
(addr_bus, addr_dev, addr_fn, addr_off), distinct in-range (bus,
device, function, dword) give distinct words (addr_inj); the data
port of a 1, 2 or 4 byte access is inside 0xCFC..0xCFF, aligned
(port_window), 0xCFC plus the low bits of an aligned offset
(port_aligned); a BAR's base below 2^64 of 32-bit words (base_lt);
the size is the lowest set bit above the type bits, and a BAR whose
bits k and up of W are writable decodes as 2^k (size_probe; W 32,
64 for a pair, 16 for an I/O BAR whose upper half reads zero).
Trusted, the axiom line (arch/x86_64/INVARIANTS.md, "devices/pci/
pci.c and devices/pci/pci_prims.h"), in short: "outw and outl write
16 and 32 bits to an I/O port, inw and inl read them, each the one
instruction ... The machine's PCI host bridge implements
configuration mechanism 1 ... a function that is absent reads all
ones and ignores writes ... with its decoding off a BAR written all
ones reads back ones in exactly its writable address bits, which
are bits k and up of the register (of the pair) for a region of 2^k
bytes ... A device decodes nothing of a BAR while its command
register's decoding bits are clear, and clearing them and setting
them back has no other effect." The port traffic, the lock, the
probe's order (decoding off, each BAR restored, the command register
restored), the capability walk (status bit 4, pointer at 0x34, low
bits masked, below 0x40 ends, at most PCI_CAPS_MAX entries) and the
table are pci.c's, trusted. Bridges: listed ("bridge to bus N, not
followed"), never followed; QEMU's pc machine has none on bus 0.
The lines, as QEMU 9.2.4's pc machine gives them (addresses are
SeaBIOS's): 00:00.0 8086:1237 host bridge; 00:01.0 8086:7000 ISA
bridge, header 80, with 01.1 8086:7010 IDE (bar4 io /10) and 01.3
8086:7113 ACPI (irq 9 pin 1); 00:02.0 1234:1111 VGA (bar0 mem32
/1000000, bar2 mem32 /1000); 00:03.0 8086:100e, QEMU's default
e1000, listed and not checked (a QEMU without user networking has
none); and the added "pci: 00:04.0 1af4:1000 class 02.00 header 00
irq 11 pin 1 bar0 io c040/20 bar1 mem32 febf1000/1000 bar4 mem64
fe000000/4000 msix 98 vendor 84 70 60 50 40", the transitional
virtio-net with its five virtio structures' capabilities.
For n1i: pci_find(0x1af4, 0x1000) (or 0x1041, the modern id, if a
machine gives it) returns the entry: bar[] (kind, base, size), msix
and msi (offsets, 0 if absent), vendor_cap[0..nvendor) (the virtio
capabilities in list order; their cfg_type, bar, offset and length
are at +3, +4, +8 and +12, read with pci_cfg_read8/32), irq_line and
irq_pin; pci_cfg_read8/16/32 and pci_cfg_write8/16/32 for the
command register (bus mastering and decoding, which n1i sets) and
the MSI-X capability. Not done here: no BAR is mapped, no interrupt
routed, bus mastering left as the firmware left it (off).
Placement, measured: with the scan before smp_start (its first
landing, not pushed) the boot test failed "serial: 4 cpus online:
FAIL" in two runs of five, the log "smp: 2 cpus online" with the
other APs' "cpu N: up" just after: each command-register and BAR
write makes QEMU rebuild its memory map, and that delayed the APs
past smp_start's fixed four-tick wait. Boots to the smp line: 7 of
10 with four CPUs with the probes, 10 of 10 with the scan's call or
its BAR probes taken out. After smp_start nothing waits on it.
(n1i, larger model; taken, 2026-11-15)
n1i done but for one joined theorem, 2026-11-16 (e239ce0; its gate:
make with no warning and every "matches" line, virtq.c's among them,
the boot test PASS three times and the differential test PASS, each
on its first run; after the rebase that brought n1d's epoll, make
NOCHECK=1, the boot test and the differential test PASS again). The kernel sends and receives Ethernet frames
through a virtio-net device; the queue's protocol is proved, the
device's side trusted and written down. All in one landing: the four
steps were built and gated together (the first full make of the
container took the session's first hours, and each step's gate would
have been that again), so no emitted program was ahead of its step
theorem at any commit.
What landed, by step. (1) The transport, devices/virtio/virtio_pci.c
and virtio.h, trusted: the four structures found through n1h's
vendor capabilities and the BAR mapped uncached in the kernel's area
(one run more of KVA_RUNS_BOOT, under kva_lock), reset, ACKNOWLEDGE,
DRIVER, features (VERSION_1 required, MAC required and taken,
nothing else: no offload, no mergeable buffers, no control queue,
no event index, no indirect descriptors; QEMU's device works
without a control queue), FEATURES_OK re-read, the two queues'
sizes (VIRTQ_N = 64 of the device's 256) and three addresses, each
enabled, DRIVER_OK; memory decoding and bus mastering on, INTx
enabled. Refused with a line: legacy-only (no common configuration
capability), structures not in one memory BAR of at most
VIRTIO_BAR_PAGES_MAX pages, no VERSION_1, no MAC, fewer than two
queues, a queue smaller than VIRTQ_N. (2) The split virtqueue,
devices/virtio/virtq.lean, emitted as virtq.c (virtq_gen.lean):
virtq_alloc, virtq_free, virtq_offer (the descriptor's three fields,
the ring's slot, the index, in that order, then the fence, then the
notify decision from the used ring's flags) and virtq_reap (up to
the device's index, one entry a call, the entry's descriptor checked
before use). One descriptor a buffer, no chains. virtq_glue.c,
trusted, makes a queue (frames of a new owner FRAME_OWNER_VIRTIO)
and holds the loopback selftest: a device within its contract played
in C on a private queue, 65728 buffers through it so the 16-bit
indexes wrap, out-of-order returns, misuses refused. (3)
devices/virtio/virtio_net.c, trusted: 64 receive buffers offered at
start and offered again as each is done with; a received frame's
length checked against the 12-byte header, NET_FRAME_MAX and the
buffer, its descriptor queued for a reader (at most NET_RXQ_MAX =
16; one beyond is dropped, counted, and its buffer offered again);
transmit of one frame behind a zeroed header, REFUSING (NET_FULL)
when all 64 transmit buffers are with the device, never waiting;
the interrupt INTx through the I/O APIC, level-triggered
(ioapic_route_level, new in hal/ioapic.c; VECTOR_NET 36), not MSI-X:
the line was there on the harness's machine (irq 11) and a level
entry acknowledged at the device needs no message table, so less is
trusted. The stub reads the ISR status (lowering the line), posts,
EOIs; the thread, pinned, reaps an entry of each ring a turn,
unmasked; it is created and the line routed with preemption off,
so both are the same CPU's (the handoff's condition, which the
serial port's and the keyboard's set-up leave to chance). (4) The judge, in the boot test, QEMU's user network
behind the device (test/boot/run.sh: -netdev user,ipv6=off, so the
network sends nothing unasked): the MAC 52:54:00:12:34:56 printed;
an ARP request for 10.0.2.2 answered, the reply's first 42 bytes
checked against the expected frame byte for byte (64 bytes long:
"10.0.2.2 is at 52:55:0a:00:02:02"); "100 ARP exchanges with the
gateway, none lost (100 sent, 100 received, 0 other frames, 0
dropped)"; "24 requests with no reader: 16 replies kept (NET_RXQ_MAX
16), 8 dropped and counted"; 124 interrupts for 124 frames each
way, 0 bad lengths, 0 bad used entries. Eight checked lines.
Proved (all for any N dividing 65536; axioms propext,
Classical.choice, Quot.sound). The machine is its own, not Sem.lean's
n CPUs: one driver (the callers serialise a queue's four operations
under its lock, trusted by reading) and the device as the
environment, between any two instructions. virtq_inv.lean, against
ANY device that cannot write the driver's own words (`Hav`):
`pinv_reachH` (the free stack distinct, below N, exactly the
descriptors marked free; a mark changed only from the mark the
operation expects) and `index_safe` (every array indexed below N,
for each instruction of the listing that indexes one). virtq_thm.lean,
against a device within its contract (`Dev`), from a queue as
virtq_init leaves it (`Start`): `inv_greach`, and from it
`avail_distinct`, `used_distinct`, `parts_disjoint`, `mine_nowhere`
(a descriptor is the driver's, the available ring's, the device's or
the used ring's, and never two), `in_hand_offered` and
`not_offered_stable` (the device has and writes only buffers marked
offered), `touch_exclusive` (the caller's write to a held buffer is
to one the device does not have), `desc_write_mine`, `wrap_ok` with
`slot_ne` and `slot_wrap` (at most N out, the indexes the totals
modulo 65536, live entries in different slots), `reap_never_bad`;
`erase` (the proof's ghosts constrain no run). virtq_tso.lean, the
driver with a store buffer: `tso_reachH` (its run seen through the
buffer is a sequentially consistent run, so `tso_pinv` and
`tso_index_safe`) and `idx_last` (when the index's store is next to
reach memory the buffer holds nothing else). net_stub.lean:
`net_stub_bounded`, STUB_NET_MAX = 22, `net_le_max` (at most
STUB_MAX, so INTR_OFF_MAX stands as it was).
The statement asked and the one proved, where they differ. "Not
freed while offered (the frame allocator's out at most once
joined)": a queue's frames are never freed while its device runs,
so the join is an assumption of the start, `Start.ba` (the buffers'
addresses distinct, which is one owner per frame), not a theorem
across the two modules. "Under x86-TSO the device never sees an
available index covering a descriptor whose stores are still
buffered": proved as `idx_last` plus the listing's order (the
descriptor's and the slot's stores at pcs 23 to 27, the index's at
30, the fence at 31), against any device; NOT proved as one theorem
of the store-buffer machine with the contract's device, which is
the areas' invariant on the view joined to the buffer's shape
(sketched in virtq_tso.lean's docstring: the pending stores are for
the descriptor being offered and its slot, the index pending only
at the fence; a take then reads no pending word because its index
is below the pending one). The simulator checks the joined
statement.
On executions first (devices/virtio/virtq_sim.py, the program read
out of virtq.lean's listing, N 4, the indexes started below a wrap;
last line "virtq_sim: ok"): contract, every clause of PI, PLoc, CG
and CL after each of 1.6 million steps, with about 5000 each of
offers, takes, fills, publishes and reaps; tso, no take over a
pending store; tso-swapped (the index stored before the ring's
slot), 140 such takes and VIRTQ_BAD answers; and a device outside
its contract, one breach a run: `early` (takes an entry the index
does not cover) fails CG.inf, k2, k3, nd, ow, us, CL.l22, r46, r49,
r55 and writes a buffer not offered; `unfilled` (raises the used
index over an unwritten entry) fails CG.k2, k3, CL.r46, r49, r55;
`twice` (a head returned twice) fails CG.av, k1, k3, ow, us, CL.l22,
r46, r49, r55 and writes a buffer not offered; `stray` (writes a
buffer it does not have) fails only the frame. In all four the
driver's own clauses (PI, PLoc) held: what pinv_reachH says.
The device's contract as assumed (virtq.lean, `Dev`; quoted with
the specification's sections in devices/virtio/INVARIANTS.md,
"Assumed of the device", ten numbered facts, each observed on QEMU
9.2.4): it takes an entry (the ring's slot and that descriptor's
fields) only when its count of entries taken differs from the
available index; it writes a buffer only of an entry it has taken
and not returned, and only if the descriptor said device-writable;
it writes a used entry once for an entry it has taken, with a
length at most the descriptor's; it raises the used index only over
entries it has written, by any number; it may set the used flags to
anything. Atomic in the model and not in a device: a take reads
four words at once and a fill writes two, which the invariant makes
harmless (the driver writes none of them meanwhile: `desc_write_mine`,
`CG.ring`) but which is not itself a theorem.
Trusted, the axiom lines (arch/x86_64/INVARIANTS.md). "devices/
virtio/ ... the function with vendor 0x1af4 and device 0x1041 or
0x1000 is a virtio 1.x network device whose modern interface is as
the specification says, in the ten numbered facts of
devices/virtio/INVARIANTS.md ... Of each queue the device keeps the
contract of devices/virtio/virtq.lean (`Dev`) ... A DEVICE THAT
BREAKS ITS CONTRACT IS NOT CONTAINED: bus mastering is on and the
machine has no IOMMU, so the device can read and write any physical
memory, the kernel's text, page tables and every process's pages
included; against a device that at least leaves the driver's own
words alone the queue's accounting and its indexes stay sound
(virtq_inv.lean, pinv_reachH, index_safe), and nothing else is
claimed. Of the machine: the function's interrupt line register
names the I/O APIC input its INTx pin drives ... level-triggered,
active high, shared with no device that asserts it ... a
redirection entry with bit 15 set delivers the vector while the line
is high and remote-IRR is clear, and the local APIC's EOI clears
remote-IRR." And, by reading, that the C keeps the queue's lock and
holds what it touches. Constants given there: STUB_NET_MAX = 22 (T,
under STUB_MAX) and, to CORE_MAX, VIRTQ_SECTION_MAX = 27 model steps
(R: virtq_alloc's 7 and virtq_offer's 20, or virtq_reap's 15 and
virtq_free's 10); neither grows with VIRTQ_N or with a backlog: the
stub reads no ring and the thread reaps an entry a section,
unmasked. A new lock class virtq (devices 4, core, a leaf;
concurrency/LOCKORDER and lockorder.c).
For n1j (devices/virtio/virtio_net.h, the contracts there):
virtio_net_send(frame, len) -> NET_OK, NET_NODEV, NET_BADLEN or
NET_FULL, never waits; virtio_net_recv(buf, cap) -> the frame's
whole length (above cap: the copy is cut) or 0, never waits;
virtio_net_readable() for a poll's scan; virtio_net_seq() and
virtio_net_wait(seq, ticks), the wait: read the word, test, sleep on
it; it counts up, with a wake and poll_notify, after each frame
queued and each transmit buffer returned; virtio_net_mac,
virtio_net_up, virtio_net_stats_read.
Outside the brief's list, added lines only: concurrency/lockorder.c
(the class's four lines, as n1h's), memory_management/page_alloc/
frame.h and memory_management/INVARIANTS.md (FRAME_OWNER_VIRTIO),
vm/kva_region.h and vm/INVARIANTS.md (the BAR's run named among
KVA_RUNS_BOOT), arch/x86_64/hal/apic.h (VECTOR_NET). devices/pci:
no helper was lacking.
Left: the joined TSO theorem above; VIRTQ_SECTION_MAX as a theorem
(a rank over virtq.lean's listing, stub_line.lean's shape) and the
callers' discipline in virtio_net.c as a proved program (today the
queue's lock and "touch only what you hold" are by reading); a
bound on the device (none can exist: it may keep a buffer for
ever); link state, a second device, a reset after start; the
differential test's machine has no network device, so the driver is
judged in the boot test only; virtio-rng on this transport (n1g's
left item) is now possible. HACKING: the directory in "What builds
what" and the two modules' times.
(n1d, larger model; taken, 2026-11-15)
n1d done, 2026-11-16, in two landings (step 1, the eventfd:
de48ada; step 2, epoll: d7ee50f).
The judges first, each run three times on the reference kernel with
no line differing: user/t_eventfd.c (49 lines) and user/t_epoll.c
(151 lines), both stopping here at "syscall: 290 is not implemented"
before the change. Three things this kernel answers otherwise than
Linux are lines that are true when the kernel they run on (uname)
answers as syscall/ABI.md documents: EFD_SEMAPHORE (EINVAL here), a
read or write of no bytes on an eventfd (0 here, the file layer's
answer before the file is asked; EINVAL on Linux), and for epoll a
registration after its descriptor is closed with a duplicate open
(gone here, kept by Linux) and an epoll inside an epoll (EINVAL
here). What the reference kernel showed and this one matches: after a
partial read of a pipe an edge-triggered registration is not
reported again, and is at the next write, read or not; a second
write to an eventfd with nothing read is a new edge, two writes
between two waits are one; EPOLL_CTL_MOD re-arms; EPOLLHUP and
EPOLLERR are reported with events 0; EPOLLRDHUP on a pipe is never
reported; a bad array is EFAULT only with an event to deliver;
adding an epoll to itself is EINVAL.
Step 1, the eventfd (files/eventfd.lean, 89 instructions; emitted
files/eventfd.c: eventfd_read, eventfd_write, eventfd_poll). Not the
pipe's shape where it does not fit: a counter is one word, so there
is no lock; every change of the count is one compare-and-exchange
of the count the caller loaded (a read's for zero, a write's for
the sum when it is at most EFD_MAX), a failed exchange starts the
call again, and every exchange that succeeded is followed by
eventfd_wake, the sequence word counted up. A caller sleeps only
after it has loaded the sequence word and then loaded the count a
second time. Proved (files/eventfd_inv.lean, `Inv_step`,
`Inv_reach`; 26 s): `count_le` (so the C's EFD_MAX - c and c + v do
not wrap), `count_step` (a step changes a count only as a read's
exchange of a count not zero for zero or a write's of the count for
the count plus its value), `read_ret`, `no_lost_wakeup_reader`,
`no_lost_wakeup_writer` (a caller in the wait whose word is still
what it read, with a count to read or room, has some CPU between
its exchange and its count of the sequence word), `owe_paid`, and
`eventfd_tso`: the program has no plain store, so every state of an
x86-TSO run is a state of a sequentially consistent one by
Model.ReachT_storeFree, the whole of its x86-TSO proof.
files/eventfd_sim.py runs the clauses (300 runs agree; its mutant
without the second load loses a wakeup in 43). Trusted
(arch/x86_64/INVARIANTS.md): files/eventfd_alloc.c (the record made
with its open file and freed by the file's release, so its lifetime
is fd.lean's reference; the table; sys_eventfd2) and
files/eventfd_prims.h (eventfd_wake, the wait). EFD_SEMAPHORE is
absent: EINVAL.
Step 2, epoll, level- and edge-triggered together (one program: the
edge is a clause of the same scan, so there was no level-only
program to prove first). The design, and why. (a) The interest list
is EPOLL_WATCH_MAX = 64 slots, one frame, in the epoll's record
under an adaptive lock of a new class, epoll (files 4,
concurrency/LOCKORDER): a program sees ENOSPC at the sixty-fifth
ADD, where Linux's limit is per user and high. (b) A registration is
of a descriptor and holds no reference and no pointer: it keeps the
descriptor and the serial of the file it named (struct file gained
`serial`, a count of the files ever made). Every scan asks the
caller's descriptor table for the descriptor again, so the file
examined is live by fd.lean's theorem, and a registration whose
descriptor is closed or names another file is taken out by the scan
or the epoll_ctl that meets it. That is the answer to "what happens
to a registration when its file's last descriptor closes", and to
the first, not the last: Linux keeps a registration while a
duplicate is open, with no way left to remove it; here it leaves.
(c) A file's readiness change reaches the epolls by the one shared
poll channel, kept: a waiter reads the sequence, scans its whole
list, sleeps comparing the sequence. The cost as a bound: every
event on any file wakes every epoll waiter, and each makes at most
EPOLL_WATCH_MAX probes (a descriptor get, the file's poll
operation, a put) an event. Per-file watcher lists (the
whiteboard's row) were not built: poll and select are as they were.
(d) Edge-triggering is a generation per file and a recorded
generation per registration, not a ready list: file_ops gained
`gen`, a count that goes up before the poll queue is notified at
every event that can make poll answer more (a pipe end's wait word,
an eventfd's, the terminal's readers': words that were there). An
edge-triggered slot is reported when ready and armed (new or
modified) or at a generation other than the one recorded at its
last report. Level sampling alone would lose the edge of data read
to EAGAIN and written again between two scans, which is what the Go
runtime does. One difference from Linux follows from using the
pipe's words as they are: a pipe's write end sees an edge at every
read of the other end while it has room, where Linux gives one only
when the pipe was full. (e) Lock order: the epoll's lock is held
across no call. A scan takes it twice a slot, the probe (the
descriptor table's lock, the file's own) between the two with no
epoll lock held, and a slot changed meanwhile is passed over, its
changer notifying. (f) Every store to a slot is an atomic exchange,
so the program has no plain store and its x86-TSO theorem is
ReachT_storeFree again, at the cost of a locked instruction a word
written (seven for an ADD, two for an edge's report); the pipe's
footprint argument did not have to be carried over. On the
simulator first (files/epoll_sim.py, the program's own flat form
with EPOLL_WATCH_MAX 2, 300 runs): mutex; no two slots of an epoll
for one descriptor; `wakeup`, no lost wakeup (a waiter in
epoll_block whose sequence is still what it read, with a slot in
use for a descriptor still naming its file, the file ready, the slot
level-triggered, armed or behind the file's generation, has a notify
on its way); `report`; `edge` (on one CPU at most one report an
event or arming); `stale`; `copy`. Two mutants fail `wakeup`: an
edge decided by the arming alone, and epoll_ctl without its notify.
Proved (files/epoll_inv.lean, 237 instructions, 34 clauses a CPU and
one of memory; `Inv_step`, `Inv_reach`): `epoll_mutex`;
`list_nodup` (a descriptor has at most one registration in an
epoll: the search's loop invariant, by pc); `slot_in_bounds` with
`slot_pcs` (every instruction on a slot's word is at an index below
EPOLL_WATCH_MAX); `report_sound` (what a scan reports its probe
found ready, the descriptor naming the registered file, an
edge-triggered one armed or at another generation); `stale_only`;
`copy_in_range` (the copy is of entry cnt < max, inside the
dispatcher's checked range); `epoll_tso`, `list_nodup_tso`,
`epoll_mutex_tso`. NOT proved, with what stands in: no lost wakeup
for a waiter and one report an edge are the simulator's `wakeup` and
`edge` alone. The theorem needs the scan's passes as a loop
invariant over the slots (each slot examined was not reportable at
its probe, or its changer owes a notify) and a debt for every CPU
that arms a slot or counts a generation: the pipe's fourth layer
(pipe_wake.lean) with a quantifier over slots. It is the next thing
owed here. The lifetime of an epoll is its file's reference
(trusted glue, as the eventfd's); "a file in an interest list is
live or is taken out before it is freed" became, by design (b), "no
file is in an interest list": `stale_only` and the probe's contract.
Emitted: files/epoll.c (epoll_ctl_slot, epoll_wait_user with the
scan, the copies out through copy_out_scratch and the wait's loop).
Trusted: files/epoll_alloc.c (the record, the frame, the table,
sys_epoll_create1), files/calls.c's epoll part (sys_epoll_ctl's and
sys_epoll_pwait's checks, epoll_probe, epoll_event_put, epoll_block)
and files/epoll_prims.h. The dispatcher: epoll_create1 plain;
epoll_ctl's event in by a site (siteEpCtlIn); epoll_wait and
epoll_pwait one arm, the set in by a site (siteEpMask), maxevents
cut to EPOLL_WATCH_MAX and the array's range checked before the
call, with the count's clauses to the call.
The gates. Step 1, on the tree it was done on: make with no warning
and every "matches" line, test/boot PASS, test/diff PASS (t_eventfd
49 lines), each on its first run; its modules' .olean files deleted
and make again; after each of two rebases (n1g's, n1h's and X12c's
commits, then F4c's) the dispatcher's arm put on the incoming
dispatcher by syscall/regen_proof.py, lake build of
syscall.dispatch, dispatch_copy, ucopy_sites and the eventfd's
modules, dispatch.c emitted, make NOCHECK=1, test/boot PASS and
test/diff PASS, each on its first run. Step 2: the same gate whole,
t_epoll 151 lines agreeing on three runs of three. One line of
t_epoll differed on its first runs and was the judge's: its fill of
a pipe stopped at the first page refused, where this kernel's ring
of bytes still had room and said so ("t: ep LT pipe out: filled to
EAGAIN 1: 0" on Linux, "1 a1a2a3a4a5a6a7a8:4" here); the judge now
fills to the last byte. A second cause hid the mend for a run: the
root Makefile's USER_PROGS did not list the judge, so the initramfs
kept the old one (HACKING.md, traps).
The Go probes (user/go, go1.27.4, built by user/go/survey.sh) on this
kernel now. hello: "t: hello from go", exit 0, as before. timers:
runs to its end, three runs of three, its six lines the reference
kernel's ("t: timer fired", "t: pipe gave ping", "t: channel gave
7", "t: crypto/rand gave 32 bytes", "t: elapsed at least 50ms:
true", "t: year after 2000: true"), exit 0; before n1d it stopped at
"runtime: epollcreate failed with 38". netstack: "syscall: 157 is
not implemented" (prctl, survived), "syscall: 53 is not implemented"
(socketpair, the probe's own SEQPACKET pair: /dev/net0 is n1j's),
"t: error: function not implemented", exit 100. nebsvc: "panic:
init: exec of /bin/nebsvc failed: 12", its image of 25.9 MB past
EXEC_MAX_PAGES (16 MB of file pages; n1c raised the zero pages
only): owed before n1k, an owner's or a smaller grain's.
Left, exactly. (1) The wait's theorem: no lost wakeup for an epoll
waiter and one report an edge, the simulator's `wakeup` and `edge`
(above, with the shape of the invariant). (2) files/epoll_inv.lean
is one step theorem of 237 cases, about four minutes on a cloud
container: a split into windows (HACKING.md, "Slow step theorems").
(3) Not built, by the grain's "no wider": EFD_SEMAPHORE,
EPOLLONESHOT, EPOLLEXCLUSIVE, an epoll inside an epoll, more than
64 registrations, per-file watcher lists (every event still wakes
every poller). (4) The lifetime of an eventfd's and an epoll's
record is argued through the file's reference (fd.lean) and the
trusted glue, not joined to fd.lean's invariant as calls_fd joins
the descriptor calls. (5) The dispatcher's range for
epoll_wait_user's copies and `copy_in_range` are two theorems, not
joined as poll's scan is in ucopy_sites.lean (`scanRows`). (6)
n1f's Go programs in the gate can now take the timers probe.
(n1j, smaller model; taken, 2026-11-16)
n1j done, 2026-11-16 (the checkpoint 07dff0f, the Lean; 3f9ff92, the
rest; its gate on the tree it was done on: make with no
warning and every "matches" line, netdev.c's among them, the boot
test PASS three times of three and the differential test PASS, each
on its first run; after the rebase onto c26's first landing, lake
build of netdev_gen, make NOCHECK=1, the boot and differential
tests PASS). A character device /dev/net0 (10:0) whose
descriptor carries whole Ethernet frames over n1i's virtio-net.
Where: files/, since what is new is a file (the file_ops, the open
count, the copies through the file layer) and the driver is used
only through n1i's interface: files/netdev.lean (the program),
netdev_inv.lean (the invariant, the step lemmas, the closers),
netdev_step.lean (the step theorem, a case a pc of 187, about 95 s
on this container, and the run theorems), netdev_gen.lean -> the
emitted netdev.c (netdev_open, netdev_release, netdev_take,
netdev_send, netdev_poll); netdev_glue.c, netdev_prims.h, netdev.h
trusted.
The semantics, chosen. read and readv: one frame a call, its length
returned; a frame longer than the call's buffers is cut and the rest
discarded with the call, as Linux's TAP does (gVisor's endpoint
reads into ten iovecs of 65408 bytes and never meets it); EAGAIN
non-blocking with none, else a sleep. write: one frame a call, below
14 bytes EINVAL (TAP's), above 1514 EMSGSIZE (a packet socket's);
EAGAIN non-blocking with every transmit buffer out, else a sleep.
poll: POLLIN with a frame waiting (virtio_net_readable), POLLOUT
with a buffer free (netdev_tx_room, from the driver's counts: it may
say yes with none free, never no with one); file_ops' gen is the
driver's sequence word, so epoll's edges come at each frame queued
and each buffer returned. fstat S_IFCHR (the initramfs node). ioctl
NETDEV_GETMAC 0x89f0 (6 bytes) and NETDEV_GETMTU 0x89f1 (1500), in
Linux's SIOCDEVPRIVATE range, which Linux gives no character device
(syscall/ABI.md). open: ENXIO with no device, EBUSY while another
open file holds it (option (A)); the frames the driver holds are
dropped at the open and at the close.
What the brief did not foresee, and what was done. A file's
operation sees no system call: read and write reach it in chunks of
SYS_WRITE_MAX (256) bytes (files/rw.lean) and readv and writev are a
read and a write an iovec (syscall/dispatch.lean), so "one frame a
call" needs the call's boundary. Reads: the entry glue counts each
thread's calls (thread.sys_serial, one line in arch/x86_64/hal/
user.c, a field at the end of struct thread with stage_serial; no
offset moves), and a read's first chunk in a call takes a frame into
the thread's stage (its exec buffer's pack, idle outside execve and
select), the call's later chunks continuing it and answering 0 once
it is out. So read and readv are exact. Writes: a write of up to
PIPE_BUF takes the pipe's stage whole (FILE_RECORD, a new flag of
files/vfs.h; files/vfs.c's file_is_pipe answers it too), so write(2)
is one frame. writev is NOT: it sends one frame an iovec, a
difference from Linux documented in syscall/ABI.md; gathering needs
the dispatcher's writev arm to hand a record file the whole vector
(syscall/dispatch.lean and its copy sites), owed, not done here.
Proved (netdev_step.lean; axioms propext, Classical.choice,
Quot.sound; netdev_tso propext, Quot.sound), of every state the
program reaches with the driver as any CPU queueing frames and
returning buffers at any time, each then counting the sequence word:
open_exclusive (no two CPUs hold the device; a holder sees the count
1, so a second open's exchange fails, EBUSY); no_lost_wakeup_reader
and no_lost_wakeup_writer (a caller in the wait whose word is still
what it read, with a frame held or a buffer free, has a driver's CPU
between its count of the queue and its count of the word), owe_paid
(that CPU's next step counts the word); send_len (what reaches
virtio_net_send is 14..1514 bytes); netdev_tso (no plain store:
ReachT_storeFree), with the three theorems under x86-TSO. No
simulator: the clauses are the eventfd's shape, proved outright.
Trusted, the axiom lines (arch/x86_64/INVARIANTS.md): files/
netdev_glue.c and netdev_prims.h, the driver's calls with n1i's
contracts as netdev.lean's bodies (recv and send atomic under the
driver's locks, the queue counted before the word); the open that
installs the file's own table only after the count is taken, so a
refused open's put runs no release; the stage and the copies by
memcpy into the file layer's chunk; and hal/user.c's count. The
copies to and from user memory are the file layer's proved ones
(rw.c, ucopy.c). Outside the brief's list, added lines only:
syscall/syscall.h (EMSGSIZE), files/calls.c (sys_ioctl_len asks
netdev_ioctl_len), files/vfs.c (netdev_init, file_is_pipe),
threads/thread.h and arch/x86_64/hal/user.c (the count), HACKING.md
(two traps). No lock class: the program takes none.
The judge, in the boot test only (test/diff cannot compare it: the
reference kernel's machine has no such device): user/t_net.c as
init, 15 checked lines: the open, S_IFCHR 10:0, a second open
"Resource busy", MAC 52:54:00:12:34:56 and MTU 1500 by ioctl,
EAGAIN and POLLOUT-only with nothing received, 13 bytes EINVAL and
1515 EMSGSIZE, fifty ARP exchanges with 10.0.2.2 by poll and fifty by
edge-triggered epoll (read to EAGAIN at each edge, none reported
again after it), "100 ARP exchanges with the gateway, none lost (100
sent, 100 replies, 0 other)", a blocking read, a 20-byte read cutting
the frame and the next read EAGAIN, writev of one iovec and readv
across three, the open after the close.
The gVisor probe (user/go/netstack, net0.go: where /dev/net0 opens,
one stack on it through fdbased as is, 10.0.2.15/24, the gateway
10.0.2.2; the probe built by survey.sh as before; QEMU's user network
forwards 10.0.2.2:7777 to the host's loopback, where a listener ran):
with MaxSyscallHeaderBytes 16 (one iovec a writev, a documented
fdbased option, the one line not a default), "t: net0 ping: reply
from 10.0.2.2, type 0, 16 bytes", "t: net0 tcp: connected to
10.0.2.2 port 7777", "t: net0 tcp: read "pong\n"", the host's
listener got "ping\n": an ICMP echo answered and a TCP connection
carrying a line each way. With fdbased's default (several iovecs a
writev) the ping and the handshake succeed (one view a packet) and
the first data segment does not: its header and payload leave as
separate frames, the host reads nothing, and the probe's read times
out ("i/o timeout"). Seen on the way: prctl (157) ENOSYS, survived.
For n1k (the daemon): an outer gVisor stack over /dev/net0 works as
above, with MaxSyscallHeaderBytes 16 until writev gathers; one
owner, so the daemon is the device's only user; frames received
while nobody holds the device are dropped at the next open; the MAC
by NETDEV_GETMAC; a frame is lost only by the driver's NET_RXQ_MAX
(16) overflow, counted in virtio_net_stats. Left: writev gathering
(the dispatcher's arm); a receive queue deeper than the driver's 16
if the daemon needs it; poll's POLLOUT from the driver's counts, not
a query of the queue.
(n1j2, smaller model; cut 2026-11-16 as what n1j owes; taken, 2026-11-16)
(X12a, larger model; the owner's ruling (1) of 2026-11-15; taken,
2026-11-15; closed, 2026-11-15, with (iii) stopped: below) The first
cut of X12, three changes and then the bound. (i) A callout's
function runs outside the callout lock (time/callout.lean and its
family: the function's call after the release, with what cancel and
a re-arm may then see proved or said). (ii) X11c's (3)(a): a requeue
does not move a thread whose mark is set (scheduler/sleepq.lean's
requeue and its proofs; what FUTEX_REQUEUE does to a waiter being
timed out or signalled, shown against the reference kernel), so a
kick goes round at most KICK_ROUNDS_MAX times, a theorem. (iii)
X11c's (4): thread_exit's push by the wake list's exchange push, so
an exit loses no round, EXIT_LOSSES_MAX = 0 a theorem. Then
arch/x86_64/hal/intr_off_max.lean: chain_bounded with neither
hypothesis, INTR_OFF_MAX n as the new links make it, and the two
owed link proofs if the cut leaves them needed (the sleep queue's
sections; the callout lock's wait). Each change on a simulator
first; each landed and gated alone. Not in this grain: the pass's
drain in batches and the callout walk's unmasking (the rest of X12).
X12a (i) done, 2026-11-15 (0108c8f; its own gate: make with no
warning and every "matches" line, the boot and differential tests
PASS). A callout's function runs outside the callout lock.
The kernel's behaviour. callout_run_due pops a due callout under its
list's lock as before, then names it in callout_running[cpu] (the
model's `crun`, an exchange), reads the function and its argument,
releases the lock, restores the mask, calls the function, and clears
the word (an exchange). callout_cancel, where it finds its callout
disarmed, reads the arming CPU's word under the list's lock and,
while it names the callout, releases, unmasks and goes round. So a
timeout's kick and sleep_ticks' wake run unmasked, holding no callout
lock; a cancel that meets a running function waits for it unmasked,
in rounds of one short section each, where it waited masked behind
the lock. sleep_ticks cancels its stack callout after its wake,
unmasked (it did not cancel before): the frame must not die with
the word still naming it. No caller's contract changed:
callout_cancel still returns only when the function is not running
and will not run.
What a cancel and a re-arm racing the function may see, proved
(time/callout_thm.lean; under x86-TSO time/callout_tso.lean): a
cancel that finds the callout armed unlinks it and the function
does not run; one that finds it disarmed with the word naming it
goes round, and at that test the callout is disarmed
(`cancel_round`); one that finds the word not naming it has seen
that no CPU has the callout popped (`cancel_round`, by
`Inv.no_run`); where callout_cancel returns the callout is
disarmed, on no list and popped by no CPU (`cancel_sync`, the
statement as it was, `popped` now reaching from the unlink past the
lock's release to the clearing of the word); a re-arm stores into a
callout that is disarmed and that no CPU has popped (`set_fresh`),
given the model's Rely, unchanged: the owner arms only what it
knows unarmed, which it knows from a cancel that returned.
Statements that changed: `fn_due` (the function ran "inside its
CPU's lock section"; it runs with the word naming its callout and
holding no lock: `¬ holding`); `fn_alone` (was "no two CPUs at one
callout's function", is "no two CPUs have one callout popped", the
wider window); CALLOUT_RUN_MAX is 21 where it was 19 (the round is
to its unmask and has the exchange and two loads more; the function
is no longer a step of it). New: `run_named`, `cancel_round`,
`set_fresh`, `Inv.no_run`. Kept as they were: `listed`,
`armed_listed`, `set_unarmed`, `lock_exclusive`, `armed_capped`,
`set_bounded`, `cancel_bounded` (of one round of the cancel),
`run_bounded`, and every _tso form. The program is 150 instructions
where it was 136; the family was renumbered by
time/callout_renum.py and the cases the map cannot make written by
hand (fourteen new pcs; the invariant's `popAt`, `run`, `dueP`,
`dueN`, `cAg`, `cAg01`, `cAg1`, `cA0`).
On the simulator first (time/callout_sim.py): the new program with
every clause checked after every step, the function's own checks
(named by the word, outside every section), and `nowait`, the
cancel without its wait, which fails ("cancel: nobody runs it").
Trusted (arch/x86_64/INVARIANTS.md, time/callout_glue.c's line):
callout_running's storage and that nothing else touches it; that a
function returns and does not follow the callout's pointer; that a
canceller is unmasked and holds no sleepq lock; sleep_ticks'
cancel. Not proved: that the cancel's wait ends, and a count of its
rounds (the function is a prim; it ends when the function returns).
X12a (i) MENDED, 2026-11-15 (0c3b757; its own gate whole). The first
landing made timed sleeps a slice late: 55 ticks for 50, on most
rounds of the boot exercise's sleeper. Found by the bound's gate, on
a boot with no on-time round; four gates had passed on one on-time
round each ("sleeper wakes on time" asked for one line), so 0108c8f
and 1a4ebf5 were on main with it for some hours. The cause is not in
any model: a callout's function, now unmasked and with no count
held, wakes its thread; the wake's preempt_enable yields; the woken
thread runs on the timer thread's CPU before the timer thread has
cleared callout_running, cancels its callout, finds the word naming
it, and spins, unmasked, against a thread that cannot run until the
spinner's slice ends. Every wait's timeout had it, sleep_ticks
(through the cancel (i) gave it) and sleepq_wait_any (its own
cancel). The theorems were true throughout: the cancel returned only
when the function had.
The mend: callout_run_due takes a second preemption count under the
lock, in the arm that popped, and gives it back after the clearing
exchange (two prims, pcs 45 and 54; 152 instructions). So the timer
thread is not switched away from while its word names a callout: the
function's wake leaves need-resched for the pass's own
preempt_enable, as the lock's release did before (i), and a
canceller on the same CPU never finds the word set; one on another
CPU waits for a function that is running. Trusted, a line of
time/callout_glue.c's axiom (arch/x86_64/INVARIANTS.md): that a
count above 0 keeps a thread on its CPU. The family renumbered a
second time by time/callout_renum.py (its second map); every
theorem of (i) stands as stated there, the pcs two higher from 53
(fn_due at 52, cancel_sync at 149, cancel_round at 142, set_fresh
63 to 83); CALLOUT_RUN_MAX is 22. The judge made to see it:
test/boot/run.sh's "sleeper mostly on time" wants half the rounds
within 50 to 53 ticks. Measured after: 21 rounds over three boots,
50 to 53, nineteen of them 50.
HACKING.md has the two lessons (a wait for a thread is a wait for
it to run; a check of a rate must test the rate).
X12a (ii) done but for its count, 2026-11-15 (1a4ebf5; its own gate
whole, then the rebase's rule 4; the differential test agreed on a
first run both times). A requeue does not move a thread whose mark
is set.
The kernel's behaviour. sleepq_requeue, for each thread it would
move, fences, reads the thread's mark under the lock, and where it
is set calls dequeue_wake with that mark where it moved the thread;
the thread counts as one of the moved either way. So FUTEX_REQUEUE
ends the wait of a waiter being timed out or signalled where it
finds it: the waiter returns ETIMEDOUT or EINTR, the requeue's count
has it, and a later wake on the second word does not find it. The
reference kernel moves such a waiter until it takes itself off and
counts it the same; every answer this kernel can give the reference
kernel can give too (syscall/ABI.md, futex). The judge, written
first: two lines of user/t_thread.c, a requeue and then a wake
against a wait ending by its 20 ms timeout, the requeue swept across
it, and against one ending by a signal; what both kernels promise
of the three answers (the waiter is woken exactly when the wake
counts it, a wake counts it only if the requeue moved it) is
checked, sixteen rounds each, "0 odd" on the reference kernel, on
this kernel before the change and after it. The fence: the loop
goes round with the last move's channel stores pending, and a kick's
compare-and-swap writes the mark under no lock, so the mark is in no
stable set of the TSO argument; the read is made with nothing
pending.
Proved (scheduler/sleepq_inv.lean, any number of CPUs up to NTH;
sleepq_tso.lean under x86-TSO): `requeue_moves_unmarked`, a requeue
is in its move only having read the mark clear, and in the other arm
with the mark it read, not 0, as the reason; and the family's
theorems over the new program, 350 instructions (326) in twelve
windows: `lists_ok`, `wake_blocked` (four wakes, where three),
`kick_in_flight`, `wait_reason`, `lock_excl`, `wake_takes_one`,
`listed_in_wait`, `queue_capped`, `sleepq_tso` and the _tso forms.
The invariant gained seven local clauses (uD3a, uD3b, dD3a, dD3b,
rs3, mkNZ, mk0) and the third dequeue site in its roles; the windows
are generated as before (sleepq_regen.py, whose reader of the
listing now takes `.fence`).
NOT proved, and the grain asked for it (proved since, X12f,
scheduler/sleepq_kick.lean, kick_rounds, in the form said there):
that a kick goes round at most KICK_ROUNDS_MAX = 2 times. On executions it does
(scheduler/sleepq_kick_sim.py: the schedule that gave two thousand
rounds gives one against a hundred requeues; the worst found is
two; on random runs no kick exceeds two between two clearings of its
thread's mark, 1039 kicks). Two things stand between that and a
theorem. (1) As asked it is false of the program: a kick whose
thread returns, waits again (the new wait clears the mark) and is
requeued again goes round without limit; a signal sender's kick can
meet that. The true statement is "at most twice between two
clearings of the kicked thread's mark", and a timeout's kick never
sees a clearing, by callout_cancel's synchrony, which is another
program's theorem (time/callout_thm.lean, cancel_sync) and joins
this one by reading. (2) The statement is of a run, and its proof a
ranking over the 350 instructions that no step but the clearing
raises: scheduler/INVARIANTS.md, "The kick's rounds", has the
ranking. `requeue_moves_unmarked` is the fact of it that needed the
program changed; the rest is a module of its own
(sleepq_kick.lean), not written. It bounds no masked stretch: since
(i) no kick is masked.
X12a (iii) STOPPED, 2026-11-15, as the grain allowed ("or stop and
say what is missing if that is a grain of its own"): thread_exit's
push is still the compare-and-swap, and EXIT_LOSSES_MAX = 0 is still
a hypothesis of chain_bounded. Nothing in the kernel changed.
What was done: the remedy on a simulator
(threads/thread_exit_xchg_sim.py, 3a5cc30): thread_life.lean's
program with pcs 47 to 54 replaced in memory by `xold =
xchg(zombies, xt); xt->reap_next = xold` and six ghost assignments,
under thread_life_sim.py's semantics and checks. It holds: twelve
runs of 200 000 steps, 2037 exits and 2031 recycles, the window
with a link pending met by 4 other pushes and 22 takes of the
reaper, every check at every step. Two findings. The six ghost
assignments keep every later pc where it is, so neither family need
be renumbered (thread_life: 271 instructions; life2: 439). And the
reader needs no wait: thread_reap reads a zombie's link only having
seen it BLOCKED, and a thread between its exchange and its link's
store is running, so the wake list's "reader waits out a link not
yet stored" is not needed here, only its invariant.
What moves, and why it is a grain of its own. The list's invariant
changes shape, not range: `Lists.cz`, `cp` and `tk`
(thread_life_inv.lean) are chains through the word `reap_next`; they
become chains through a link that is the word or, for a thread whose
pusher is at pc 48, the head that pusher exchanged out (wakelist's
`linkTo`). Every lemma that carries a chain across a store moves
with it. By module: thread_life.lean (the statement, eight lines of
the listing, the keys at 47 to 54); thread_life_inv.lean (`Lists`,
`preK` narrowed to pc 47, a new key for 48, the clause that a
thread at 48 is listed and RUNNING, which wants the current
thread's state from loop.lean's invariant across the simulation);
thread_life_step.lean (the eight pcs, and the reaper's take and its
load of the link over the new chain); thread_life_thm.lean (the
statements stand); thread_life_gen.lean and thread_life.c (two
lines for the loop). Then the same in threads/life2*.lean, which
has its own copy of the exit at pcs 193 to 200: life2.lean,
life2_at, life2_inv and life2_frame (the classes), life2_tok and its
windows (the token's hand on the list), life2_step's windows,
life2_thm; and its TSO family (life2_tso, _prog, _stab, _thm), where
the argument itself changes: the link's store was drained by the
compare-and-swap that published the thread, and is now a plain
store pending after the exchange that published it, so that the
reaper's load is of a stable word must come from "read only of a
thread seen BLOCKED, which its CPU published after draining", not
from the push's own order. And outside the grain's list:
arch/x86_64/hal/fpu_life.lean and fpu_life_tso.lean (life2's
program beside the FPU's), masked_ends.lean's exit program
(EXIT_ONCE_MAX, and EXIT_TRIP goes), intr_off_max.lean (the
hypothesis struck), the simulators. About twenty-five modules, two
invariants restated; the wake list's proof (wakelist.lean, 1364
lines) is the size of one of them.
X12a, the bound, 2026-11-15 (3a5cc30; its own gate whole).
chain_bounded has one hypothesis where it had two
(arch/x86_64/hal/intr_off_max.lean): `kick_rounds` is struck,
`exit_losses` stays ((iii) stopped). The kick's hypothesis is not
replaced by its theorem: after (i) no masked stretch holds a kick,
so the terms it bounded are gone from the definition (KICK_MAX; a
round's wait behind n - 1 tenures of the sleep-queue lock;
SLEEPQ_SECTION_MAX and SLEEPQ_TENURE_MAX, which were read off
sleepq.lean and never theorems). Trusted in its place, by reading:
that the only callers of sleepq_kick are the callout's function,
called unmasked outside the lock (fn_due), and the signal's sender
under proc_lock, and that no other masked code takes a sleep-queue
lock (X10's row 19 was the callout's function).
    INTR_OFF_MAX n = max (ALONE_MAX n)
                         (HEAD_MAX n EXIT_LOSSES_MAX
                          + PASS_MAX n + TAIL_MAX)
    CALLOUT_SEG_MAX n = n * (CALLOUT_ENTER_MAX + CALLOUT_SECTION_MAX)
The figure at n = 4 (THREADS_MAX = 1024), in model steps: before,
16 339 591 (the head 16 079 715, the pass 259 745, the tail 131);
after, 309 183 (the head 49 307, sleep_ticks behind four tenures of
the callout lock; the pass 259 745; the tail 131):
`intr_off_max_4`, by the kernel's arithmetic. The largest term is
now the pass, THREADS_MAX * (40 + 53 n), the drain; then the
callout's walks, n * 6 * CALLOUTS_MAX. Both are the rest of X12.
New theorems: `chain_bounded_but_exit` (no hypothesis, of every
chain whose head is not thread_exit's), `Head.cost_free`,
`intr_off_max_4`; `chain_bounded`, `chain_bounded_at`,
`chain_bounded_free` restated without the rounds. The Constants
table (arch/x86_64/INVARIANTS.md) and Guarantees.lean's "Interrupt
latency" row have the expression, the struck hypothesis and the
figures.
The two owed link proofs. The sleep queue's sections: no longer on
a masked chain, and why is above; not owed to the bound any more
(a requeue's trips and scans are still unbounded as a theorem, of
unmasked code). The callout lock's wait: STILL NEEDED and STILL
OWED, not done in this grain. It is a term of CALLOUT_SEG_MAX (at
most n - 1 tenures ahead, the ticket lock's order). Its proof, for
the grain that takes it: over callout.lean's program with
callout_bound.lean's `rk`, a ranking that sums, over the CPUs whose
ticket for the lock is ahead of the waiter's, the section's rank
for the one inside it (`rk`, which `list_other` keeps under other
CPUs' steps) and 6 + CALLOUT_SECTION_MAX for one still spinning
(six steps at most from the owner's reaching its ticket to its
leaving the spin, counted by where it stands in the spin and
whether the owner word it read is stale), the awaited CPU being the
one whose ticket is the owner's; arrivals take tickets behind and
are not in the sum. Then a waiter is served within (n - 1) * (6 +
CALLOUT_SECTION_MAX) awaited steps, and CALLOUT_ENTER_MAX's "five
more to leave the spin" is six by this count.
X12a, what is left (2026-11-15; the grain is closed with these
open, each said where it stands above). (1) Step (iii) whole: the
exchange push in thread_life.lean and life2.lean and their proofs, a
grain of its own; with it chain_bounded's last hypothesis,
`exit_losses`. (2) The callout lock's wait as a theorem, which the
bound still needs (CALLOUT_SEG_MAX's n tenures): the ranking is
written out above, not proved. (3) The kick's count as a theorem,
which no masked stretch needs: true as "twice between two clearings
of the mark", a ranking over sleepq.lean. (4) That callout_cancel's
wait ends, and a count of its rounds: the function is a prim. (5)
The rest of X12, as cut before this grain: the pass's drain in
batches (259 745 of the 309 183 at n = 4) and the callout walk
unmasked between batches (49 284).
For the owner. FUTEX_REQUEUE and a waiter being timed out or
signalled: no difference from the reference kernel that a program
can rely on was found, so step (ii) did not stop; the one visible
change is that such a waiter is never found on the second word by a
later wake, which the reference kernel allows and does not promise
(syscall/ABI.md). And main carried a timing regression from 0108c8f
to 0c3b757: every wait's timeout a scheduling slice late.
The commits: ff75381 (taken); 0108c8f (i), fac2d1f its PLAN lines;
1a4ebf5 (ii); 0c3b757 (i) mended; 3a5cc30 the bound and (iii)'s
simulator.
(X12b, larger model; taken, 2026-11-15, checkpoint 1 landed and the
kernel's drain NOT yet switched, see below; cut 2026-11-15, the
owner's order "the rest of
X12", X12a's "what is left" (5), first half) The pass's drain in
batches: the scheduler's pass takes at most DRAIN_BATCH threads off
its wake list, leaves the rest listed and arranges to be entered
again (need-resched, or the list's own non-empty test at the next
pass), so that a pass is bounded by DRAIN_BATCH and not by
THREADS_MAX. scheduler/whole2*.lean's program and its liveness
(every listed thread is still made runnable, within a number of
passes the theorem names), SCHED_MAX n and PASS_MAX n restated,
INTR_OFF_MAX n at n = 4 before and after. On whole2's simulators
first. DRAIN_BATCH a named constant whose value the grain proposes.
X12b, checkpoint 1, 2026-11-15 (the commits at the end; its gate
whole on a first run: make with no warning and every "matches" line,
the boot test three times and the differential test PASS). NOT
DONE: the kernel's drain is
unchanged. What landed is the batched drain as a program, its
simulators, and its proofs as far as the pass's bound, the tick, the
reschedule interrupt, x86-TSO and the queues' list facts, beside the
second family; the emitted C switches when the rest is ported, and
nothing was measured on a boot because no byte of the kernel moved.
Said first because the grain asked for the change in the kernel: the
proved boundary's program is `whole2.lean`, about sixty modules in
scheduler/, threads/ and arch/x86_64/hal/ are built on its pcs, and
ten new instructions in the drain move every one of them. That was
not a day's in-place edit that could be landed whole, so it is done
as the second family was made beside the first: expand, port,
contract. No sorry, no axiom, no emitted byte changed, no trusted C
touched.
The design. A pass's drain (`wakelist_drain`): rst = xchg(rest, 0);
if none, cur = xchg(head, 0), else cur = rst; at most DRAIN_BATCH
trips of the old loop, counted; xchg(rest, cur); if (cur != 0 ||
rst != 0) wakelist_rearm(). The remainder is a word of the CPU's
block that only its drain reads or writes (`wake_rest`; in the model
a second word of the heads' array, at the CPU's index plus MAX_CPUS,
so a remainder is a wake list like any other to every invariant).
How a later pass comes: `wakelist_rearm`, the reschedule interrupt to
this CPU (smp_send_resched(this_ccb()); trusted, its axiom line owed
at the switch). It is latched while the pass is masked and taken
when the thread switched to unmasks, so the batches are separated by
an unmasked window and the next pass is not a tick away. Not
need-resched: schedule clears it after its drain (loop.lean, which
this grain does not edit). And the call's test is not "a remainder
is left" alone: found on the interrupt's simulator, not on the
program's. A pass that begins with a remainder does not look at its
list, so a thread pushed before it is still listed when it ends, the
push's own request already spent by this pass; with the remainder
run out exactly, nothing would ask again, and the thread would wait
for the tick: true in every model (the model's CPU passes for ever)
and late in the kernel, X12a's kind. So: a remainder left, or a
remainder found. The cost is one pass more per run of remainders.
DRAIN_BATCH, proposed: 16, the owner's to change. A pass's fixed
part at n = 4 is 1 700 steps and a trip 253: sixteen trips are 4 048,
the pass 5 748, a ninth of the head that is now the largest term
(49 307), so a smaller batch buys nothing the bound shows; a larger
one costs 253 a thread. Against it, how long a woken thread waits:
T threads woken onto one CPU are runnable within ceil((T - 1) / 16)
+ ceil(T / 16) passes of it, 128 at the cap of 1 024 (each pass a
switch, a run to the unmask and the interrupt), and a thread woken
alone waits one pass as before. The program's value is 2 and stands
in for it (eight threads to wake; sixteen would never leave a
remainder there), compared by one decide.
On the simulators first. scheduler/whole3_sim.py (whole2_sim.py's
harness on the 249-instruction program): every check of the second
family's held on it (chains, owners, the relation with loop.lean's
program in lockstep, the queues' second links, the ranking with the
trips counted by the batch), and, new: a drain makes at most BATCH
threads runnable, stores a remainder only into an empty word, holds
no chain outside the drain, asks for a pass only with a remainder
left or found, and every listed thread is made runnable within
PASSES_MAX(T, BATCH) = ceil((T - 1) / BATCH) + ceil(T / BATCH)
passes of its list's CPU. Forty runs, a storm of wakes onto one
CPU's list every other run: 5 615 passes, 990 threads made
runnable, 88 passes left a remainder (the longest 6 of 8), a listed
thread runnable within 5 passes of a bound of 8. A run in which no
pass leaves a remainder fails. loop_irq3_sim.py (the tick and the
reschedule interrupt, the drain's own call a clock's start): 850
pushes answered, the slowest in 265 awaited steps, 10 by the drain's
own call; whole3_d_sim.py, loop_tso3_sim.py (x86-TSO: 20 162
flushes) and whole3_rq_sim.py (the requeue beside): every check
held.
Proved (scheduler/, new modules, the second family's untouched).
wakebatch.lean: the wake list's own program with the batched drain,
any number of CPUs; `chains_separate`, `waking_in_flight`,
`drain_pops_head`, `pending_has_linker` as wakelist.lean has them,
with remainders among the lists; `rest_empty` (inside its drain a
CPU's remainder word is empty, so the store that leaves a remainder
overwrites no thread); `Inv.take` (either exchange) and `Inv.leave`.
whole3.lean: the loop with the real bodies and this drain, 249
instructions, `drain_is` (it is wakebatch.lean's statement).
whole3_w.lean: the wake lists' invariant in the loop, `JW`, with
`Lists.leave`, `WC.rz`, `WC.dlt` (a push's destination is a CPU's
list), `JW.takeRestStep`, `JW.leaveStep`. whole3_j.lean: the run
queues' invariant. whole3_r.lean: `rel_reach`, the loop with this
drain refines loop.lean's program (the ten new instructions
stutter), so whole3_thm.lean's conservation theorems
(`context_running`, `owner_unique`, `idle_honest`, ...) hold of it.
whole3_cap.lean: lists, remainders and chains within THREADS_MAX.
whole3_live.lean: `schedule_bounded`, a pass from its entry within
SCHED_MAX n = DRAIN_BATCH * (41 + 53 n) + 428 + 318 n awaited steps,
and `drain_bounded`, DRAIN_MAX n = DRAIN_BATCH * (41 + 53 n) + 11:
THREADS_MAX in neither (whole2_live.lean's: THREADS_MAX * (40 + 53
n) + 419 + 318 n). The ranking counts the drain's trips by the
count, not by the chain. `drain_takes_rest`, `drain_takes`,
`drain_leaves`, `drained`.
The second family's modules over it, each by whole3_renum.py's map
and its compile errors, statements unchanged but for the pcs:
whole3_live_tso.lean and loop_tso3.lean (x86-TSO: the pass's bound
and the refinement with store buffers; the switch's window is pcs 63
to 70), loop_irq3.lean (the tick), root_live3.lean and
root_fair3.lean (the run queues' liveness), whole3_dw, _d, _df, _jf,
_rf, _qa, _qp, _qs, _q (the requeue's and the doubly linked queues'
facts), wakebatch_cap.lean and wakebatch_irq.lean. loop_ipi3.lean is
restated, not ported: the discipline `resched` gains the drain's own
call as a start of the clock (`rearms`, pc 116), and `listed_sent`
says that while a CPU has a thread on its list or as its remainder
its clock is running or it is inside its drain (`covered`, pcs 71 to
116; loop_ipi2's said the clock is running, false here between the
exchange and the call), by a new invariant `KI` with a table of the
writes of the heads (`whead_step`); `listed_enter_bounded` then
needs the CPU outside its drain.
arch/x86_64/hal/intr_off_max_batch.lean: `INTR_OFF_MAX_B n`,
intr_off_max.lean's definition with that pass, `pass_b`,
`chain_bounded_b`, and the figures: INTR_OFF_MAX 4 = 309 183 before
(the pass 259 745), `intr_off_max_b_4` = 55 192 after (the pass
5 754, `pass_max_b_4`). The largest term is then the head, 49 307
(`head_max_4`): sleep_ticks behind four tenures of the callout
lock, X12c's.
Refuted and restated. (1) The brief's liveness, "every listed
thread is made runnable within a number of passes the theorem
names": true on executions with the number above, NOT PROVED. The
second family had no such theorem to restate: its `drain_takes`,
`drained` and `chain_out` said a pass empties what it took, which
is false here by design. Restated as the strongest true statements
of the same form: `drained` (a thread leaves a drainer's chain
RUNNABLE and queued, or as the remainder) with `drain_leaves`. The
theorem owed is a ranking in passes over `JW`'s witness: a thread at
place i of the remainder or the chain waits i / BATCH more passes'
starts; one on the list, the remainder's passes and then at most
ceil(T / BATCH). root_live2 and root_fair2 are of the run queues,
not of the wake lists; their twins are owed with the tick's. (2)
"SCHED_MAX n, DRAIN_MAX n and PASS_MAX n without THREADS_MAX": done
for the third family's program; the kernel's Constants keep the
second family's until the switch, and say so.
Trusted, when the C is switched (none now): `wakelist_rearm` in
wakelist_prims.h; the field `wake_rest` in the CCB's owner-written
part; DRAIN_BATCH in wakelist.h against the model's 2.
What is left, in order. (a) The third family's remaining twins:
whole3_ql, _qt, _qv, _qf (the last list facts). whole2_ql.lean has
a second copy of the pass's ranking, over the requeue's CPUs too,
and its port stops at 37 errors, each the batch's count where the
chain's length was: whole3_live.lean's ranking is the pattern. (b)
wakebatch's x86-TSO modules (wakelist_tso's port failed where the
remainder's exchange meets the buffer's argument and was withdrawn;
wakelist_tso_irq's follows it) and hal/stub_post.lean's twin. (c)
The liveness in passes. (d) The programs built on whole2's text:
threads/life2* and arch/x86_64/hal/fpu_loop*, fpu_defer*, fpu_life*,
masked_ends: in place, at the switch. (e) The switch: wakelist.c
from wakebatch_gen.lean with its "matches" line, the three trusted
lines, intr_off_max.lean's PASS_MAX on whole3_live's, the Constants
and Guarantees.lean's row, the second family deleted. (f) The
measurement on a boot (the sleeper's rounds, a storm of wakes onto
one CPU), which is of the switched kernel and so not made here.
README.md's map has no line for the third family: not this grain's
file to edit.
The commits: de63401 (taken); 21f1ba0 (checkpoint 1).
The gate was run twice, before and after a rebase: no test differed
between a first run and a second.
Since 869151b (X12c's first landing) the head is 1 055 and not
49 307: `head_max_4` and `intr_off_max_b_4` (6 940, not 55 192) were
corrected on main in 1646c07, and the figures above are checkpoint
1's. The pass, 5 754, is then the largest term, so the reason given
for DRAIN_BATCH = 16 no longer holds as written: each thread less in
a batch is 253 steps off INTR_OFF_MAX_B 4, down to the pass's fixed
part (1 706 with the save). The owner's to weigh against the passes
a woken thread waits.
(X12c, larger model; taken, 2026-11-15; done the same day; the same
order, second half;
after X12b, or beside it when a larger-model slot is free) The
callout list's walk
unmasked between batches: callout_run_due and callout_set's walk do
a fixed number of links masked and under the lock, then release,
unmask and come back; CALLOUT_SECTION_MAX without CALLOUTS_MAX.
time/callout*.lean again (152 instructions since X12a's mend). The
callout lock's wait (X12a's "what is left" (2)) is proved after it,
of the program it leaves.
X12c, DONE, 2026-11-15. What was chosen: the structure with no walk, not
the resumed walk. A CPU's callout list is doubly linked (struct
callout's `prev`) and in no order; callout_set links at the head;
callout_cancel unlinks through the back link; only the timer thread's
pass (callout_run_due) walks, at most CALLOUT_BATCH callouts a masked
section, and it keeps its place in a word of the list's (`cscan`, the
glue's callout_scan[]) that a cancel moves on, under the lock, when it
unlinks the callout the cursor is at. Why: a set or a cancel that
released in mid-walk would come back to a list any CPU had changed, and
there are as many such walkers as callers, so nobody can keep their
places right; the pass is one walker a list, so the lock's holders can.
And sleep_ticks calls callout_set already masked: a batched walk there
would have released the lock and not unmasked. CALLOUT_BATCH = 16 is
proposed (time/callout.h and callout_bound.lean's `batch_is`), the
owner's to change: each callout less is 13 steps off a section.
What changed in the kernel's behaviour. (1) The list is not sorted, so
the tick's stub cannot read the head's deadline: a word a list (`cmin`,
callout_min[], CALLOUT_NEVER when nothing is known armed) is lowered by
a set before it links, reset when a pass starts, lowered at each callout
the pass leaves, and read again under the lock before the pass ends;
callout_due reads only it. The hint may be stale and low (after a
cancel): the cost is one pass that finds nothing due. It is never high
for a listed callout (`hint_low`). (2) A pass over more than
CALLOUT_BATCH callouts is several sections with interrupts on between
them; a callout armed behind the cursor in that pass is met by the next
one, which the hint has already asked for. (3) Due callouts run in list
order (newest armed first), not deadline order: no caller relied on the
order (sleep_ticks' wakes, the scheduler's). (4) set and cancel are 25
steps at most whatever the list holds.
On the simulator first (time/callout_sim.py, all interleavings of small
configurations and random long runs; `nowait` and `nofix` are the two
mutants it must refuse, and does): a due callout is run by the pass that
is running when it falls due or by the next one (two passes; one if it
was listed before the pass's first section); an armed callout is found
by its cancel; nothing is run twice or after its cancel returned; the
wait's ranking falls at every step (493 539 steps under a wait, largest
rank 512).
Proved, time/callout*.lean under X12a's module names (172 instructions;
no sorry, no axiom beyond the three of Lean's). X12a's (i), kept as
stated: `inv_step`, `inv_reach`, `fn_due`, `fn_alone`, `armed_listed`,
`cancel_sync`, `cancel_round`, `set_fresh`, `set_unarmed`,
`lock_exclusive`, `callout_tso` and each one's _tso form. Restated, the
difference said: `listed` no longer says the list is in deadline order
(it is not; what replaces it for the stub is `hint_low`: the hint is at
most every listed callout's deadline outside the windows where a set or
the pass is about to lower it); `run_named` is from the pass's exchange
on (pc past 61), the pop being in two halves now. New: `cancel_found`
(an armed callout is on its CPU's list at the cancel's test, so the
unlink is of a listed node), `back_links` (every listed callout's prev
is its predecessor), `cursor_listed` (between sections the cursor is nil
or listed: a cancel never leaves it on a freed callout), `run_due_clean`
and its _tso (a callout the pass calls is off the list and disarmed
before the call). Bounds, callout_bound.lean: `set_bounded` (25),
`cancel_bounded` (25), `run_bounded` and `rk_le_section`:
CALLOUT_SECTION_MAX = 39 + 13 * CALLOUT_BATCH, no CALLOUTS_MAX in it.
The lock's wait, callout_wait.lean (new; X12a's ranking, corrected: the
rank of a CPU ahead is its own section's rank plus the six steps of its
spin's end, and the pass's sections are separate tenures, each with a
fresh ticket, so a waiter is passed by nobody): `wait_ranked`,
`lock_wait_bounded` (a CPU holding a ticket is in its section within
CALLOUT_WAIT_MAX n = 6 + (n - 1) * (6 + CALLOUT_SECTION_MAX) steps of
the CPUs served before it), `wait_and_section`. In intr_off_max.lean:
`callout_wait`, `callout_seg_eq` (CALLOUT_SEG_MAX n is the way to the
ticket, the wait and the section, exactly), so "n tenures" is proved.
Guarantees.lean: `callout_lock_wait_bounded`, and the row "No longer
owed (X12c)".
Trusted, each with its line in arch/x86_64/INVARIANTS.md or
time/INVARIANTS.md: the glue's storage for callout_scan[] and
callout_min[] and that callout_due's unlocked read of the hint is the
model's read; that callout.h's CALLOUT_BATCH and CALLOUT_NEVER are the
Lean numerals; CALLOUT_ENTER_MAX = 4 (the mask, the CPU,
preempt_disable, the ticket: read, as it was at 11 when it counted the
spin too).
The figures, in model steps. CALLOUT_SECTION_MAX: 22 + 6 * CALLOUTS_MAX
before, 39 + 13 * CALLOUT_BATCH = 247 after. CALLOUT_SEG_MAX 4: 1 016.
STUB_TICK_MAX: 46, now 43. INTR_OFF_MAX 4: 309 183 before (the head 49
307); 260 931 at the first landing (the head 1 055); 260 915 now
(`intr_off_max_4`; the head 1 039, the pass 259 745, the tail 131). The
pass is X12b's.
On a boot (16 boots of each kernel, alternating, 5 s each). The
sleeper's rounds at exactly 50 ticks: 123 of 143 before, 128 of 144
after; the late ones 51 to 55 in both, and one each of 70 and 80 before.
With the callout's function instrumented for 303 rounds (the instrument
since removed) it ran 0 ticks late but twice, at 1: a late round is the
thread's run after its wake, not the callout. Many due on one tick: 64
callouts armed for the same tick (start.c's kthread_burst), both kernels
ran all 64 on that tick, the last 0 ticks late; first to last about 50
us before and 56 to 64 us after (the host's clock, four sections and
three unmasks where there was one section). The boot test has the line
"a burst of callouts mostly on time": it counts bursts whose last
callout ran on its tick, a rate, not a duration. What X12a met (true in
the model, late in the kernel) was looked for and not found.
Outside the edit list, each forced by the build and no more:
arch/x86_64/hal/timer_stub.lean (the stub reads the hint: one call's
name and STUB_TICK_MAX), README.md (two phrases that said "sorted"), and
X12b's intr_off_max_batch.lean at the second landing (two numerals and
their comment: `head_max_4` 1 039, `intr_off_max_b_4` 6 924, since
CALLOUT_SEG_MAX is 16 less; X12b's paragraph above still says 1 055 and
6 940).
What is left. (1) That a pass ends, in how many sections, and "within
two passes" are the simulator's, not theorems: the family proves safety
and each section's bound. (2) "Exactly once" is `fn_alone` and
`run_due_clean`, not a count over a trace. (3) The cancel's wait for a
running function (`cancel_round`) has no bound: it is the function's.
(4) A stale low hint costs an empty pass; a cancel could recompute it at
a walk's price, which is what this grain removed. (5) time/ccb.h's
comment still says "by deadline": not this grain's file. (6)
CALLOUT_BATCH's value, the owner's.
The gate, at each landing: `make` (every "matches" line, no warning),
the boot test three times, the diff test; again after each rebase. No
test differed between a first run and a second. The commits: ccb74ca
(taken); 869151b (first landing); 773c8e0 (second landing).
(X12d, larger model; X12a's "what is left" (1); not started) Step
(iii) whole: thread_exit's exchange push in thread_life.lean and
life2.lean and their families, about twenty-five modules; with it
chain_bounded's last hypothesis.
(X12f, smaller model; X12a's "what is left" (3); the owner's ruling
on the kick, "a theorem"; taken, 2026-11-15) scheduler/sleepq_kick.lean, a new module,
proofs only: a kick goes round at most twice between two clearings
of its thread's mark, by the ranking written in
scheduler/INVARIANTS.md, "The kick's rounds", over sleepq.lean's 350
instructions as X12a (ii) left them; sleepq_kick_sim.py is the
check.
DONE, 2026-11-15 (42885c0; its gate whole: make, boot, diff, PASS).
Proved (scheduler/sleepq_kick.lean, any number of
CPUs up to NTH, sequential consistency): `kick_rounds`: from a
state reachable from the initial one with a CPU `K` at its kick's
compare-and-swap (pc 310, thread `kt`), along any run whatever,
`rounds K kt` (K's steps at pc 347, the read that begins a round,
as a kick for `kt`, counted until the first clearing of `kt`'s mark,
pc 14 by `kt`'s CPU) is at most KICK_ROUNDS_MAX = 2. Assumes
nothing beyond the family (`inv_reach`). What differs from the grain:
"between two clearings" is false (sleepq_kick_sim.py, schedule D:
after a clearing the mark is 0, requeues move the thread freely,
and a kick in flight goes round once a move, five of five); the
count is from the compare-and-swap to the first clearing after it.
The ranking is INVARIANTS.md's, unchanged: `mu` = `chg` (the
changes left to the index) + `stale`; `mu_step` (no step raises it
while the mark is set but the clearing; a round lowers it),
`mark_step`, `chg_le` (at most 2 in every reachable state), checked
first on the simulator at every step (B and C: 2, 1, 0). The step is
a table (`k_tbl`) with ten pcs by name; about 10 s alone.
The timeout's corollary, `timeout_kick_rounds`: every round of the
kick to its return, at most 2, under a named hypothesis,
`CancelSync` (no clearing of the thread's mark while the kick is in
flight), which is what time/callout_thm.lean's cancel_sync gives the
kernel and this program cannot (its arm and cancel are prims); the
two programs are not joined. Left: the x86-TSO form of the count
(sleepq_tso.lean carries the invariant, not this run's count), and
the join with cancel_sync, if ever wanted.
(c24, smaller model; the owner's ruling (5); taken,
2026-11-15; done, 2026-11-15: 75f82ee, c441ce2) poll and ppoll take as
many pollfds as RLIMIT_NOFILE where POLL_MAX_FDS is 64 and the
scratch area 512 bytes; EINVAL above the limit as the reference
kernel answers; a failing line of the differential test first.
LANDED. The judge: user/t_poll.c's four "t: many" lines, poll and
ppoll over 65, 1024 and 1025 pollfds (all the pipe's read end with a
byte waiting but every seventh skipped, -1, and one not open; the
last one's revents printed) and over 600 whose 257th on lie in an
unmapped page. The reference kernel: 56 and 878 counted, EINVAL at
1025, EFAULT across the page; this kernel before the change: EINVAL
at all four. POLL_MAX_FDS is now 1024 (syscall/syscall.h, asserted
equal to FD_MAX in files/calls.c).
Where the pollfds are kept: in the caller's memory, read a pollfd at
a time. Chosen over a frame per call because 1024 pollfds are 8 KiB,
two frames, so a stage would be a run or two frames with an index
over them, an ENOMEM path Linux does not have, and a free to prove
on every path; read in place there is nothing taken, so nothing to
free on any path (said, not a theorem: the scan's text calls no
allocator, `calls_eq`). The cost is a copy in and a copy out a
pollfd a scan, and three things a program can see, in syscall/
ABI.md: revents of the pollfds before a faulting one are written,
an array that reads and does not write is EFAULT at the first scan
where Linux waits first, and a change to a pollfd during the wait is
seen at the next scan.
files/pollscan.lean -> pollscan.c (poll_scan_user(p, nfds)): the
scan, 29 instructions, emitted and checked; files/calls.c's
poll_core calls it once a scan, poll_one (trusted, calls.c) examines
the pollfd the copy in left in the scratch area. syscall/
dispatch.lean: poll's and ppoll's arms check `a1 <= POLL_MAX_FDS`
and `[p, p + 8 a1)` in the user half and hand both to sys_poll and
sys_ppoll, the four scratch copies gone; 1023 instructions to 1003,
renumbered by regen_proof.py with the old-to-new pc map taken from
the two listings; sitePollIn/Out and sitePpIn/Out became sitePoll
and sitePpoll, seventy-six sites seventy-four. ppoll's time left is
now written after a fault on a pollfd too, as Linux's.
PROVED (no sorry, no axiom, no warning): pollscan.lean's
copy_in_within and copy_out_within (at either copy `q = p + 8 i`
with `i < nfds`), passes_bounded (at most nfds passes, so nfds
examinations and 2 nfds copies a scan), ready_bounded (the count is
at most nfds), result_is (EFAULT or the count), scan_tso;
dispatch.lean's sites_checked with the clause at sitePoll and
sitePpoll (`a1 <= 1024`, `n = 8 a1`, `p + n <= USER_TOP`);
dispatch_copy.lean's poll_range, poll_in_stays and poll_out_stays;
ucopy_sites.lean's scan_copy_in and scan_copy_out (dispatcher's
check, the scan's copy, the scratch body, the HAL's machine) with
scanRows in rows_cover. Every theorem of poll's before stands but
the four scratch sites' rows, which are of copies no longer made;
their content is carried by the six new theorems.
Bounds: no lock section and no wait grows with the count (a pass
holds no lock across pollfds; poll_one's get, poll and put are each
their own section). A scan's length does: at most nfds passes, a
theorem.
TRUSTED (files/INVARIANTS.md, Readiness; syscall/INVARIANTS.md):
poll_one's contract, and that sys_poll, sys_ppoll and poll_core hand
the dispatcher's p and a1 to every scan unchanged.
GATE: make (no warning, 63 "matches" lines), test/boot PASS,
test/diff: the first run failed on sh alone, this kernel's log
having "panic: space_destroy: a cpu has root 7d2c000 loaded" and
its lines ending before "t: missing 1 1", "t: dev xxxxx 0" and
"t: done"; sh alone three times and the whole run again passed.
A space destroyed while a CPU still has its root loaded is vm's,
not poll's (t_poll agreed in every run); owed to whoever holds
vm/space.c.
LEFT: nothing of the grain. Not done, as before c24: ppoll with
nfds above the limit writes no time left (Linux's does, unless the
timeout was zero).
(v6a, smaller model; the owner's ruling (2); taken, 2026-11-15; done
the same day, 797a17c) The slot arena as a
module of its own, not yet wired: a fixed stretch cut into equal
slots, the free slots on a list through an index array, by
imitation of threads/thread_alloc.lean's cache; alloc a pop, free a
push; emitted; proved a slot is out at most once, a free is of a
slot that is out, the section bounded by a constant that does not
grow with the slots; a boot selftest. The stacks' and the tables'
callers, and the record pool's size back down, are the next grain.
DONE, 2026-11-15, at 797a17c (one commit: the module, its C, the
selftest, the lock class, the documents). The gate was whole on its
tree before the rebase over X12a (i): make from no .olean of the new
modules, no warning and every "matches" line (slot_arena.c matches
slot_arena.lean among them), the boot test PASS, test/diff PASS on
its first run (t_region 6 lines agree, sh 27); make
lockorder-selftest 1 to 6 PASS. That rebase brought C under
time/: the new modules by name, make NOCHECK=1, the boot test and
test/diff again, PASS; then f4a's documents, nothing run.
What landed. vm/slot_arena.lean (the program), _inv (the list's
`Stable`, the two sections as runs), _step (the invariant, the step
theorem and the theorems), _tso (x86-TSO by drf_tso), _gen (the
printer of vm/slot_arena.c: slot_arena_alloc, slot_arena_free,
slot_arena_va); vm/slot_arena_sim.py, run before the proof (30 runs
of 60000 steps, two mutants of the pop caught). Trusted, with axiom
lines in arch/x86_64/INVARIANTS.md: vm/slot_arena_table.c
(slot_arena_init: the instance's fields, the fill, the list of
instances) and vm/slot_arena_prims.h (the bad path, a panic).
The instance (base, slot size, count) is the program's parameter,
printed a->base, a->size, a->count, so every theorem is of every
instance and the count is not a number the proofs read. A slot is
1 to the count, SLOT_NONE 0, at base + (slot - 1) * size; the list
is a->head through a->next[], a->in[i] its mark; alloc a pop, free
a push. Proved, from zeroed memory, any number of CPUs, the fill
giving each slot once (a ghost, as the thread cache's `born`):
`slot_once` (a slot is out in at most one hand), `held_slot`,
`arena_ok` (the list has no repeats, holds slots of the arena,
a->in[i] is 1 exactly for the slots on it, no slot out is on it, a
slot given and off it is out: the list is exactly the slots not
out), `bad_dead` (no CPU reaches slot_arena_bad_free: every free in
the program is of a slot that is out; in the C a free of a slot on
the list or of a number that is not a slot panics, the list
untouched), `lock_exclusive`, `section_bounded` (SLOTARENA_MAX = 10
model steps, the release included, whatever the count: the free's
nine, the alloc's six, no loop), `va_slot` and `va_apart` (a
holder's stretch is inside the arena's and two holders' do not
meet); the same under x86-TSO (`arena_tso` and the rest). No sorry,
no axiom: `#print axioms` shows propext, Classical.choice and
Quot.sound. Not proved: that a free's slot is its caller's and not
another holder's (the arena knows a slot is out, not whose); the
setup and the fill, trusted.
The boot selftest (arch/x86_64/boot/start.c, arena_selftest, from
kthread_vmtest after the region's): eight slots of two pages over a
run of the area; every slot taken at its address, then none; freed
in another order (7, 0, 6, 1, 5, 2, 4, 3); taken again, last freed
first, then none; freed and the run given back. A failure panics,
which fails the boot test; the "vm: slot arena selftest ok" line is
not grepped by test/boot/run.sh (not this grain's file).
Outside the grain's list, the smallest edits, of added lines: the
root Makefile (the two objects and the emitted file's gen-vm line),
concurrency/LOCKORDER and concurrency/lockorder.c (class slotarena,
vm 3, a leaf; an arena's lock is classed by slot_arena_owns_lock,
or every boot panicked "a core lock ... in no class"), and the
trusted-code entries of arch/x86_64/INVARIANTS.md (the arena's and
lockorder.c's line, which now reads the list of arenas), which
CLAUDE.md asks for beside the Constants line.
What the next grain needs (the wiring, cut when this lands). Two
instances, made at boot by slot_arena_init over a stretch each
taken by one kva_alloc from the region allocator after
kva_region_init and before kstack_init, never freed: the stacks',
THREADS_MAX + KSTACK_BOOT = 1064 slots of KSTACK_PAGES + 1 = 5 pages
(the lowest left unmapped, the guard; 5320 pages, 20.8 MB), and the
tables', THREADS_MAX + 1 = 1025 slots of FDT_PAGES = 3 pages (3075
pages, 12 MB); their next[] and in[] static, (count + 1) words each,
33 KB in all. The counts are the callers' reading in vm/INVARIANTS.md,
"The runs out at once"; an empty arena answers SLOT_NONE, which the
callers already take as no memory. A caller keeps its slot to free
it (kstack.c and fd_alloc.c free by address today: the slot is
(va - base) / size + 1, or a field). The two lock classes nest
already: slotarena is vm 3, so kstack (vm 2) and kva (vm 0) may
take it under theirs. After it the region allocator holds the two
stretches and KVA_RUNS_BOOT others: KVA_RUNS_MAX = KVA_RUNS_BOOT +
2, the pool KVA_EXTENTS = 11, and KVAREGION_MAX = 30 + 7 * 11 = 107
model steps where it is 14716 (arch/x86_64/INVARIANTS.md,
CORE_MAX); vm/kva_region*.lean at the new size are that grain's, as
are kva_region_pool.lean's n <= KVA_EXTENTS and the callers' lines.
(v7, smaller model; cut 2026-11-15 on c24's gate; taken,
2026-11-15) A kernel panic
seen once: test/diff's sh, "panic: space_destroy: a cpu has root
7d2c000 loaded" (vm/space_prims.h's check; c24's GATE paragraph has
the run). A space was destroyed while a CPU's record still named
its root. Reproduce it (sh alone in a loop, counted; then with the
CPUs loaded), find the schedule from the kernel's own log, and say
which of these it is: a caller that destroys before every CPU has
left the space (proc's exit and reap, the last thread's switch
away), a CPU's record of its root stale but harmless (the check too
strict), or a hole in what vm/space.lean and tlb.lean's `destroy`
assume of the callers (an axiom line that is false). The mend where
it is small and in trusted C with its axiom line corrected; where
it changes a proved program, the statement that was missing and the
grain cut. Also whether c22's note of 2026-11-15 (search "kernel's
own panic message printed inside it", t_cow) was this panic.
DONE, 2026-11-15, bb95c48 (this record and HACKING; no code): the
mend made, tested and not landed (below).
The counts: test/diff's sh alone on this kernel (2da08bc),
100 runs, no panic (two ran out of time on a loaded host). With the
window widened (a scratch spin after the root's load in
space_switch, with per-CPU words and printk in the panic's path)
the panic came 3 times in 78 runs at 2da08bc; the spin alone,
without the words, 0 in 50 here and 0 in 40 at each of two older
commits, so the timing the words add matters too. Twelve logs
kept (scratch, not committed), each "panic: space_destroy: a cpu
has root R loaded" and each the same schedule.
The schedule, in the kernel's own functions. CPU B had last run a
child process in ring 3, so ccb[B].space is the child's space S
and B's bit is in S->cpus. Then:
  B: the parent shell's thread, in a system call, copies out
     (uaccess_copy_out, uaccess_enter: preemption off, interrupts
     on); ccb.space is S, not its own P, so space_switch(P): the
     bit into kernel_cpus and P->cpus, ccb.space = P, CR3 = P's
     root.
  A: the child's last thread, proc_thread_exit (last): space_put(S),
     the count to zero, space_evict(S): xcall(XCALL_SPACE_LEAVE, S,
     S->cpus), which names B.
  B: the IPI is taken there, after the CR3 write and before the
     switch's AND out of S->cpus. xcall_run: ccb[B].space is P, not
     S, so nothing; B acknowledges.
  A: the call returns; space_destroy(S), space_destroy_check reads
     S->cpus with B's bit and panics.
  B: its switch's AND, after the handler returns (the logs' "mask
     now 0").
In the logs A and B were any two of the four CPUs; the
destroyer's put was from proc_thread_exit every time, the
interrupted switch from uaccess_copy_out every time (ten logs name
both; two earlier ones the switch only), the handler's record "at
phase 3" (load done, AND not) and on the CPU whose bit the check
read. Not exec's put of its old space (wait and reap put none);
not X12a's changes (time/callout*, scheduler/sleepq*,
thread_exit's push): nothing of them is in the schedule.
Which: (c). tlb.lean's `destroy` asks `∀ c, ¬ st.cpuset S c`, and
space.lean proves space_destroy_check's panic dead for a space
destroyed by its last user (destroy_step; destroy_clean_c after
it); in the model the switch's three ghost stores are one step, so
B's leave is at its load and the model's set was empty: the proof
is of the model and right. What did not hold was the trusted line
that ties the C's mask to the model's set, arch/x86_64/
INVARIANTS.md, hal/mmu.c: "space_switch's locked OR into S->cpus
before the root load and locked AND out of the previous space's
mask after it keep the masks equal to vm/space.lean's ghost sets
(a CPU is in S's mask iff it has loaded S or is joining it)", and
with it vm/space.c's "space_evict(S) ... so S's set is empty when
the call returns". Between B's load and its AND the mask had B and
the set did not, and nothing kept the cross-call's acknowledgement
out of that stretch, since uaccess_enter calls the switch with
interrupts on. B's bit was stale and harmless to the TLB (B held
no pair of S after its load), so (b) in effect, but the check is
not too strict: it is the proof's precondition read off the mask,
and the mend makes the line true instead of weakening the check.
New? Not new. The same widened build panicked with the same
schedule at eaf6522 (before 0108c8f, the callout's) 4 times in
60 runs, at 845d2cb (before 1a4ebf5, the requeue's) 2 in 60, and
at 9715814 (2026-11-14) 3 in 150 (none in the first 60).
hal/mmu.c, hal/user.c and xcall_handlers.c are unchanged since
8e50e25 (2026-11-13). Unwidened, the rate is too low to tell
commits apart (0 in 100 at 2da08bc; c24's gate, one in five).
The mend, made and not landed. In hal/mmu.c, space_switch read
ccb.space, wrote it, loaded the root and cleared the old bit with
interrupts masked (intr_disable, intr_set; the joins before the
mask, the previous space read inside it), with the axiom lines
corrected and the new masked stretch carried by SHORT_MAX. The same
widened build on that tree: 0 panics in 300 runs (12 in 348 before
it at the four commits, a panic in 29 runs on average; ten times
is 290); unwidened, 0 in 150; the gate whole on it passed (make
with no warning and 66 "matches" lines, test/boot, test/diff).
At the push, main had v7b's 2a61181, the same mend landed from the
other end (its mask over the whole switch, the joins too; a proof
module, vm/space_evict.lean; t_evict), and ecf13a3, the owner's
"Loop me in before landing its fix". So v7's mend was not pushed:
it would be a second landing of the fix the owner has yet to see,
and 2a61181 already covers it (its mask is a superset of v7's).
v7's loop is evidence for that mend's substance, not for its own
text: the 300 runs were of v7's variant, not of 2a61181's.
Also: c22's note was not this panic. By its own words the line was
the reference kernel's (Linux's) own panic message, printed inside
a t_cow line on the Linux side of the comparison, not this
kernel's.
(v7b, larger model; the owner, 2026-11-15, 20:15 UTC: "we need to
consider it an active area of investigation"; taken, 2026-11-15;
done the same day, 2a61181) The
same panic, from
the other end, beside v7's loop (v7 has 75 runs of sh with no
panic as this is cut). By reading: every caller of space_destroy,
and for each the argument that no CPU's record names the space's
root when it is called: which statement gives it (vm/tlb.lean's
`destroy`, vm/space.lean's test program, an axiom line of the
trusted callers in proc/), and where the argument is only a
caller's promise, whether the C keeps it on every interleaving with
the switch's load and unload of a root, an exit on another CPU, an
exec's change of space, a reaper's free. The schedule written out;
then forced in a scratch build (a delay at the window, never
committed) so that the panic comes on demand; then the mend with
its statement, in the proved program if that is where the promise
belongs, and v7's loop as its judge. Whether today's changes made
it likelier (c24's tree had X12a (i) before its mend, every timeout
a slice late) or only met it.
DONE (v7b), 2026-11-15. The schedule is found by reading, forced on
demand, and mended in trusted C with its axiom lines corrected and
the protocol's statement proved of a model; the proof over the
emitted program is cut as v7c, below.
THE CALLERS of space_destroy. There are four: vm/space.c's
space_put and three boot exercises. wait4 and the reaper free the
group's record and the thread's and call nothing of a space;
thread_exit likewise. When a CPU's record of its root changes: only
inside space_switch (the lazy load on a return to ring 3 and around
a copy, hal/user.c; the handler below), never at a context switch,
never while idle: an idle CPU and one running kernel threads keep
the last user root and stay in its mask until evicted.
(1) space_put's last put: space_evict(S), then space_destroy(S).
    The argument that no CPU's record names S: no theorem. An axiom
    line (arch/x86_64/INVARIANTS.md, "vm/space.c"), as it stood:
    "space_evict(S) is XCALL_SPACE_LEAVE to S's mask: every CPU
    whose ccb.space is S loads the kernel space (join and load), so
    S's set is empty when the call returns, provided no thread
    attached to S returns to ring 3 again". FALSE: see the
    schedule. vm/space.lean's `destroy_step` (the check's path
    dead) is of a test program whose CPU destroys a space "no
    other CPU ever loads or joins"; it says nothing of this caller.
    Its callers, and the proviso (no switch to S once the eviction
    is called) in each:
    (1a) proc/proc.c, proc_thread_exit, the last thread out, the
         group's space (taken out of p under proc_lock). The other
         threads left the tree before it; a leaver's one copy
         (clear_child_tid) is before its leave, and after the leave
         it wakes a channel and calls thread_exit: no copy, no
         return to ring 3. Its CPU keeps S's root until the
         handler. A fatal signal's exit of a group and a group exit
         are this path, thread by thread (kick_threads, then each
         through proc_return_to_user). Kept on every interleaving
         read, on reading alone: the caller's own t->space still
         names S after the put, and nothing checks that it makes no
         copy after (it closes the descriptors and wakes the
         parent).
    (1b) proc/exec.c, exec_into, the old space. The siblings have
         left the tree (proc_exec_sole_thread waits for nthreads ==
         1; a sibling between its leave and its switch away is as
         in (1a)); the caller's t->space is the new space before the
         put. Kept.
    (1c) exec_into's two failures, the new space; do_clone's two
         failures, a forked space (or a shared one, never the last
         reference: the parent's group holds one). Never loaded:
         the mask is zero from space_create. Kept.
(2) boot/start.c, space_selftest and the user-half selftest: the
    CPU switches to S and back under preempt_disable and destroys
    it. This is space.lean's test program exactly (`destroy_step`:
    the CPU has the kernel space loaded, is not joining, and no
    other CPU ever loaded S). Kept; the C's switch back was not one
    step to an interrupt, which did not matter with no eviction of
    S in flight.
(3) boot/start.c, ring3_selftest: space_evict(S) and
    space_destroy(S) after both ring-3 threads are counted out
    (user_exited, user_killed, each counted before thread_exit).
    The same axiom line as (1); kernel threads have no space and
    switch nowhere, so the window was not reachable at boot.
THE SCHEDULE. Kind (c), a model's assumption the C does not meet;
the check is right and not too strict. CPU B has S's root loaded
lazily (a thread of S ran there and blocked, moved or exited) and
runs thread u of another group inside a system call; u copies to or
from user memory: uaccess_enter (preemption off, interrupts ON),
`ccb.space != u->space`, space_switch(U): the locked OR into U's
mask, `c->space = U`, write_cr3, and last the locked AND out of S's
mask. CPU A: the last thread of S in proc_thread_exit (or exec_into)
calls space_put(S), the count goes to zero, space_evict(S) reads
S->cpus, B's bit set, and xcall sends B the cross-call. B takes the
interrupt after `c->space = U` and before the AND (under QEMU the
root load ends a translation block, which is where a pending
interrupt is taken): xcall_run's XCALL_SPACE_LEAVE finds ccb.space
is U, not S, does nothing and acknowledges. xcall returns on A;
space_destroy takes the lock and space_destroy_check reads B's bit
still in S->cpus: "panic: space_destroy: a cpu has root ... loaded".
Taken before the root load, S's root is in fact still B's CR3 at the
acknowledgement. The same window one instruction earlier (after the
OR, before `c->space = U`) does not panic and is worse: the handler
finds S and leaves for B, the check passes, A frees the object, and
B's interrupted switch then ANDs its bit out of the freed struct
space (one bit cleared in whatever the slab gave that address to).
The initiator's own handler (xcall_run_self, preemption off only)
has the same windows against another CPU's eviction.
The statement that stops short: vm/tlb.lean's `load` loads the root
and leaves the old set in ONE step, and space.lean matches
space_switch to `join` and `load` by three ghost stores, so no
proved program has a state between the record and the leave; and no
model has the eviction at all (space.lean's test destroys only a
space its own CPU alone loaded). The line that was false is (1)'s.
FORCED (scratch, not committed). In space_switch, after write_cr3:
    if (old != 0 && old != S && old != &kernel_space
        && intr_enabled())
        for (volatile uint64_t i = 0; i < 20000; i++)
            __builtin_ia32_pause();
test/diff's sh on that kernel: the panic in one run of three. A
user program for it, user/t_evict.c (landed, in the initramfs, not
in test/diff's default list): children of two threads, so that two
CPUs have the dying space's root, beside threads woken inside reads
and waits. On the forced kernel: the panic in six runs of eight,
then in 16 of 20 (each run 14 seconds, about 300 exits). On an
unchanged kernel it is not a test: eight runs, no panic (about one
eviction in twenty is over two CPUs, and the window is a few
instructions).
THE MEND (trusted C). arch/x86_64/hal/mmu.c: space_switch masks
interrupts from its read of ccb.space to the leave (intr_disable,
intr_set). The stretch is two locked instructions, a store and a
root load, as it already was on the return to ring 3 (masked by its
caller), so no bound changes: INTR_OFF_MAX already covered it.
The judge: the forced kernel with the mend (the delay kept, inside
the mask), 20 runs beside the 20 above, no panic, 171 evictions
over two CPUs counted through the widened stretch; test/diff's sh
on it, no panic. v7's loop has no rate yet (nothing under v7 as
this is written).
Its statement, proved of the protocol (new, proof-only,
vm/space_evict.lean; axioms propext and Quot.sound): the switch's
four instructions, the eviction's read of the mask, a member's
handler and acknowledgement, the return. `evicted`: with the switch
masked (a handler runs only on a CPU outside a switch), from any
state where the masks agree with the records, once the eviction of
S has returned no CPU is in S's mask, has S in CR3 or in ccb.space,
or is in a switch to or from S, so nothing writes S's mask again.
`unmasked_refuted`: without the mask, two CPUs and five steps reach
a returned eviction with a CPU in S's mask and S its CR3 (the
panic). `unmasked_owes`: the earlier window, the mask empty at the
return and a switch still owing S's mask its AND (the write after
the free). The refuted line and the true one differ by the mask
and by the proviso's words: "no space_switch(S) is running or
begins once space_evict(S) is called" where it said "no thread
attached to S returns to ring 3 again" (a copy switches too).
LANDED BEFORE THE OWNER'S WORD REACHED THIS SESSION. The owner's
"Loop me in before landing its fix" (20:26 UTC, relayed by the
coordinating session) was queued for this session and read only at
22:19 UTC, after 2a61181 was pushed. The mend is therefore on main
unreviewed by the owner. It is one commit; `git revert 2a61181`
takes out the mend, the lines, the module and t_evict together and
leaves this paragraph. Nothing is reverted here: that is the
owner's to say.
ALTERNATIVES weighed. (a) Mask in the two callers that hold only
preemption off (uaccess_enter, the cross-call's own-CPU handler):
the same effect today, and the next caller under preemption off
reopens it; the switch's own mask makes it a property of the one
function. (b) The AND out of the old mask before the store of
ccb.space: the CPU is then out of S's mask with S's root still in
CR3, and a shootdown of S misses it: unsound for the TLB proof's
sets. (c) The handler deciding by the mask's bit instead of
ccb.space: it then leaves inside the interrupted switch, which
goes on with its stale `old` and ANDs a freed space: the second
window, kept. (d) space_put reading the mask again and evicting
until it is empty: closes the panic and not the second window, and
a loop with no bound. (e) The check weakened: it is right. The
cost of the mend as landed: one masked stretch of two locked
instructions, a store and a root load per switch, no new term in
INTR_OFF_MAX (the return to ring 3 already ran it masked), and a
flag save and restore on each lazy load.
TRUSTED, the lines corrected (arch/x86_64/INVARIANTS.md, hal/mmu.c
and "vm/space.c"; vm/INVARIANTS.md, Relies and "Address spaces";
hal/mmu.h): that space_switch, space_evict and the handler are the
model's steps (none is emitted); the cross-call's protocol as
xcall2.lean has it; the callers' proviso, (1a) to (1c) above, kept
by reading.
TODAY'S CHANGES only met it. Every piece of the schedule (the lazy
root, uaccess_enter's switch with interrupts on, the eviction's
handler reading ccb.space) is older than 2026-11-12, the oldest
commit this clone reaches. Of the files on it, hal/mmu.c,
hal/user.c, vm/space.c, xcall.c, xcall_handlers.c and exec.c did
not change on 2026-11-15; proc.c did (fb63c42, the cap on threads:
do_clone takes the thread first) and sched.c did (dbc22b7, f455eb8,
fb63c42: the lending lock, thread_create_try, the cap), neither in
a line that loads a root, copies or evicts. X12a (i) is not on it:
no timeout and no wait is part of the schedule. Whether today's
scheduling (where a woken thread runs; a thread spinning on the
timer's CPU) made two-CPU masks commoner was not measured: the rate
is v7's to say.
GATE: make (no warning, 65 "matches" lines, no emitted C changed),
test/boot three times PASS, test/diff three times PASS, t_evict
PASS; the first make of this session ended in a link error, a pull
having changed the tree under it, and was run again whole on the
tree as landed. After the rebase onto twenty-one commits (C on
both sides): lake build vm.space_evict, make NOCHECK=1, test/boot
PASS, test/diff PASS (sixteen programs, no panic).
LEFT. (i) v7c, below. (ii) The exit's own thread keeps t->space
naming the freed space after its put; nothing checks that it copies
nothing after (proc/proc.c; clearing t->space at the put would turn
a later copy into uaccess_enter's "no space" case). (iii) README's
tree does not list vm/space_evict.lean or user/t_evict.c (not this
grain's file). (iv) c22's t_cow note is v7's question; not read
here. The root Makefile's USER_PROGS gained t_evict.elf, one word,
outside the grain's list: the initramfs is built from it.
Commits: 2a61181 (the mend, the lines, vm/space_evict.lean, t_evict).
(v7c, cut 2026-11-15 by v7b; not taken) The eviction inside the
proved boundary. space_switch (hal/mmu.c), space_put and space_evict
(vm/space.c) and XCALL_SPACE_LEAVE's handler emitted from Lean, with
the mask's section and the handler's read of ccb.space as program
steps; vm/space.lean's test program (an edit to a module HACKING.md
lists: ask first) given a second CPU that loads a space it does not
own and the eviction before the destroy, so that `destroy_step`'s
precondition comes from the eviction's return and not from "no
other CPU ever loads or joins this space"; the simulation onto
vm/space_evict.lean's machine (`evicted` is the statement to
reach), then onto tlb.lean's `join`, `load` and `destroy`. The
callers' proviso as a statement of proc's exit and exec: a thread's
space cleared at its put (LEFT (ii)), and no switch to a space
after its last reference is dropped.
(v6b, smaller model; the owner's ruling (2), after v6a; taken,
2026-11-15) The wiring,
as v6a's "What the next grain needs" has it: the two instances made
at boot (the stacks', THREADS_MAX + KSTACK_BOOT slots of five pages;
the tables', THREADS_MAX + 1 of three), kstack.c and fd_alloc.c
taking and freeing a slot where they take and free a run, an empty
arena answered as no memory; then the region allocator back to the
boot's few runs: KVA_RUNS_MAX, KVA_EXTENTS and KVAREGION_MAX at the
new size in vm/kva_region*.lean, kva_region_pool.lean and the
Constants, CORE_MAX's largest term named again. The judge: t_region
(c20's fork-and-kill test) still passes, and a boot line that the
pool's high-water mark is under the new size.
DONE, 2026-11-15, in two landings, each gated whole on its tree:
5012ec5 (the wiring) and 011bae3 (the record pool back down).
Gate of the first: make with no warning and 63 "matches" lines, the
boot test, test/diff (t_region 6 lines agree, sh 27); the first
boot test failed one check, "sleeper wakes on time" (every round
"asked 50 ticks, slept 55"), run at once after the make under load,
and passed when run again alone; nothing of this grain touches the
sleeper. Two rebases over C (X12a's, F4b's) each brought make
NOCHECK=1, the boot test and test/diff again, PASS. Gate of the
second: make with no warning and 65 "matches" lines
(kva_region.c matches kva_region.lean among them), the boot test,
test/diff PASS at its first run (t_region 6 lines agree, sh 27); the
rebase over G8a brought Lean only: the family and kva_region_gen
built by name.
What landed. (1) vm/kstack.c makes the stacks' arena in kstack_init
(KSTACK_SLOTS = THREADS_MAX + KSTACK_BOOT = 1064 slots of
KSTACK_PAGES + 1 = 5 pages over one stretch from kva_alloc, never
freed); files/fd_alloc.c makes the tables' in fdtable_init (FDT_SLOTS
= THREADS_MAX + 1 = 1025 slots of FDT_PAGES = 3 pages), called by
start_kernel before kstack_init (a prototype added to files/fd.h).
Alloc: a slot (none: NULL, which the callers already take as no
memory), a frame mapped by kva_map at each page (a stack's lowest
page left unmapped, the guard), a frame not to be had unmapping the
pages so far as one batch and giving the slot back. Free: the slot's
pages unmapped as one batch by kva_unmap_run (one shootdown), each
frame zeroed and freed, then the slot freed; the slot is read off the
address ((va - base) / size + 1, a panic for an address that is not a
slot's), so no field is added. The boot (kthread_vmtest, after its
exercise, then every REGION_WATCH_TICKS ticks when a figure grew)
prints "vm: region pool high-water H of KVA_EXTENTS records; most
slots out: stacks S of 1064, tables T of 1025"; H is read by
kva_region_pool_high (vm/kva_region_table.c, trusted, reads only:
the records whose base was ever set, which is the most out of the
pool at once because the pool is a stack; the argument is at the
function). (2) KVA_RUNS_MAX = KVA_RUNS_BOOT + 2 = 10, KVA_EXTENTS =
11 (vm/kva_region.h, the prims' assert, every 2098 of
vm/kva_region*.lean and kva_region_pool.lean); vm/kva_region_sim.py
at 11, with its early-donation threshold now a fraction of the pool
(EARLY), else at 11 records its two modes at large never found the
pool empty and failed their own "never happened" check; its three
modes pass.
The judge. t_region passes on both kernels as before (6 lines
agree). The pool's high-water mark at the first landing was 2 of 2098
records after the boot exercise and after t_region (at the first landing, stacks 432
and tables 402 out at most under t_region);
at the second, 2 of 11 records after the boot exercise and after
t_region (stacks 464, tables 402).
KVAREGION_MAX = 30 + 7 * KVA_EXTENTS: 14716 model steps before, 107
after. CORE_MAX is at least SECTION_MAX = 66 and KVAREGION_MAX: its
largest named term is still KVAREGION_MAX, 107 where it was 14716,
and it no longer grows with THREADS_MAX (arch/x86_64/INVARIANTS.md,
Constants). The pool is 264 bytes where it was 50352; the arenas'
next[] and in[] are 33456 bytes.
Proved and trusted. No proof line changed: the family's statements
are the same text at 11 as at 2098 (the number is read only where
the pool's size is stated: the donation count, n <= KVA_EXTENTS,
the list's length; nothing evaluates over it); all eight modules
check, no sorry, no axiom. vm/slot_arena*.lean used as it is.
Trusted, with their axiom lines rewritten (arch/x86_64/INVARIANTS.md
for kstack.c, files/INVARIANTS.md for fd_alloc.c): each frees only
slots it was handed, each once, so bad_dead is of its runs; maps
only its slots' pages, so with slot_once and va_apart a page of a
stretch has one owner; its slots out at most the reading's count.
vm/INVARIANTS.md, "The runs out at once", rewritten: the two
stretches and the boot's eight runs; the slots out by caller.
The lock order: kstack.c and fd_alloc.c take slotarena (vm 3) with
no lock held, where they took kvaregion (vm 1), so every caller's
context admitted under the old class admits the new; the run-time
check was on in every boot of both gates. No order added; two text
clauses of concurrency/LOCKORDER that had gone false (the stack's
"takes kva, kvaregion and frame", "the boot selftest's the one
instance") were mended, outside the brief's list, and said here.
Outside the list as well: files/fd.h (fdtable_init, FDT_SLOTS, the
two counters) and vm/kva_region_table.c (kva_region_pool_high).
What is left. The arenas' counts are read, not proved (as the
region's were); a descriptor table that grows is c26's.
(c26, larger model; the owner's ruling (5) of 2026-11-15; taken, 2026-11-16)
A descriptor table that starts small and grows when a descriptor
beyond it is needed, to the 1024 RLIMIT_NOFILE reports, so that a
process with a handful of files does not hold three mapped frames.
IN PART, 2026-11-16, first landing (23cce1d): the judge, the design,
and the proved program's text with its invariant, checked on
executions. The kernel's table is as it was: files/fd.c is still
files/fd.lean's text and its theorems are of that text; nothing
emitted or trusted changed. Owed, in this order: the invariant's
step theorem, the simulation between the two programs, the lock's
real bodies and x86-TSO, the call layer's joined programs, and only
then the emitted text, the allocator, select's cut and the memory
("What is left", below, says each exactly).
The judge first. user/t_grow.c, for test/diff, 42 lines: a
descriptor at 63, 64, 65, 200 and 1023 by dup2 and by F_DUPFD and
F_DUPFD_CLOEXEC, each in a child forked while the parent's table has
never held a descriptor above a handful (read through it, its flag,
closed, closed again EBADF, the lowest free still low; at 1023 the
next is EMFILE); what was open across a growth (a file's
close-on-exec flag and position, a pipe's two ends at 63 and 200)
and a fork after it (the child's 200, 63, the shared position, its
own dup2 to 1000 unseen by the parent); a growth while one thread of
the process is blocked in a read and one in a poll on low
descriptors, which then complete on what they waited for; four
threads growing and using one table at once (800 rounds of dup2 to
a high descriptor, open, read, F_GETFD, close: no wrong answer); and
select on a set bit whose descriptor is not open, below and above
the table's size. On the reference kernel all 42 are as written. On
this kernel before the change 38 agree and 4 differ, all select's:
a bit at 64, at 100 and at 1000 in a process that has had no
descriptor above a handful, and at 100 in the parent, are ignored
and left set there and are EBADF here. That is the one difference
growth was expected to close, and no other line saw the table's
size. The program is in the archive and not in test/diff/run.sh's
list until those four agree.
What the reference kernel does, measured by a probe not kept
(select's EBADF against the bit's place): its table is 64 slots as
made and 128, 256, 512 or 1024 once a descriptor from 64, 128, 256
or 512 up has been open; it never shrinks in place; a forked child's
is cut back to what the child holds (64 again after a descriptor at
1023 was closed). A growth that finds no memory is ENOMEM there
(expand_files), and EMFILE is only the limit's.
The design, within the ruling's two sizes, one growth, no shrink.
struct fdtable keeps its lock and its count and gains a size and
the address of its storage; a storage is an array of slots, each a
file, a close-on-exec byte and a reserved byte (16 bytes; one
address serves both sizes, where three arrays behind one address
would put the bytes at an offset that depends on the size). FD_SMALL
is 64: the reference kernel's first size, and 64 slots are 1024
bytes, one object of the slab's class (the table's header another
small one); the full storage is FD_MAX slots, 16 KiB, four pages of
the tables' arena where the whole table was three. The growth
(fd_grow, emitted) is made inside a section of the table's own
lock by the three operations that can need a slot at or beyond the
size: fd_install and fd_reserve when their scan reaches the size
below FD_MAX, fd_dup2 when its new descriptor is at or beyond it.
It takes a full storage from the allocator, copies every slot, flag
and mark below the old size, stores the new storage's address, then
the new size, and frees the old storage at once. That is safe
because no reader can hold the old address: every operation loads
the storage and the size after it has the lock and keeps neither
past its release (all fifteen calls of the call layer, poll's scan,
epoll's registration and select reach a table only through
files/fd.c's functions: files/calls.c, fdtab.c, fcntl.c, opencall.c,
pipe2call.c, epoll_alloc.c, eventfd_alloc.c and proc/ name no field
of struct fdtable), and the last put's teardown, which takes no
lock, runs when no other share is left. The storage is allocated
inside the section too, not before it with a second look: the
section then has no way to find the table grown by another, and
nothing is allocated to be thrown away; what it costs is that the
allocator's locks (slab, slot arena, frame, kva: layers below files,
an order concurrency/LOCKORDER already has) are taken under the
table's, where the class's text says nothing blocks under it: that
text and the lock's tenure bound change at the switch, with the
copy's FD_SMALL turns. A growth that finds no storage changes
nothing and answers ERR(ENOMEM), as the reference kernel does;
EMFILE stays the limit's. fdtable_copy makes the new table inside
the source's section at the size the source has there (the brief's
"at its current size"; the reference kernel cuts a child's back,
which this does not, and is said above). The select difference
closes at the two sizes this table has and not between: a bit from
64 up is ignored while the table is small, as there; once grown,
every bit below 1024 is EBADF here, there only once a descriptor
from 512 up has been open.
The proof's shape, chosen so that files/fd.lean's invariant and its
family's machinery carry over. One text gives two programs
(files/fdg.lean, every function taking `p`): with `p` true a slot is
its storage's word, which is the C; with `p` false it is the table's
own word as in fd.lean, and that program is the one the count
invariant is over. They have the same instructions at the same
places but for those words (1235 each; 806 before), so the second
is the first seen through each table's storage and size, step for
step: a simulation with no stutter and no pc map. What the logical
program keeps of the storages is their bookkeeping, instruction for
instruction: which table has which, who holds one, the allocator's
zeroing, the growth's copy.
What landed. files/fdg.lean: the program (`grow`, `growOr`,
`storeNew`, `newBody` with a size, `enter`; install, reserve, dup2,
lookup, close, the flag's read and set, commit, unreserve, exec's
close, the copy and the teardown through the storage), both listings
(`progA_eq`, `progP_eq`), the invariant and `inv_init`. The
invariant is fd.lean's (the two counts, the stakes, the reserved
slots), its pcs carried over by the listings' alignment and a
flow analysis of the new text, and new: what a section has loaded is
the table's storage and size (`slF`, `capF`); an index used is below
the size (`iLtN`, `fdLtN`, `newLtN`); slots and marks from the size
up are empty (`capZ`); a table with a share has a size and a storage
and one not allocated has none (`tinit`, `deadS`); a storage in a
CPU's hand, from the allocator, replaced by a growth or taken out of
a table being freed (`sown`), is in no other hand and is no table's
(`sexcl`, `spriv`), no two tables have one storage (`sinj`), a
table's storage is out (`storL`); the allocator's zeroing and the
growth's copy by their scans (`zAll` to `zDone`, `cAll`, `cHi`: at
the store that publishes it the new storage holds every slot, flag
and mark of the table below the old size and nothing above).
files/fdg_sim.py, the table's simulator, which the family did not
have: it reads both listings, the roles and every clause of LocOK
and GlobOK from the Lean text, checks the clauses of `Inv` over the
whole system beside their names, and runs the two programs side by
side on one schedule, checking after every step the relation the
simulation is to prove (the tables' words are the storages' seen
through `stor` and `cap`; every other word the same; a storage's
words agree where the allocator's zeroing has passed).
On executions (FD_MAX 16 and FD_SMALL 4 by substitution in the text
read, so a growth is a few dozen steps and races the other CPUs):
eight runs of 200000 steps on 2 to 4 CPUs, seeds 1 to 8, one CPU now
and then stalled for hundreds of steps (more often one that holds a
slot reserved): every clause and the relation held after every step,
through 356 growths (1438 slots copied), 1004 growths refused for
want of a storage, 83 copies of a grown table, 54 dup2s onto a slot
another CPU had reserved, 310 tables freed by their last put; a run
with no event of some kind fails, and none did.
Fifteen changes to the growth, each made to both programs and each
required to fail (`--mutants`): all fifteen caught, by the clause
that states what the change breaks (the copy's `c1` to `c3`, `gNs`,
`grCap`, `slF`, `alStor`, `cpCap`, `gJ3`, `tdStor0`), by the
storages' checks (a storage out in no hand and no table, a table
naming a storage not out) or by the relation (the allocator's
zeroing, which only the C's words show). The
family is not registered with tools/sim_mutate.py; its own list is
what was measured.
What the invariant's text refuted on the way, each found by the
simulator in seconds: the renumbered `heldT` and `heldF` ranges at
the allocator's new tail and at a jump the size test added; close's
file counted as held on the path that skips the slot; the
teardown's `i = 1024` at its end (now `n ≤ i`, with `capZ` for the
slots from the size up). No statement of fd.lean's theorems has
been refuted; none is proved of the new program yet.
What is left, exactly. (1) The step theorem: `Inv` kept by every
instruction of `progA`. Drafted and not yet compiled, so not
landed: the lemmas (fd.lean's with the size's and the storages'
clauses, and five new ones: a storage claimed, a word of a storage
in hand, a table's size, a table's storage, a storage freed), the
closers, and the generator of the forty-two windows. (2) The
simulation of `progP` onto `progA` through the view, which carries
every theorem of the family to the C's words, and the new ones: a
growth leaves every slot, flag and mark of the table where it was
(the logical program's growth writes none of them); the old storage
is freed by the CPU that replaced it, once (`sexcl`, `spriv`); no
instruction reads or writes a storage that is not out (`slF`,
`storL`, `sown`). (3) The lock's real bodies (`progC`, 3134
instructions) by model/Refine.lean as fd_inv.lean has them, and
x86-TSO as fd_tso.lean: the footprint is now a storage's words under
its table's lock or in one hand. (4) files/calls_fd*.lean over the
new text. (5) The switch: fd.c emitted from fdg.lean; files/fd.h's
struct; files/fd_alloc.c (the header and the small storage from the
slab, the full storage a slot of the tables' arena, its frames
mapped at the growth) with its axiom line; select cut to the
table's size (an emitted read of the size under the lock); the
lock class's text and the section's bound in FD_SMALL in
arch/x86_64/INVARIANTS.md's Constants; syscall/ABI.md; t_grow in
test/diff/run.sh's list; the frames held by a hundred idle
processes before and after. Until (5) a table is three frames
whatever it holds.
Gate of the first landing, whole on its tree: make from no .olean
of files/fdg (no warning, 71 "matches" lines, fd.c matches fd.lean
among them and unchanged), test/boot/run.sh PASS, test/diff/run.sh
PASS at its first run (19 programs; t_file 211 lines agree, t_poll
47). t_grow by name on that kernel: 38 of 42 lines agree, the
four of select differ, as said.
(s2a, smaller model; the whiteboard's row S2, "A real clock";
taken, 2026-11-15; done the same day) The
epoch: the CMOS clock read once at boot (trusted, an axiom line),
CLOCK_REALTIME and gettimeofday and time as that plus the ticks
since; a test line that the year is not 1970. A source finer than
the tick is not in this grain: say what the choices are.
Landed 2026-11-15 (the commit: "time/epoch: the CMOS clock's epoch
at boot; CLOCK_REALTIME from it (s2a)"). The epoch: time/epoch.lean,
emitted as time/epoch.c's epoch_seconds, the clock's seven register
bytes (BCD or binary and 12- or 24-hour, by register B) to seconds
since 1970, the century 2000. Proved, by model/Seq.lean's triples:
from any bytes the program ends and writes no memory, its result
`implT` of them (`epoch_tr`); for bytes that decode to a date of
2000 to 2099 with every field in range the result is POSIX's
seconds since the Epoch of it (`epoch_calendar`; the stated
calendar is `posixSeconds`, XBD 4.16's formula over the Gregorian
`monthLen`, the day count checked by evaluation over the hundred
years and twelve months, `ydays_posix`, `msum_yday`); of any bytes
the result is below 2^40, so no C value wraps (`implT_lt`). The
axioms are propext, Quot.sound and Classical.choice, the last by
model/Seq.lean's `Tr.while`, which has it. Trusted, with axiom
lines in arch/x86_64/INVARIANTS.md: hal/rtc.c (the ports, the UIP
wait, bounded by the new symbolic RTC_UIP_MAX, and two readings
that agree, called once from start_kernel on the boot CPU with
interrupts masked, before smp_start, just before the tick count's
zero), and the port reads through hal/portio_prims.h as before.
proc/sys.c: CLOCK_REALTIME is boot_epoch plus the boot CPU's ticks
(clock_ns); MONOTONIC and BOOTTIME are unchanged; clock_nanosleep's
TIMER_ABSTIME on REALTIME now measures against REALTIME (it measured
against the ticks alone, which with an epoch would sleep for
decades). gettimeofday and time: musl answers both by clock_gettime
REALTIME, so they read the epoch; the system calls 96 and 201
themselves stay ENOSYS (not in the dispatcher; adding them is two
optional out-pointers in syscall/dispatch.lean, a grain of its own).
The judge: user/t_musl.c's line "t: realtime year at least 2026 1,
readings not backwards 1" (clock_gettime, gettimeofday, time,
clock_gettime, in order; the year by gmtime), agreeing with the
reference kernel; test/diff passed on its first run, every program,
before and after the rebase onto X12a (i) (0108c8f). After that
rebase test/boot's line "serial: sleeper wakes on time: FAIL" came
in four runs of five, every other line ok (the fifth PASS; the last
run on cf7b977, with the slot arena in): the sleeper slept 55 of
its 50 ticks in most rounds ("sleeper: round 1, asked 50 ticks,
slept 55 on cpu 1, woke on cpu 1"), a timeslice late. origin/main
at fac2d1f, without this grain, does the same (55 in most rounds of
a boot by hand; its one test/boot run passed on a round of 50), and
before the rebase this grain's tree passed: the lateness came with
X12a (i), whose callout function now runs outside the lock, and is
X12a's to look at.
QEMU in the harnesses (test/boot, test/diff, no -rtc option) gives
the default `-rtc base=utc,clock=host`: the guest's MC146818 starts
at the host's UTC time and runs with the host's clock, register B
0x02 (BCD, 24-hour), which the boot log prints ("rtc: register B
2"), and its epoch was the host's `date -u +%s` to the second.
Left: anything finer than the tick; clock_settime and adjtime (the
offset is never adjusted); FUTEX_CLOCK_REALTIME (still ENOSYS); the
raw gettimeofday and time; a century register.
The finer source, for the owner (none chosen here):
(a) The TSC (rdtsc), calibrated against the PIT as the APIC timer is
now. Trusted: invariant TSC (CPUID 0x80000007 EDX bit 8: constant
rate, running in every C-state), the calibrated rate, and that the
CPUs' counters agree within COUNTER_SKEW (or a per-CPU offset found
at bring-up); readable from user mode later, by a vDSO. Cheapest to
read; under QEMU TCG it is the host's clock scaled, and -cpu max
may not report the invariant bit. My recommendation.
(b) The HPET's main counter: one counter for all CPUs (no skew), a
period in femtoseconds in its capabilities register. Trusted: its
address (ACPI's HPET table, not read today; 0xFED00000 on QEMU's
machines), the MMIO page mapped uncached as the I/O APIC's is, the
counter's monotonicity and period. Slow to read (an MMIO read, a
VM exit under KVM).
(c) The local APIC timer's current count (x2APIC MSR 0x839): the
tick's own counter, so no new device; the time within the tick is
the calibrated count less the current one. Trusted: the register's
meaning and the calibration (both nearly trusted already); per CPU,
so the CPUs' timers' skew is COUNTER_SKEW again, and under QEMU each
CPU's timer keeps its own pace (proc/sys.c, sleep_for).
(d) The PIT's channel counter, latched: one for all, 1.193182 MHz,
16 bits that wrap within a tick's few periods and so need the tick
to extend them, a port read of microseconds, and channel 2 is the
calibration's. Trusted: the latch command and the rate. Not
recommended.
(f4a, smaller model; the whiteboard's row F4, "Symbolic links";
taken, 2026-11-15) A
survey and the judge, no kernel change: what a symbolic link in the
boot image needs of the image's format, of the walk (files/
vnode.lean's walk operation and vfs.c's loop), of openat's O_NOFOLLOW
and O_PATH, readlinkat, stat and lstat; the differential test's
lines written and failing, kept out of the gate until the feature
lands; the grains cut, each with its files and its size.
DONE, 2026-11-15 (no kernel change; the gate whole on the tree of
dfa1adc: make with no warning and 62 "matches" lines, the boot
test, test/diff passing at its first run). What landed: the judge,
user/t_link.c, 117 lines on the reference kernel, over
test/link/mkimage.py's image (the gate's manifest by mkinitrd.py
unchanged, plus bin/t_link, /lnk, /lnk/d and 59 links written as
newc entries of mode 0120777 whose data is the target, no NUL);
test/link/run.sh builds it and runs test/diff/run.sh with INITRD=
on t_link alone. Kept out of the gate by not being in test/diff's
list (the harness has no mark for an expected failure; test/
README.md says so). Today 91 of its lines differ and two are
missing on this kernel; it passes when F4b..F4e are in. The gate's
image is unchanged (t_link is built by user/Makefile, carried only
by build/initramfs-link.cpio).
The reference kernel's answers (Linux 6.12, rootfs from the same
archive): a link in the middle is followed, relative to the
directory it is in, absolute from the caller's root; ".." after a
link is the target's parent (/lnk/etc/.. is /); a trailing slash
follows the last link (lstat "/lnk/etc/" is the directory, O_NOFOLLOW
of it opens it); "/lnk/motd/" and "/lnk/motd/x" ENOTDIR,
"/lnk/dangling/" ENOENT; 40 links followed in one lookup open, the
41st is ELOOP (MAXSYMLINKS), as are a loop and a link to itself;
lstat of a link: mode 0120777, nlink 1, size the target's length;
O_NOFOLLOW on a last link ELOOP, on a link in the middle followed;
O_PATH follows; O_PATH|O_NOFOLLOW opens the link itself (fstat a
link, also of a dangling or looping one) and readlinkat(fd, "")
gives its target (PLAN's owed case of c15, now judged); O_DIRECTORY
on a link to a file ENOTDIR, with O_NOFOLLOW on a link to a
directory ENOTDIR before ELOOP (with or without O_PATH); readlink
of a file or "link/" EINVAL, a size of 4 gives 4 bytes and no NUL,
a size of 0 EINVAL before any lookup; faccessat follows (ENOENT
dangling, ELOOP looping); chdir follows and getcwd is the
target's path; execve follows (ENOENT dangling, ELOOP looping,
EACCES a directory); getdents64 types each link DT_LNK.
This kernel today: the archive's link entries make nodes of mode
0120777 with no data (files/initramfs.c keeps data for S_ISREG
only), size 0; the walk never follows: a link in the middle is a
non-directory, ENOTDIR (path.lean's step_kind reads isdir), a link
as the last component is returned itself, so stat is lstat; open of
a link ENXIO (vfs.c, file_for_vnode), O_PATH gives the link
whatever the flags; readlink ENOSYS (calls.c, vn_readlink);
faccessat and chdir and exec act on the link (EACCES, ENOTDIR).
Two differences found on the way, not of links, on syscall/ABI.md:
readlinkat's size is not read (Linux EINVAL for 0 before the
lookup, here ENOENT for a missing path), and getdents64 returns
about SYS_WRITE_MAX bytes of records a call where Linux fills the
buffer (rw.lean's loop ends at a short chunk; a reader that loops
sees every entry on both). No mount is under a link in either
kernel's image (the one mount is the root, and this kernel has no
mount call), so "a link under a mount" is not judged: the walk's
order with mounts is Linux's (step_into: mounts crossed, then the
link picked), and the grains below keep it.
What a link needs, by layer (emitted = from Lean, proved; trusted =
hand-written C):
(a) The image. newc carries links natively. tools/mkinitrd.py
(trusted tool) wants a kind `symlink PATH TARGET`, refusing a target
over PATH_MAX_KERNEL - 1 bytes (255; Linux allows 4095).
files/initramfs.c (trusted), ifs_mount: for S_ISLNK, the target
copied to a kmalloc'd NUL-terminated string the node keeps for the
kernel's life (as Linux's i_link), v.size its length; a new
vnode_ops.readlink, ifs_readlink, at most n bytes, no NUL.
files/vfs.h: a `link` text the walk can read (vnode_ops.get_link or
a field, NUL-terminated, written once at mount), so path.lean's
readers run on it unchanged: their model is a NUL-terminated string
in memory no CPU writes, which this text is.
(b) The walk, files/vnode.lean's walkS (emitted vnode.c vfs_walk,
proved of references by vnode_inv's walk_result, lookup_result,
get_live, put_live). Today the step consumes `dir`; a relative link
is resolved from `dir`, so the walk keeps a reference to `cur`
across the step (one more get before vfs_step, as pathOf does), puts
it when the answer is no link. After the step (mounts crossed, as
Linux), when w is a link and it is not the last component, or it is
the last and the caller follows or the path ends in '/': the count
of links followed goes up, past SYMLINK_MAX ELOOP with every
reference put; the rest of the current text is pushed on a stack of
cursors (at most SYMLINK_MAX + 1 frames, a word each, on vfs_walk's
stack: 41 words), each frame holding a reference to its link's
vnode until its text is read out (Linux's nd->stack); the walk
restarts at the root (an absolute target: the root got, cur put) or
at cur, on the link's text; at the end of a frame's text it pops to
the frame below; at the end of the last frame it ends. New
primitives (vnode_prims.h, contracts): vnode_is_link(w), the link's
text. vfs_walk takes `follow` (vfs.h: vfs_lookup and
vfs_lookup_parent pass it on). What changes in the theorems: the
count's equation gains the frames' vnodes in heldW (a list per CPU,
as heldL was added by g7); walk_result and lookup_result keep their
statements (answer zero and exactly the result held, or an error
and nothing); walk_start_held and walk_root_held hold of the
restart too. vnode_sim.py first, then the clauses; the vcount
family's literals and pcs move again, as in g7 (vcount*.lean,
vnode_gauge.lean). No lock and no plain store is added (the frames
are locals), so prog_storeFree and the x86-TSO theorems keep their
form.
(c) What the path names, files/naming.lean and the walk's arrival
(walk.lean, walk_j/jp/own.lean, walk_inv.lean's walk_arrives). The
statement with links: World gains `link : Nat → Option (List Nat)`
(the target's bytes); Resolve gains the count n of links followed
and the follow flag of the last: at a component whose step arrives
at a link with more components after it (or at the last when
following, or before a trailing '/'), with n < SYMLINK_MAX,
Resolve W root (if target starts '/' then root else dir)
(comps target ++ rest) (n + 1) r; at n = SYMLINK_MAX, ELOOP (an
empty target cannot reach either kernel: Linux's unpacking refuses
it, and mkinitrd.py should). walkL's fuel becomes (SYMLINK_MAX +
1) times the longest text plus the path's length. walk_names:
under Boot (unchanged; a mount on a link cannot be made) and the
image's link texts being NUL-terminated memory no CPU writes,
Names W root start follow s (walkP W root start follow s). Strongest
true statement, said with the difference: Linux's limit is on the
links followed and also on the nesting (both 40); with one constant
for both the nesting never binds first, so the statement is Linux's
exactly. walk_arrives then states that r and w are Names' answer, with
the link texts added to RO; walk_regen.py regenerates the table.
(d) The calls. resolve.lean (emitted, proved) passes a follow flag:
AT_SYMLINK_NOFOLLOW (newfstatat, lstat's AT_SYMLINK_NOFOLLOW from
dispatch.lean already) means the last is not followed; stat,
faccessat, chdir (cwdcall.lean), exec (proc/exec.c, trusted, its
vfs_lookup) follow; readlinkat does not (vncall.lean: readlinkI's
get with the flag; readlink_tr's statement unchanged, the flag a
literal); openat (opencall.lean): O_NOFOLLOW means the last is not
followed, and then a link without O_PATH is ELOOP, after the
O_DIRECTORY test as Linux orders it: vfs.c's file_for_vnode answers
ELOOP for S_ISLNK where it answers ENXIO (O_PATH gives the link, as
now). calls.c's vn_readlink calls ops->readlink into the scratch
area. syscall/dispatch.lean: readlinkat's arm copies out the length
the call returns, at most the size and SCRATCH_LEN, as getcwd's
arm does; a size of 0 or less EINVAL before the path (Linux's order,
closing the difference above). faccessat2 stays ENOSYS (its
AT_SYMLINK_NOFOLLOW is the one flag it would add).
Grains cut (each its gate; the judge's lines each turns green are
named, so a grain proves what it moves):
F4b (smaller model; trusted C and the tool only; waits on nothing;
taken, 2026-11-15):
mkinitrd.py's symlink kind; initramfs.c's link text and
ifs_readlink; vfs.h's field; calls.c's vn_readlink by ops->readlink
(answering into the scratch area, at most SCRATCH_LEN). The
manifest gets /lnk's links from test/link/mkimage.py (the gate's
image changes: t_file's listing of / gains "lnk" on both kernels,
its lines re-checked), and mkimage.py loses its list. Judge: the
lstat sizes. Nothing proved changes.
DONE, 2026-11-15 (the gate whole on the tree of this commit: make
with no warning and 63 "matches" lines, the boot test, test/diff
passing at its first run). What landed: mkinitrd.py's `symlink PATH
TARGET` (mode 0120777, the target's bytes with no NUL; an empty
target or one over 255 bytes refused); the manifest's /lnk, /lnk/d
and the judge's 59 links (/lnk/me and /lnk/merel dangle in the
gate's image, which has no bin/t_link); mkimage.py now only adds
bin/t_link. initramfs.c: link_set keeps a link's target as a
kmalloc'd NUL-terminated text for the kernel's life, v.size its
length (EINVAL at mount for an empty target or one of
PATH_MAX_KERNEL bytes or more), and ifs_readlink copies at most n
bytes, no NUL. vfs.h: struct vnode's `link` (at the end; no offset
moves), the text the walk will read in F4d: written before the
vnode is reachable, never after, NULL for any other vnode; the
readlink operation's contract. calls.c: vn_readlink calls
ops->readlink into the scratch area with n = SCRATCH_LEN (a count
over it panics), EINVAL for a vnode that is no link. t_file's "/
has 8 entries" gains "lnk" on both kernels and agrees. Judge
(test/link/run.sh): before, 91 lines differ and 2 are missing;
after, 88 and 2: the two lstat lines and newfstatat's
AT_SYMLINK_NOFOLLOW size now agree. Until F4c, readlink of a link
answers the target's length with no bytes copied out and the
length not cut to the size (syscall/ABI.md says so). Trusted (the
axiom lines, files/INVARIANTS.md): vn_readlink's contract
(readlinkat's paragraph); the initramfs's readlink and link_set
(its implementation line); the vnode's link text (Definitions) and
readlink's contract (vnode_ops). Outside the list, one comment:
files/vncall_prims.h's vn_readlink contract, which said ENOSYS.
Commit: 6a8e7c9.
F4c (smaller model; syscall/dispatch.lean, emitted and proved;
waits on F4b; done, 2026-11-15): readlinkat's copy-out by getcwd's
shape and the size test first. Judge: every readlink line but the
O_PATH ones. Landed: readlinkat's and readlink's arms (one
`readlinkBody`) take the size as an int, its low 32 bits
(INT_ARG_SPAN, INT_ARG_MAX in syscall.h): 0 or above INT_ARG_MAX is
EINVAL before the path is looked at, as Linux's do_readlinkat; else
the size is cut to SCRATCH_LEN, the path read, sys_readlinkat's
length cut to the size, `[q, q + len)` checked and the text copied
out by copy_out_scratch, no NUL, the answer the count (EFAULT at
the copy, after the lookup, as Linux). Merged beside n1e's
sched_getaffinity and n1g's getrandom arms, renumbered by
regen_proof.py: 1067 instructions, 77 sites, 34 windows. Proved:
the two copy-outs are sites of the family (dispatch_copy's `sites`,
ucopy_sites' rows on copy_out_scratch), so `[q, q + len)` is in the
user half straight before each; `readlink_out_checked` adds
`len <= n <= SCRATCH_LEN` there. The size test's order is the
program's text, emitted, not a theorem. files/vncall.lean
unchanged: vn_readlink already answers the length. Judge
(test/link/run.sh): 88 differing and 2 missing before, 76 and 2
after, the file 8 lines longer. Turned: readlink rel, abs, chain,
dangling, dir link, dirfd, dirfd link to dir, loop, short, zero,
zero missing, O_PATH link empty. The 8 new lines agree (negative
size, past 32 bits, readlink(2) rel, short and zero missing, an
unmapped, a kernel-half and an unmapped buffer on a missing path).
Still differing, as foretold: "through a link" and "dir link slash"
(ENOTDIR here, EINVAL on Linux: the walk follows no link, F4d) and
"O_PATH target empty" (our O_PATH opens the link, Linux follows to
the missing target: F4f). The gate's t_file: 211 lines agree, its
readlink lines on both kernels. Gate passed first time. Commit:
977724f.
F4d (larger model; files/vnode.lean and its family, emitted
vnode.c; vfs.c's lookups; the vcount family re-printed; waits on
F4b; taken, 2026-11-16; done, 2026-11-16): (b) above, the walk's
frames and the follow flag, its reference theorems on the new text.
Judge: none alone (the calls pass follow only in F4f);
vnode_sim.py's new events counted.
DONE, 2026-11-16 (the gate whole on the tree as written, 69
"matches" lines, and whole again on the tree pushed, rebased onto
n1i, n1j and c26, its new module's .olean files deleted first: make
with no warning and 71 "matches" lines, the boot test, test/diff
passing at its first run both times). What changed in the kernel's behaviour:
the walk follows symbolic links. For every call whose path goes
through vfs_lookup or vfs_lookup_root (stat, lstat, newfstatat,
faccessat, readlink and readlinkat, chdir, open and openat, execve,
and the kernel's own open of /dev/console), with this grain alone: a
link that is not the last component is followed, relative to the
directory it is in or from the caller's root (before: ENOTDIR); a
last link before a slash is followed, and what is arrived at must be
a directory (before: ENOTDIR for "link/" whatever the target); a
loop, and the forty-first link of a chain, is ELOOP, and a dangling
link in the middle ENOENT (before: ENOTDIR). A link that is the last
component with no slash after it is answered itself by every call,
as before: vfs.c's three lookups pass follow = false, and nothing
else calls vfs_walk. getcwd is unchanged (vfs_path_of steps up, and
".." of a directory is no link).
The text (files/vnode.lean; emitted vnode.c, its "matches" line):
vfs_walk(start, root, path, want_last, follow, out, name, namelen)
makes the frames on its stack (walk_init), calls vfs_walk_run and
then closes every frame an error left open, putting its link
(walk_drop until NULL); vfs_walk_run is the loop: the count of links
`nl`; at a text's end walk_pop, and with no frame open the answer
(ENOTDIR where walk_wants_dir says a slash asked for a directory and
`cur` is none); else a second reference to `cur` for vfs_step (the
walk keeps its own across the step), the step (stepS, unchanged:
mounts crossed first), then walk_link's answer: follow, and then
`nl` goes up, past SYMLINK_MAX both references are put and the
answer is ELOOP, else walk_push (the frame takes the link's
reference and keeps the rest of the text; it answers path_begin of
the link's text) and for an absolute target `cur` is put and the
root got; or not, and `cur` is put and the walk stands on what the
step found. Two functions and not one because a `ret` prints as
`return` whatever block it is in (HACKING): the unwinding after an
early return has to be the caller's. The walk no longer returns at
PATH_LAST: it goes round to PATH_END, so that a link's text and the
path end the same way. 598 instructions to 698, twenty windows to
twenty-four (vnode_w8 new); the old walk's statement, walkS, is kept
in vnode.lean by name, emitted no longer and in no program, for
F4e's family (below).
The frames in the model: the language indexes no local, so the links
of the open frames are one local, `stk`, their digits in base NV + 1
(`stackList`); push is an assignment and pop takes the newest link
and the rest from the environment until they are that (`pushS`,
`popS`: the language has no division). What the model leaves out,
said in vnode.lean's header: a push of a value that is no vnode of
the test, or a pop from a number no push made, stalls the CPU (no
behaviour of the test); and the bound on the frames is not proved
(walk_push panics on a forty-first frame: the emitted count bounds
it, read). The program is store-free still (prog_storeFree), so
every x86-TSO theorem keeps its form.
On executions first (files/vnode_sim.py, the scratch copy before any
Lean was built): the invariant held at the first run, and on 400000
steps of three CPUs and 600000 of four with every new kind counted:
a link followed in the middle of a text and at its end, an absolute
target and a relative one, a frame opened over another, forty frames
open, a text read out and its link put, the forty-first link
refused, a frame left by an error and its link put (released by it,
too), a step refused under an open frame (a dangling target), a
result after a link accepted and refused as no directory. The model
does not see a path's text, so a loop and a chain past the limit are
one event there. One episode in eight walks deep (the answers that
make a chain, most steps to one CPU: forty-one links are fifteen
hundred steps of one); with no seed named the event check spans
seeds 1 to 4 (seed 1 alone no longer reaches a path up through a
mount at 400000 steps; seed 2 does). The windows then found no
missing clause: all twenty-four passed at their first run but the
pop's own step, whose closer met omega's `if True` (HACKING).
Proved (files/vnode_inv.lean, of every state the program reaches,
any number of CPUs, SC and x86-TSO): vnode_count with the frames'
links among what a CPU holds (heldS, a list of its own beside heldL
and heldP, inside heldV); walk_result and lookup_result with their
statements and one conjunct more, no frame open (answer zero and
exactly the result held, or an error and nothing of the walk's or of
the lookup's); walk_start_held unchanged; walk_root_held over the
whole walk, every restart at the root and the unwinding included;
walk_dir_held (at every instruction of the step the walk calls, the
directory it stands in is a vnode the walk holds a reference to);
push_holds (a link is pushed with a reference, the step's);
frames_held (the link of every open frame has count at least one,
from its push to its pop or drop); walk_restart_held (the walk goes
on from a directory it holds); frames_unwound (where the last drop
answers NULL no frame is open: ELOOP and every other error put every
link); get_live with the walk's two new gets (the directory's
second reference, the root for an absolute target) and put_live
with its eight new puts (two of them of the frames' links).
step_result's statement changed, the difference said there: the walk
now holds its own reference to the directory where the step returns.
The
vcount family (files/vcount.lean, _step, _inv, _c) by its script,
new and kept (files/vcount_regen.py): the listings printed again
(903 instructions, 1159 over the real lock, twelve chunks), every
constant from the round's end moved by 100, no statement changed;
by hand, the five new locals in vcount_c's kept list and three
lines of its projection lemma, and one lemma's simp set
(vheld_402). vnode_gauge.lean: three fields of Eqv (`lnk`, `sq`,
`stk`) and Eqv.heldS. The list is conditional on the walk's pcs and
empty outside by definition, so that the join's parked views need
keep nothing of `stk` (HACKING). files/vcount_sim.py held on the new
program (200000 steps, a link followed 74 times). The call layer
(files/calls_vn.lean's family: c22's construction): the joined
program embeds the walk fourteen times, 4761 instructions to 6161,
by files/calls_vn_phi.py as before: every instruction a stutter, a
match or a named place at the first run; moved by hand: the kept
locals, the three pcs the glue lemmas name (232's target, 424 and
437 to 524 and 537), and the pc map's literal needs its recursion
depth raised at six thousand numerals (the generator writes it).
Trusted (the lines corrected: files/INVARIANTS.md, "References" and
"Path walk"; vnode_prims.h's contracts; Guarantees.lean's two scope
rows): vfs.c's walk_init, walk_push, walk_pop and walk_drop are a
stack of at most SYMLINK_MAX frames, each with the reference its
push was given; walk_link, walk_last and walk_wants_dir read the
text, the mode and the frames and touch no count (which link is
followed where, and the slash's asking for a directory, are theirs);
vfs_lookup, vfs_lookup_root and vfs_lookup_parent pass follow =
false.
What files/naming.lean's family says now (not edited): walk.lean,
walk_text, walk_j, walk_jp, walk_facts, walk_own and walk_inv build
unchanged, because walkS is kept, and so their theorems
(walk_arrives, walk_arrives_names, walk_arrives_boot, same_text)
are of the walk before links: of a statement vnode.c's vfs_walk is
no longer printed from (vfs_step's half of same_text still is the
C's). files/INVARIANTS.md and README.md say so. On a path with no
link in it the two walks answer alike, read and not proved.
The judge (test/link/run.sh): 76 lines differing and 2 missing
before, 55 and 2 after. Turned, 21: names 3 to 7, 9, 10 (through
/lnk/etc and /lnk/etcrel, "/lnk/etc/" among them), 16 and 17
(dangling in the middle and before a slash, ENOENT), 19
(/lnk/loop1/x, ELOOP), 24, 26, 28, 30, 39, 41 (through dot, up, root,
slash and relative paths); open of /lnk/etc/motd and of "/lnk/etc/"
with O_NOFOLLOW; readlink "through a link" and "dir link slash"
(EINVAL); faccessat /lnk/etc/motd. Every line left is a link as the
last component (stat against lstat, open, O_PATH, O_DIRECTORY,
faccessat, chdir, exec, the limit by open): F4f's. names 23
(/lnk/dot/motd) changed and still differs: its last component is a
link.
What F4e needs: the theorems of what a path names restated of
walkRunS and walkLS (walkS can then go): naming.lean's World with
the links' texts and Resolve with the count and the follow flag, as
the survey's (c); the frames given bodies in the walk's program as
the readers were (walk.lean's relink): walk_push, walk_pop,
walk_drop, walk_link, walk_last and walk_wants_dir are trusted C in
vfs.c today, a dozen lines each, with the frames in memory at `wf`
as path.lean has the cursor at `ws`; emitting them from Lean with
path.lean's readers would end their trust, and then the bound on
the frames (depth at most the count of links, at most SYMLINK_MAX)
is a clause, not a panic. Two answers of walk_link's are Names' to
match: a last component of a link's text is followed whoever asked
(Linux's nested walk), and a last component before a slash asks for
a directory until a component of a text below it is walked
(wf->dir).
What F4f needs: vfs_lookup and vfs_lookup_root take `follow` (their
callers' texts in resolve.lean, cwdcall.lean and calls_vn.lean's
`link` change with it; proc/exec.c's and proc.c's calls follow),
vfs_lookup_parent passes false still; file_for_vnode's ELOOP for a
link, O_PATH with O_NOFOLLOW; then t_link into test/diff's list.
The mutation report's vnode section (tools/sim_mutate_report.md) is
stale again: 698 instructions, new events; the tool's loader runs
the new simulator as it is. Outside the grain's list, the smallest
edits: README.md's entries for vnode.lean, vnode.c and walk.lean
(what they said of the walk was no longer so), files/calls_vn_phi.py
(the kept locals; the pc map's depth), and files/vcount_regen.py,
new. Commit: 94b9d44.
F4e (larger model; files/naming.lean, walk.lean and the walk_*
family; waits on F4d's text; taken, 2026-11-16): (c) above,
walk_names and
walk_arrives with links. Judge: none (a proof of F4d's answers).
F4f (smaller model; resolve.lean, vncall.lean, opencall.lean,
cwdcall.lean, emitted and proved; vfs.c's file_for_vnode, calls.c,
proc/exec.c trusted; waits on F4d; taken, 2026-11-16): (d) above.
Judge: everything; t_link joins test/diff's list, test/link/ goes.
Questions for the owner. (1) The limit: SYMLINK_MAX = 40, Linux's
MAXSYMLINKS, the reference kernel's answer at 40 and 41
(recommended: it is the one value the judge agrees with). (2) Links
in the image only, or made at run time: recommended the image only
while every filesystem is read-only; symlink and symlinkat then
answer as Linux on a read-only root (EROFS, EEXIST for an existing
name, ENOENT for a missing parent), a small grain beside F4f if
wanted. (3) The longest target: PATH_MAX_KERNEL - 1 (255) where
Linux allows 4095, refused by mkinitrd.py (recommended: one path
buffer's bound throughout; syscall/ABI.md says it).
Commits: ee0670e and dfa1adc (the judge), 6909364 (this survey).
THE OWNER, 2026-11-16, 03:35 UTC: "Just put a huge amount of usage
credits into this account. If you have confidence we can make
progress, do not hesitate to ride the subagents hard, spin up more,
and/or use Fable as needed." The limit of six smaller-model sessions
and two or three larger is lifted where the work is ready and its
files are nobody else's. Cut on it, each from something a done grain
left owed (its paragraph named), none inventing a design:
(G8b, larger model) lendlock.lean's lists and the rest of its `Inv`:
G8b taken, 2026-11-16
G8a's (i) and (ii).
(g5 is NOT started: its own paragraph says "decide with the owner
whether it is wanted before memory objects", and it adds to
model/Lang, which every proof imports.)
(n1f, smaller model) the Go hello-world and timers probes in the
gate; go is in the environment's image already and fetches the
pinned toolchain from the module proxy (HACKING.md), so no change
to the environment is needed.
n1f taken, 2026-11-16
(w1, smaller model; cut 2026-11-16 on n1f's finding; taken,
2026-11-16) wait4 with a rusage, as the reference kernel answers it.
(e1, smaller model) n1d's owed theorem: no lost wakeup for an epoll
waiter.
e1 taken, 2026-11-16
(q1, smaller model) n1i's owed: the virtqueue's x86-TSO theorem
joined to the contract device's invariant; VIRTQ_SECTION_MAX a
theorem.
q1 taken, 2026-11-16
(t1, smaller model) X12c's owed: the callout pass ends, and a due
callout runs within two passes; X12a's (4), a cancel's wait ends.
t1 taken, 2026-11-16
(r1, smaller model) n1g's cost: the generator's block computed
outside its lock, RANDOM_SECTION_MAX back under the other sections.
r1 taken, 2026-11-16
(b1, smaller model) n1h's finding: smp_start waits for each CPU's
own word, not for a fixed time.
b1 taken, 2026-11-16
(v7d, smaller model) a regression test for v7b's panic: a test
build with the switch's window widened, in the boot test.
v7d taken, 2026-11-16
(v7e, smaller model; HELD: prepared and written up, not pushed
until the owner says) v7b's LEFT (ii): an exiting thread's
t->space cleared at its put.
v7e taken, 2026-11-16.
(d1, smaller model) README.md's tree and status brought up to what
landed on 2026-11-15 and 2026-11-16.
d1 taken, 2026-11-16
d1 DONE, 2026-11-16 (documentation only; no file a build reads changed;
lean-roots.py check passes). README.md: the tree's listing gained
model/Window.lean; hal's rtc.c, rdseed.c, the *_stub.lean bounds,
fpu_masked.lean; mmu.c's masked space_switch; xcall2_masked.lean; the
third family (whole3*, wakebatch*) as a proved twin not in the kernel;
sleepq_kick.lean (the kick's rounds a theorem, where the listing said
"on executions"); the callout's new structure, callout_bound and
callout_wait; time/epoch.lean; random/; vm/slot_arena, kstack.c on it,
vm/space_evict.lean (a model, not the C); devices/pci/, devices/virtio/;
files/pollscan, netdev, fdg (no step theorem, nothing emitted),
calls_vn; user/'s new judges and user/go; doc/ (in place of an empty
network/ line); test/link. Corrected: the masked stretches' line (one
hypothesis left, exit_losses; the batched bound of a program the kernel
does not run); the design commitment that adaptive locks lend (a model
as of 2026-11-16); naming.lean's and walk.lean's theorems as of the walk
before links. New: "Status, as of 2026-11-16" (what runs, what is
emitted and what is trusted hand-written C, the models that emit
nothing, INTR_OFF_MAX's figure, the gaps in progress: F4e, G8b, e1, q1,
t1; not started: X12d, v7c), and own-machine virtq.lean and
random/wlang.lean in "Models and proofs". PLAN.md: a sentence in the
Status line for the two days; road item 18 (frames for a user-space
network stack, in part); G8's and G8a's sentences that said the emitted
lock lends, and w12's "(4) Nothing emitted carries the walk", dated
against G8r. Stale INVARIANTS.md lines found, not edited (their
owners'): concurrency/INVARIANTS.md, Definitions, "Adaptive lock: ...
Blocking lends the waiter's effective priority to the holder", while the
kernel's lock lends nothing since G8r ("Priority is lent" says so). Also
outside INVARIANTS.md, not mine: time/ccb.h's comment "by deadline"
(X12c's (5)). Commit: 5965896.
X12 (not started; the owner's "batching as a responsiveness
improvement", for real-time applications). Each masked loop does a
fixed amount and leaves the rest: the pass's drain takes at most a
batch and re-arms; the callout's walk, the requeue and the kick
unmask between batches; thread_exit's push is bounded without the
cap. INTR_OFF_MAX then does not grow with THREADS_MAX. Four proved
programs change; cut into grains when X11d is in and says which
term of the bound is largest.
X10 (on the owner's question of 2026-11-15, "How hard is binding
INTR_OFF_MAX? Or can we just prove it exists?"; smaller model;
taken, 2026-11-15; done the same day; a survey, no Lean and no C
changed). Every stretch the kernel runs
with interrupts masked, as a table in this paragraph: for each, the
file and lines (the trusted asm and C that mask and unmask, hal's
entry and exit paths, each stub, each core-lock class that masks,
the scheduler's own stretch, the cross-call's push window and
masked poll, boot); whether a model has it (which module, which
set of masked pcs); whether a theorem bounds it and in what unit
(the CPU's own steps, awaited steps of other CPUs, a symbolic
constant: wakelist_irq's stub_ranked, runqueue2_bound's and
kva_region_step's section_bounded, xcall2_call's call_bounded);
what the stretch waits on while masked (a core lock's holder, a
cross-call's targets), since a bound on such a stretch is only in
other CPUs' steps; and whether anything states that the stretch is
masked at all. Then, from the table: what one definition of
INTR_OFF_MAX as the largest of those bounds would be, which
stretches have no bound yet and what each would cost by which
existing method, and what stays trusted whatever is proved (the
list being complete; a model step being a bounded number of
instructions). The coordinating session answers the owner from it.
The survey (2026-11-15, from the sources; nothing built). Units:
own = the CPU's own model steps; aw = awaited steps of the CPUs
waited on; "in X" = a theorem of something that contains the stretch,
not of it. Every row is from grep of cli, sti, pushfq, iretq, sysretq,
intr_disable, intr_set, intr_wait and the gates over all C, headers
and asm outside test/ and user/, then reading each site.

     # stretch: where (masks .. unmasks)
       model | bound | waits | loops
    -- entry and exit ------------------------------------------------
     1 gate entry: the IDT's interrupt gates clear IF (hal/idt.c:11,
       33) .. `call intr_dispatch` (hal/entry.S:33-1328, emitted)
       entry.lean, IF clear in the frame's rflags (frame_built); no
       masked set | kernel_path, user_path: entry and exit asm within
       64 entry.lean instructions, each C callee one step: the asm
       only | none | none
     2 interrupt exit: after intr_dispatch, sched_irq_exit, for ring
       3 user_return_prepare, the pops, iretq restoring the frame's
       IF (entry.S:1329-1354; hal/user.c:98-125; proc/signal.c:
       209-234) | the asm in entry.lean's 64; user_return_prepare
       and proc_return_to_user trusted C, no model; fpu_entry.lean
       has fpu_user_return between labels "cli" (51) and "leave"
       (54), a label and no mask set | asm only, as 1 | none masked:
       a signal's take, a park or an exit unmasks first (user.c:106;
       signal.c:217-231) | proc_return_to_user's for(;;) unmasks on
       every pass that goes round, so a masked segment is one pass's
       tests; space_switch, FXRSTOR and wrmsr are straight-line
     3 syscall entry: SYSCALL, IF cleared by IA32_FMASK .. sti
       (hal/user_entry.S:44-70) | fpu_entry.lean labels "enter" (17)
       to "sti" (20); trusted asm | none | none | none, 23 instrs
     4 syscall exit: cli (user_entry.S:73) .. sysretq (99), or iretq
       through intr_return_user; sched_irq_exit and
       user_return_prepare inside | as 2, trusted asm | none | as 2
     5 user_enter, user_return_to: cli (user_entry.S:103, 133) ..
       iretq | none, trusted asm | none | none | as 2
     6 ring-3 fault: gate .. intr_set(true) in user_fault
       (hal/user.c:127-131), masked again at 139 and 145 into 2 |
       trap.lean routes (emitted), user_fault trusted | none | none
       | none
     7 kernel fault at a user-access site: gate .. uaccess_fixup ..
       exit (hal/trap.c:38-42) | trap.lean, uaccess_fixup.lean; no
       masked set | none | none | the table walk, i < n entries
       (uaccess_fixup.c:35), n the sites, fixed at link
     8 unexpected vector: printk masked (trap.c:49) | none | none |
       console's holder | the format; the UART's THRE poll per byte
       (hal/serial.c:64), a device
     9 never unmasks: panic (lib/panic.c:14-26), any other kernel
       exception (trap.c:43-46), the stop stub (hal/apic.c:93-97),
       boot.S's halt (143) | trap.lean panic_held; intr.lean
       cli_hlt_halts | none: no end by design | none | hlt for ever
    -- stubs, each inside 1 and 2 --------------------------------------
    10 tick: timer_handler (apic.c:66-71): tick_stub (time/tick.c:
       23-28), its sched_tick (scheduler/sched.c:265-271) and
       callout_tick_stub (time/callout_glue.c:71-76), maybe a
       handoff_post and the stub wake, then the EOI | tick.lean
       (write_where), its two calls prims; the wake is
       wakelist_irq.lean's stub (masked by its discipline) | the
       wake only: stub_ranked, STUB_WAKE_MAX = 14 own | none | none
    11 resched: (apic.c:74-79) two stores, EOI | none, sched.c
       trusted | none | none | none
    12 cross-call stub: xcall_drain (concurrency/xcall.c:19-41), EOI
       | xcall2.lean's stub level, masked by the discipline
       (xcall2_irq.lean) | in call_bounded's WAIT IPI n = IPI +
       2 H (n - 2) + 21 aw, H = 16, a handler one step | a pusher's
       window (row 28) on another CPU, for a PENDING link | the
       chain, at most n - 1 requests (one per other initiator); the
       PENDING spin; the TLB handler's loop, at most
       TLB_FLUSH_RUN_MAX = 32 INVLPGs (hal/mmu.c:246-254), trusted
    13 serial, keyboard: handoff_post (time/handoff.c:17-22) and EOI
       (serial.c:76-81, keyboard.c:179-184) | handoff.lean, the post
       one atomic step; the wake as in 10 | the wake only, 14 own |
       none | none
    14 spurious: nothing (apic.c:60-63) | none | none | none | none
    -- the scheduler and its masked callers ----------------------------
    15 a pass: schedule and sched_finish (scheduler/loop.c:23-125),
       masked by its caller (16); it ends in the thread switched to,
       at that thread's own unmask | whole2.lean, no interrupt in
       it; wakelist_irq's `masked` is the drain alone (pcs 18-26) |
       schedule_bounded: SCHED_MAX n = 899 + 954 n aw, for n <=
       NCPU = 4 and at most twelve threads drained; the pass itself.
       fpu_sync's FXSAVE (fpu_defer.lean) and ctx_switch (one step,
       S, axiom) are not counted | rq holders; a pusher's link store
       (spin_awaits: one stub wake over the pusher) | the drain, one
       trip per thread on the list: twelve in the model, in the
       kernel no constant (as many threads as were woken onto the
       CPU); the steal, at most nc + 1 rounds; the rq spin
    16 masked around a pass, straight-line unless said: interrupt
       and syscall exit (2, 4); sched_idle_loop to intr_wait's sti
       (sched.c:250-255; intr.lean wait_no_window); sched_yield
       (sched.c:260-262), sys_sched_yield (proc/sys.c:675-677);
       sleepq_block (scheduler/sleepq_prims.h:29-31) and sched_block
       (concurrency/turnstile_prims.h:19-21); handoff_loop's block
       (handoff.c:34-41; handoff.lean has the mask as state,
       masked_before_block); sleep_ticks (callout_glue.c:86-89, with
       row 20's callout_set before); preempt_enable
       (corelock_prims.h:36-40), which schedules masked when the
       count reaches 0 with need-resched, the end of every core
       lock's release and of sched_wake; thread_start's
       sched_finish (sched.c:84-86); thread_exit (threads/
       thread_life.c:18-46, emitted), masked to its final switch |
       no bound on any of these prefixes and suffixes | none but the
       pass's | thread_exit's CAS retry onto thread_zombies, ended by
       the other CPUs' pushes, no count
    17 make_runnable_here (sched.c:111-115): the wake CAS and the
       home enqueue, rq lock taken masked | loop_irq2.lean's arrival
       ("masked in the C where it enqueues here") | in work_bounded:
       WORK n = 47 + 53 n aw | rq holders | the rq spin
    -- core-lock classes (concurrency/LOCKORDER); acquire alone masks
       nothing: corelock.c is preemption only --------------------------
    18 rq: always taken masked (15, 17) | runqueue2.lean and
       whole2 | section_bounded (runqueue2_bound.lean): SECTION_MAX
       = 26 + 10 NPRIO own, the section itself; tenure_bounded (n +
       1) CORE aw, CORE = 53, the wait | the other holders | the
       levels, NPRIO
    19 sleepq: taken unmasked (sleepq.c, adaptive.c); masked only in
       its tail (the block's pass, row 15, to sched_finish's serve)
       and when a callout's function kicks (sleepq.c:261-283, under
       row 20) | sleepq.lean, turnstile2, adaptive_progress; no
       masked set | chain_tenure_bounded: (n + 1) CHAIN aw, CHAIN =
       19, for the turnstile chains only; sleepq.c's own sections
       none | the holder, itself unmasked and preemption off, so
       under stubs | sleepq_kick's retry while the thread moves
       queue; the requeue's loop over its counts
    20 callout: always taken masked (time/callout.c:34-68, 83-108,
       125-146) | callout.lean, the mask two prims of no effect |
       none (CALLOUT_MAX is a name) | the same CPU's lock held by
       another (cancel takes the armer's CPU's); sleepq under it |
       the list walk, one trip per armed callout on the CPU, no
       constant; run_due unmasks between callouts, so a segment is
       one function's run under the lock
    21 console: taken masked by boot, the AP's start and row 8, else
       unmasked (devices/console/printk.c:84-86) | none | none | the
       holder | the format; the THRE poll, a device
    22 kvaregion, kstack, tcache: taken unmasked, masked only in row
       30 (boot) | kva_region_step.lean section_bounded
       KVAREGION_MAX = 30 + 7 KVA_EXTENTS own; thread_alloc_step.lean
       section_bounded TCACHE_MAX = 8 own; kstack none | - | -
    -- short masks --------------------------------------------------
    23 preempt_disable (corelock_prims.h:27-29), thread_self
       (threads/thread_prims.h:37-39), thread_may_block
       (thread_alloc_unit.c:103-106), the sleeper's reads
       (boot/start.c:684-686): two loads and a store | corelock.lean
       has preempt_* as prims of no effect; the rest none | none |
       none | none
    24 the helpers: intr_disable, intr_set, intr_wait (hal/intr.c,
       emitted) | intr.lean, IF a field; Sec.inside_off (nesting) |
       disable_steps 3, set_steps 2, wait_steps 2 own: the ends of
       every row, not a stretch | none | none
    25 fpu_sync (hal/fpu.c:27-33, emitted), inside 15 |
       fpu_defer.lean, "masked from its test to its save", read |
       none | none | none
    26 the lock-order check (concurrency/lockorder.c:178-189,
       196-209, 228-232, 249-253), on by default | none, trusted C |
       none | none | at most CORE_DEPTH = 16 held locks
    27 mmu_init_boot's space_switch (hal/mmu.c:112-114), inside 30 |
       none | none | none | none
    -- the cross-call -----------------------------------------------
    28 push window: intr_disable .. intr_set (xcall.c:93-97), three
       instructions | xcall2_irq.lean masked pcs 21-24 | in
       call_bounded's ISSUE n = 19 + 14 (n - 1) aw; no theorem of
       the window | none | none
    29 poll: intr_disable .. intr_set (xcall.c:54-69) |
       xcall2_irq.lean masked pcs 34-48 | in call_bounded: FIN n =
       11 + H (n - 1) aw (fin_self, fin_other; POLL n = 7 + H (n -
       1) defined); no theorem of the poll alone | the pushers'
       windows | the chain, at most n - 1, as 12
    -- boot ---------------------------------------------------------
    30 boot CPU: cli (boot/boot.S:59) .. intr_set(true)
       (start.c:925): memory, the frame table, mem_selftest, the
       caches, the PIT calibration | none | none | console |
       every frame (frame_init); the PIT poll for one period T
       (hal/apic.c:123), a device
    31 each AP: cli (boot/trampoline.S:38) .. ap_start (hal/smp.c:
       91-101) .. sched_idle_loop's first intr_wait: per-CPU init,
       two printks, the first pass | none | none | console, and 15's
       waits | 15's

Thirty-one rows. With a theorem that bounds the stretch itself, or
something containing it: 1, 2 (the asm), 10, 13 (the wake part), 12,
15, 17, 18, 19 (chains only), 22, 24, 28, 29: thirteen, of which
only 18, 22 and 24 (24 the ends, not a stretch) are of the stretch
alone in own steps; 28, 29 and 12 are inside call_bounded, 17 inside
work_bounded, 15 in aw. With no model of the stretch: 3, 4, 5, 6,
8, 11, 14, 21, 26, 27, 30, 31 (twelve; 3 and 4 are in fpu_entry.lean
as labels only), and the C of 2 (user_return_prepare,
proc_return_to_user).

1. As one definition of the rows with a theorem, taking the largest,
   `def INTR_OFF_MAX (n : Nat) : Nat := max (max STUB_WAKE_MAX
   SECTION_MAX) (max (SCHED_MAX n) (FIN n))` is SCHED_MAX n = 899 +
   954 n for every n >= 1 (FIN n = 16 n - 5; SECTION_MAX = 66;
   KVAREGION_MAX is unmasked). Three things make it wrong as a
   bound. Units: SCHED_MAX and FIN are aw of several CPUs, the rest
   own. Composition: the masked stretch is a chain, not a row: an
   interrupt's longest is row 1 + a stub + row 15 + the switched-to
   thread's suffix (2 or 16) + iretq, so at least 64 + max(14, the
   cross-call stub) + SCHED_MAX n plus parts no theorem bounds, and
   a sleep_ticks prefix (20) or a callout's preempt_enable (16)
   puts an unbounded walk ahead of a pass. Instance: SCHED_MAX holds
   for n <= 4 and twelve threads.
2. No bound, and the method: 10, 11, 13 complete, 16's prefixes and
   suffixes, 25, 28 alone, 23: straight-line, a ranking as
   stub_ranked uses model/Progress.lean, programs of 5 to 25
   instructions each once their prims (sched_tick, callout_due, the
   EOI) are in the program; 28 is a section_bounded of 3. 12 and 29
   alone: a corollary of call_bounded's measure (fin_self,
   fin_other, the stub's W), aw, small. 20: section_bounded, a 60-odd
   instruction program, but only with a constant on armed callouts
   per CPU, which the kernel lacks, and aw for the sleepq under it.
   19's sleepq.c sections: section_bounded on sleepq.lean's program
   (large, windowed) plus a bound on the requeue's counts and the
   kick's retries. 15 beyond its instance: whole2_live's proof with
   the drain's twelve a parameter, true only with a cap on threads.
   16's thread_exit: call_bounded's aw method over the zombie push.
   2's C, 3, 4, 5, 6, 26: emit them (entry.lean's way, then a
   kernel_path count) or count by reading, an axiom line.
3. No model, so an axiom line, not a theorem: 3, 4, 5 (user_entry.S),
   6, 2's C and 11 (trusted C), 8 and 21 (printk, the UART), 9's
   stop and halt, 14, 26, 27, 30, 31; and inside modelled rows the
   prims: ctx_switch (S), FXSAVE and FXRSTOR, wrmsr, the EOI, the
   handlers' bodies.
4. Trusted whatever is proved: that the table is complete (a grep;
   nothing enumerates the masking sites, and the compiler emits no
   cli of its own); that a model step is a bounded number of
   instructions (the printer and the compiler, the prims one step);
   that aw becomes time: Fq, IPI_MAX, and the CPUs waited on being
   themselves in stretches this table bounds; the gate and the
   flag's facts (an interrupt gate clears IF, iretq and sysretq
   restore it, sti's shadow); that a stub does only the four things;
   devices (the UART's THRE, the PIT); and that rows chain only as
   16 says, the stretch crossing a switch into the thread switched
   to's suffix.
5. "It ends" and "it is this expression" are the same work for the
   straight-line rows and for the waits (rq, a PENDING link, a
   pusher's window, a holder): the Ranked proofs give the count, and
   an end needs the awaited CPU to move, which is the count. It is
   weaker, and provable without a count, for the loops whose length
   is finite in each state but has no constant: 15's drain (a
   finite chain, drain_takes), 20's walk, 19's requeue, 30's frame
   table. For those a uniform INTR_OFF_MAX is not merely unproved:
   without a cap on threads and callouts it is false. 9 never ends;
   30 is masked for a PIT period T and ends, so INTR_OFF_MAX would
   be stated from the first unmask, as the root's text does not yet
   say. thread_exit's CAS retry ends only if the competing pushes
   are finite, so neither without an argument.
P1's session, signal delivery's first landing being in (76231de,
2ef0fc7: the restore of a context handed back, the mask's writes,
the take), goes on in the same row (2026-11-12, 04:25 UTC): the
send's side in one program with the take (proc.c's sends, kicks and
cancels, and the fault's signal, emitted; each send met by one take
or one cancel as a theorem, not only on the simulator), and the take
under x86-TSO, for which model/DRF.lean's discipline wants a
thread's private words; the extension goes in a new model module.
Two more, the same way (2026-11-12, 03:25 UTC), both about items
written in the terminal row's entry of the proof backlog below, to
be read there: of its "DECISION FOR THE OWNER" (a waiting read and
new settings), the second option, as the reference kernel does, a
read keeping the VMIN and VTIME of its call (the terminal row's
session); and of its item marked FOUND and NOT MENDED, option (a)
as recommended there, assigned to M1's session, which has time/,
ahead of its other work.
Two rulings by the coordinating session in the owner's absence
(2026-11-12, 02:35 UTC; the owner may overrule, and the plan board
lists them; the first, the slab's, the owner has since CONFIRMED,
2026-11-12): the slab gains per-frame state in a side table of its
own (a count and a free list or bitmap per frame), so that a double
free and a pointer that is not an object's are detected and an empty
frame goes back to the frame allocator once; kmalloc and kfree keep
their interface, what callers may rely on only grows, no file of the
frame allocator's moves, and about half the slab's proof is redone
(K1's session; done the same day, emitted, the first slab's files
deleted: "Proof backlog", "The slab's redesign"). And a write to a pipe of at most PIPE_BUF bytes is
to be whole, as on Linux: today the file layer hands a pipe chunks
of SYS_WRITE_MAX = 256 bytes, each its own section, so two writers'
records can interleave; the file layer is to pass a pipe one chunk
of up to PIPE_BUF through a staging buffer of that size
(files/rw.lean's bound for stream pipes, and the dispatcher's
constant if it carries SYS_WRITE_MAX to that site), with a
differential test of two writers; M2b's session makes the edit to
files/rw* after the pipe is emitted, S1b's the dispatcher's constant.
P1's session, the loader's list being in (c74b971), has signal
delivery next (2026-11-12): proc/signal.c's bookkeeping and
rt_sigreturn's check of the frame a user hands back, emitted and
proved (a pending signal is delivered once; a blocked one stays
pending; SIGKILL and SIGSTOP are neither caught nor blocked; the
context restored by rt_sigreturn can name no privileged segment,
flag or address, whatever the frame holds; in, 2026-11-12:
arch/x86_64/hal/sigreturn.lean -> sigreturn.c,
`signal_frame_restore`, with `restore_user` for any context, an
instruction pointer below USER_TOP, ring 3's selectors, IF set, IOPL
0 and of the context's flags only Linux's FIX_EFLAGS, and
`write_checked`, a refused context changes nothing; user/t_sigret.c,
the eleventh differential program, twenty-one hostile contexts and
frames on which both kernels agree, the reference kernel having been
the oracle for two things the trusted C did otherwise: a context
whose cs, or with UC_STRICT_RESTORE_SS whose ss, is no user segment
dies with SIGSEGV where the old code forced the selector and went on,
and ID is the handler's, not the context's, with RF taken;
proc/sigmask.lean -> sigmask.c, every write of a thread's mask, with
`put_clean`, no value written has SIGKILL's bit or SIGSTOP's,
whatever rt_sigprocmask, a wait's mask, a handler's sa_mask or a
frame's uc_sigmask asks; proc/sigtake.lean with sigtake_step.lean ->
sigtake.c, `sig_take` and `sig_action_swap` under proc_lock's
specification on any number of CPUs, a set as a cell per signal:
the signal taken is pending and not blocked, the lowest, a thread's
own before the group's (`take_own`, `take_group`), none is passed
over (`take_none`), every write of a pending cell or a handler is by
the lock's one holder (`writes_locked`, `lock_exclusive`), no handler
is entered and no action stored for SIGKILL or SIGSTOP
(`outcome_handler`, `action_put`, `unblockable`), with
proc/sigtake_sim.py counting each send against one take or one
cancel. The first two are arithmetic on words, the bits kept or
cleared by remainders, the language having no bitwise operators;
proc/sigmask_sim.py compares them with the operators. Trusted still,
listed in arch/x86_64/INVARIANTS.md: the one-bit reads and writes of
a set's word and that under proc_lock they are the model's cells;
the frame's composition at delivery (hal/signal.c,
signal_frame_fill) and the nine reads and writes of the restore;
take_one's acting on the outcome, the stop, the death and the
restart of an interrupted call; proc.c's sends, kicks and cancels;
proc_fault_signal. Found on the way and mended (529781c): the
syscall entry's flag mask lacked NT, so a call made with NT set that
left by the interrupt return panicked the kernel; t_sigret's "nt").
P1's row, owed, in order (2026-11-12, the session winding down as
the owner asks; each grain is for one small session; a grain's
check decides it). Common to all: the module recipe is HACKING.md's;
proc/sigtake.lean is the program, proc/sigtake_step.lean its proof
(seventy pcs by `plain_pc`, seven by `held_store`, sixteen by name);
adding instructions before the program's end moves pcs, and every
pc in `Loc`, `CpuOK`, `holdsA`, the `st<N>` theorems, the site
theorems and proc/sigtake_sim.py moves with them: renumber by a
script, not by hand, then run the simulator, then `lake build
sigtake_gen`.
G1 (smaller model, alone): the sender's slot as modelled words. (done, 105d81a)
Files proc/sigtake.lean, sigtake_step.lean, sigtake_prims.h,
sigtake_sim.py. Add words `gf[sig]` and `tf[t * 65 + sig]`; in
`takeS` make the two clears calls whose bodies load the slot into a
local `fr` and then store 0 (texts `sig_thread_take(t, sg, out)` and
`sig_group_take(p, sg, out)`, the prims copying the slot to
out->from; `sig_take_sender` then only records out->sig). Statement:
at each clear, `fr` is the slot's content, under the lock
(`writes_locked` extended to the slot's pcs). Imitate `lpd_o`. Check:
simulator, build, differential test.
G2 (smaller model, after G1): the sends emitted. (done, 6b7818e: post_group_slot and post_thread_slot proved; the simulator also checks that a take hands out the sender the raising send wrote; diff test PASS) Same files and
proc/proc.c (P2's file: replace only post_signal's four lines that
note the sender and set the bit, kill_thread's four, and
notify_parent's three; say so to the coordinating session first).
Bodies `sig_post_group(p, sig, from)` and `sig_post_thread(t, sig,
pid)`: load the cell; if clear, store the sender's slot (any word);
store the cell 1. They replace the test program's two inline stores
of 1. Statement: a slot is written only while its cell is clear and
the lock is held. Imitate `actionS` and its `action_put`. Check: as
G1, and proc/sigtake_sim.py's counts still balance.
G3 (smaller model, beside G2): the fault's signal. (done, c4e7c47: sig_fault_action emitted, proc_fault_signal calls it under the lock; fault_handled and fault_reset proved, writes_locked gains the reset's pc; 118 pcs; the simulator checks both and its fblind mutation fails; diff test PASS, t_fault's 59 lines agree) Body
`sig_fault_action(t, p, sig, out)` for proc_fault_signal (proc/
signal.c): load the handler and the mask's cell; handled when the
handler is neither SIG_DFL nor SIG_IGN and the signal is not
blocked; then copy the action out and reset the handler on
SA_RESETHAND, as `takeS`'s last branch does. A new op of the test.
Statement: handled only for a handler's address and an unblocked
signal, never SIGKILL or SIGSTOP (from `unblockable`). Check: build;
user/t_fault.c and t_abi's signal lines in the differential test.
G4 (larger model, or a careful smaller one; after G2): each send is
met by one take or one cancel, as a theorem. No ghost instruction is
needed: in a new module proc/sigtake_count.lean define counters
beside the run (`ReachC`: a state and three maps raise, take,
cancel by cell, stepped by the pc: a send's store that finds its
cell 0 raises, sig_take's clear takes, the cancel's store that finds
it set cancels), prove `ReachC s c -> Reach prog (init n) s`, a
lemma giving `(step prog s k v).g` at each pc (by `pc_cases` and
simp, as the step theorems open the step), and then, by induction,
`c.raise x i = c.take x i + c.cancel x i + (if s.g x i = 0 then 0
else 1)` for x "gp" and "tp". `take_own` and `take_group` give that
a take's cell is set. The simulator already checks this statement
(its `cnt`). Needs the larger model only for the per-pc memory
lemma's shape; the rest is by imitation.
G5 (larger model: a new model module): sig_take under x86-TSO.
model/DRF.lean's `Discipline.plain` wants every plain store to be to
a word the lock protects; the test's store of a mask cell (pc 10) is
to the thread's own word, outside the lock. In a new module (do not
edit DRF.lean; read model/Havoc.lean and model/SwitchRun.lean
first) extend the discipline with private words: a name and an
index a CPU alone reads and writes (`mk` at `cpu * 65 + s`), whose
buffered stores only that CPU's loads see; prove the drained view
reachable under SC as `drf_tso` does; then proc/sigtake_tso.lean as
proc/proc_table_tso.lean. Check: build with no sorry.
G6 (smaller model, any time): what is cheap of the rest. (done, e7c98a9 and b12e158: NT kept, restore_user says NT is the calling frame's, t_sigret's nt line "nt 1" on both kernels; sigmask_block(t, amask, flags, sig) decides SA_NODEFER in the Lean, block_defer and block_nodefer; no differential test sets SA_NODEFER, so that branch is proved and simulated, not run) The handler
mask's operand (`a->mask | SIGBIT(sig)` unless SA_NODEFER, in
enter_handler) as one more emitted line of proc/sigmask.lean's
`blockS`, the union and the bit being trusted prims; and NT kept
from the calling frame at rt_sigreturn as Linux does (DECIDED by
the owner, 2026-11-12: match the reference kernel; one `keep
"cur" "RFLAGS_NT" 16384` in arch/x86_64/hal/sigreturn.lean, whose
proofs regenerate by the pattern of `k11`; then delete the
difference from syscall/ABI.md and add NT to t_sigret's "nt" line).
Check: build, proc/sigmask_sim.py, t_sigret on both kernels.
Not grains, trusted and listed: kick_threads and the thread list
(P2's tree), the stop and the continue, take_one's acting on the
outcome, the frame's composition. Of the loader, from before: the
SIGBUS page past a file's end (with memory objects, V1's), a proved
bound on the loader's loops, pack_str and exec_into emitted.
The terminal's row
continues in a successor session, F3c, the first having reached its
context limit (devices/tty: the lock, wakeups, the interrupt side).
A third, F3d, has it since 2026-11-12, F3c having stopped at a
boundary: tty_read, tty_poll and tty_ioctl emitted beside tty_input
(devices/tty/tty_rw.lean, one program of the four), then down the
row's "Owed, in order".
Lending's critical path is split again (2026-11-12, 01:20 UTC; B1's
session had stood idle two hours with the levelled turnstile drafted
and unproved): B2's session, its second-family work done (cfcdbab),
has the levelled turnstile, as a second family beside the first by
expand and contract (concurrency/turnstile2*: the queue by priority
level with a head and tail per level, tprev and tpri per thread, the
wake taking the head of the best non-empty level, and
turnstile_change_pri; then its _step, _fifo and _tso, the names
turnstile_step.lean exports kept: chain_exclusive,
wake_finds_blocked, ownership, active_named, fifos, pop_unlisted,
pop_exclusive, leaves_by_pop, and the per-lock membership as a
function of the state with the count the sum over levels); B1's
session pushes its draft of that program as a checkpoint if it still
has it and then has the walk (concurrency/lend_walk*: hand over hand
in ascending chain index, at most two chain locks held, the requeue
called under one), written against turnstile2's program and
lend.lean's counters.
The draft is in (2026-11-12, B1's session, a checkpoint):
concurrency/turnstile2.lean is the program and its listing, 124
instructions, and turnstile2_sim.py checks the queue's structure on
random schedules; no invariant and no theorem yet. The simulator
found one thing the draft had wrong: the woken thread swaps
turnstiles only if it is the one whose turnstile the lock is using,
which with levels is no longer always the thread woken. Also in the
program and for the proof to discharge: the scans load a level's
head with no bound test, so `q < NPRIO` at each load is the
invariant's; `on`, the lock a thread is enrolled on, is a ghost
word.
The walk's program is in too (2026-11-12, B1's session, a
checkpoint): concurrency/lend_walk.lean, 188 instructions, no plain
store, with lend_walk_sim.py; no invariant and no theorem yet. The
walk keeps its caller's chain lock to the caller's sleep and holds
at most one more, the hop's, released before the next is taken (so
lend_inherit and the requeue under it are called under one chain at
the first hop and two after). What the simulator settled, each a
failure before it was fixed: a blocker writes its `on` word before
it reads its own effective priority and a lender adds to the counts
before it reads `on`, so one of the two sees the other; and
lend_inherit can refuse, when the turnstile still lends to an owner
that has cleared the owner word and not reached its lend_waive and
another thread has taken the lock, so the walk waives and inherits
again. Checked on executions and owed as theorems: at most NLOCKS
hops; a chain is waited for only above every chain held, at most
two held; and, when no chain lock is held, a sleeper's level is at
most what its lock's turnstile lends the owner, an owner asleep is
queued at least at what it is lent, and so the owner's effective
priority read from the counts is at least the sleeper's level along
the whole chain. Its invariant (concurrency/lend_walk_inv.lean: the
chain locks by role, one ticket local serving two chains; the rank
facts; the pinned owner) is proved of every reachable state
(2026-11-12, lend_walk_step.lean, 188 instructions, `inv_reach`),
and from it, under SC and under x86-TSO: `lock_order` (a chain lock
is waited for only above every chain lock held: no deadlock by the
ranks), `two_chains`, `hop_bound` with `hop_up` (fewer than NLOCKS
hops), `chain_exclusive`. What a hop leaves is proved too
(lend_walk_cover.lean, a second invariant beside the first):
`hop_lends` (done with lend_inherit at a lock, and while it holds
that lock's chain, the turnstile lends to the owner the walk read,
at a level at least as good as the walker's), `hop_owner`,
`second_inherit_accepts` (at most one refusal to a hop),
`own_lent` (the caller's own lock stays lent to its sleep) and
`lends_to_owner` (at every instant a turnstile lends to its lock's
owner or to a releaser on its way to stop the lending). And the
lending is counted in this program (lend_walk_count.lean, a third
invariant: lend.lean's equation over the locks' turnstiles):
`walk_counts`, `lends_counted`, `epri_covers`, and `hop_covers`
(when a hop is done with lend_inherit, the owner's effective
priority computed from the counts is at least as good as the
walker's level). Owed of the walk: that the scan inlined in the
block path returns that effective priority (lend_scan.lean's
theorem, of this program); and the cover with no chain lock held,
which waits on the release: the test's is lend_waive and wake all, and
the release provisionally chosen by the coordinating session
(2026-11-12; CONFIRMED by the owner the same day, b93a2f2:
lend_return, wake one, the releaser lending the best level left)
changes `lends_to_owner` by a
third case, a thread popped and not yet owner. The proof assumes of the world around the
walk what its test does: the woken thread's `on` word is cleared
before it runs on (turnstile2_inv.lean's WakeCleared and AwakeOff
discharge that at composition), and a thread is enrolled only under
its lock's chain (OnUnderChain, MoveEnrolled).
The release gives back with lend_return(ts, self), not
lend_waive(ts) (2026-11-12, row B1b: concurrency/lend.lean, lend.c,
lend.h; pcs 54 to 68 of the record's test, the count ahead of the
words at pc 65, under the same invariant and x86-TSO form). The
releaser cleared the owner word before it took the chain lock, so
by then a barger may own the lock and a blocker have made the
turnstile lend to it; lend_waive would end that loan with its
sleepers asleep (concurrency/lend_return_sim.py; --waive shows it).
lend_waive stays for the walk, which waives a stale loan before it
inherits. Nothing calls either yet. CONFIRMED by the owner
(2026-11-12, b93a2f2, and again to row B1b's session with the two
caveats below put to them): with a release that wakes one, the
sleepers left behind lent to the releaser and not to the lock's next
owner, so the releaser lends the
turnstile's best waiting level to the thread it wakes, and every
lender lends the turnstile's best level and not its own; "Priority
is lent" would then read: while a lock has sleepers its turnstile
lends its best waiting level to the owner or to the thread woken to
take it, except from a barger's taking to that woken thread's walk.
adaptive.lean is not edited for it before turnstile2's step theorem
is in. That course on executions
(concurrency/lend_release_sim.py, one lock, five threads): the cover
holds at every step in the form "while the lock has sleepers its
turnstile lends, at least at the best waiting level, to the owner,
to a thread in transit, or to a releaser between its two steps";
the releaser's own lend_inherit is refused where a walker lent to a
barger first, and it must then do nothing (--waive: it takes the
owner's loan); a blocker must lend the turnstile's best level
(--own fails the level); a blocker is refused at most once. Two
things it counts and the wording must own: the transit window, in
which a barger owns the lock unlent; and a loan with no sleeper
left, the popped thread keeping the level it was lent for sleepers
woken since, until it releases or blocks.
The walk under the provisional release is begun as a second family
(2026-11-12, B1's session, a checkpoint): concurrency/lend_walk2.lean,
the program and its listing, 259 instructions, no plain store, with
lend_walk2_sim.py; nothing proved of it yet, and lend_walk*.lean
stays until it is. The release gives back its own loan
(lend_return), pops the best sleeper, lends it the best level left
and wakes it; take is a loop. Three things more
(CONFIRMED by the owner, 2026-11-12, with the release;
lend_walk2.lean's header has
them at length), found on the finer model: (1) a blocker gives back what the turnstile lends it when it
enrols (a thread in transit that lost the lock; without it the walk
reads itself as inheritor and asks for the chain lock it holds);
(2) at a lock with no owner the walk lends to the thread the
turnstile lends to (a sleeper raised while the lock is free is
otherwise left above what the thread in transit is lent, for its
whole tenure); (3) the walk lowers its level to the lock's best
waiting level and carries that on (the simulator does not fail
without this one). Its invariant is stated
(concurrency/lend_walk2_inv.lean, unproved, every clause checked by
the simulator): the first family's, with one predicate for whom a
turnstile may lend to (`Cand`: the owner, a releaser not yet through
lend_return, a thread in transit) and that a popped thread stays
asleep until its popper wakes it (`Popped`). `inv_step` is proved
(2026-11-12, lend_walk2_step.lean, all 259 instructions, a
checkpoint) with one hypothesis left for the cover: that a turnstile
lends only to a candidate, which the walk reads at one instruction
(the inheritor of a free lock). The cover is ported and proved
with it (lend_walk2_cover.lean, `reach`: the two invariants of
every reachable state), and from them, under SC and x86-TSO:
`lock_order`, `two_chains`, `hop_bound`, `chain_exclusive`,
`wake_finds_blocked`, `hop_lends`, `second_inherit_accepts`,
`own_lent`, and `lends_to_cand` (a turnstile lends to the owner, to
a releaser that has not yet given its loan back, or to a thread in
transit). The counts are ported too (lend_walk2_count.lean:
`walk_counts`, `lends_counted`, `epri_covers`, `hop_covers`, with
the count sites of lend_return and of the release's lend_inherit).
Owed: the cover with no chain lock held (sleepers on a lock and no
section open on it: its turnstile lends, at a level at least every
sleeper's; the simulator checks it), and that the scan inlined in
the block path returns lend.lean's `best`; then the first family
(lend_walk*.lean) is deleted.
B1's row (the walk), Owed, in order (grains; each is one session's;
w1, w2 and w3 can run side by side, w4 follows w3, w5 follows w4, w6
waited for the owner, who has confirmed the release (2026-11-12,
b93a2f2): the second family is no longer provisional, and w6 is open
to a smaller model's session once the gate is green without the
first family):
w1, by imitation, a smaller model's (done, 2026-11-12, c95cfa9). The simulator's must-fail
variants, which today exist nowhere on main. In
concurrency/lend_walk2_sim.py add three options that edit the
program after load_prog and must each end in a failure: `noreturn`
(replace pcs 36 to 43, the block path's lend_return, by jumps to
44), `noinherit` (make pc 62, `o = inh[x]`, load from a word that
is always 0) and `ownlevel` (replace pcs 72 to 82, the walk's
turnstile_best, by jumps to 83; this one is expected NOT to fail,
and the option then reports the count of quiet states in which a
turnstile lends below a sleeper, which needs the check `A:` turned
into a counter). Imitate concurrency/lend_release_sim.py's `--own`
and `--waive`. Decided by: `python3 concurrency/lend_walk2_sim.py
60 n=4 stall=0.01 noreturn` fails with the lock-order message,
`noinherit` with `A:`, and the plain run still passes; the header
says so. What the runs showed (2026-11-12): `noinherit` fails with
`A:` and the plain run passes, as stated; `ownlevel` holds every
check and counts 0 quiet states below a sleeper; `noreturn` fails,
but first at the cover's clause (a turnstile lending to the blocker
itself, no candidate), from which the lock-order failure follows:
the option `noinv` (lend_walk2_inv's checks off) shows that, same
seed, "chain 1 wanted under [1]". The header says so.
w2, by imitation, a smaller model's (done, 2026-11-12, 568501b). The scan inlined in the block
path returns lend.lean's `best`. New file
concurrency/lend_walk2_scan.lean importing lend_walk2_count: carry
concurrency/lend_scan.lean's `scan_bounds` and `scan_covers` from
lend.lean's pcs 42 to 53 to lend_walk2's 45 to 56 (same body,
`Concurrency.Lend.scan`; the locals are t, b, q, bk, ln, r; here
t = self). lend_scan.lean's proof is by induction on the run with
what the scan knows at each pc (`J`, `scan_J`); it uses lend.lean's
`back_le_lent` and the monotonicity of the two words, which here
come from lend_walk2_count.lean's `Cnt` (every write to `lent` and
`back` is a fetch-add: state and prove `words_step` for this
program first, as lend_scan.lean does). Decided by: `lake build
concurrency.lend_walk2_scan`, no sorry, axioms pinned, zero
warnings. What landed (2026-11-12):
`scan_bounds`, `scan_covers`, `scan_bounds_tso`, as lend_scan.lean
states them, and `scan_self` (the scan's `t` is CPU k's thread
k + 1). Two facts came otherwise than by imitation, neither an
invention: `words_step` is proved by a check of the program's text
(`prog_countsAdd`: every write to `back` or `lent` is a fetch-add),
not a case per pc; and lend_walk2_cover's `tSelf` gives t = self only
to pc 43, so a small invariant `TS` carries it over 44 to 56, again
by a check of the text (`prog_tsOK`). The statements are not
weakened.
w3, a smaller model's with care (done, 2026-11-12, 7429e49). The level clause on executions,
before any proof (HACKING: check on executions first). In
lend_walk2_sim.py check AT EVERY STEP, not only at quiescence, for
each lock b and each thread w with on[w] = b whose CPU is at pcs
58 to 174 (enrolled and its level written): if inh[b] is not 0 and
no CPU is in an exception window for b, then tepri[b] <= tpri[w].
Start with these windows and let the failures correct the list: a
CPU holding b's chain at pcs 33 to 133 with x = b or l = b (a
blocker or walker that has not finished lending at b); a walker at
162 to 164 with l2 = b (it has raised a sleeper of b and not yet
lent); a releaser of b at 192 to 252; a releaser that has cleared
b's owner word and not yet returned its loan (pcs 184 to 199, l =
b); and inh[b] a thread that is neither b's owner nor in transit
with the loan fresh (the stale cases `lends_to_cand` allows). Also
count, as the simulator does at quiescence, sleepers behind a
turnstile that lends to nobody. Decided by: 150 runs, n=4,
stall=0.01, every check held, and the final list of windows written
in the simulator's header by pc. What the runs showed (2026-11-12):
the 150 runs hold every check, the clause checked in 10.9 million
states, with two windows only: `lending`, a CPU holding b's chain at
58 with l = b or at 59 to 109 with x = b (the scan, the lend, and
the refused path's return of a stale loan); and `raised`, a walker
at 163 to 164 with l2 = b. Each fails when dropped (`drop=`). The
other starting windows (110 to 133, 33 to 57, a walker at 162, a
releaser at 184 to 252, the stale inheritor) never excused a state
alone (`probe`) and are gone, so w4's exceptions are these two.
Sleepers behind a turnstile that lends to nobody with no window open
(`unlent_step`) occur, always with b's chain held or a releaser
between its clear and its chain lock, never with neither: w5's
statement, on executions. And `ownlevel` (the walk's scan removed),
which holds at quiescence, fails this clause (`L:`, seed 2003): the
scan is needed for the clause, which is (a) of w4. `nolevel` turns the
clause off and gives back w1's results.
w4, the larger model's (done, 2026-11-13, 5b297d9): the exception list is design, and the proof
needs three frames that do not exist yet. State and prove the level
invariant, concurrency/lend_walk2_level.lean, a fourth invariant
beside Inv, Cov and Cnt, by lend_walk2_cover.lean's method (a
per-CPU structure by pc, a frame by chain exclusion, the windows of
w3 as its exceptions). It needs (a) the loop invariants of the
three scans: turnstile_best in the walk (pcs 72 to 82: p <= tpri[w']
for every w' below w with on[w'] = x) and in the release (221 to
231), and the pop (204 to 215: bq is the least such tpri, wk has
it); (b) that under a lock's chain lock the set of threads with
on = that lock only shrinks by a pop of the holder and grows by
nobody (lend_walk2_step.lean's `CpuOK.frame`, hypothesis `honl`,
is this for a releaser; the walker needs the same); (c) that
tpri[w] is written only by w before it sleeps (pc 57) and by a
walker holding the chain of the lock w sleeps on (pc 162, after
the check at 150 and 151 that on[o] is still l2). Decided by:
build, no sorry, axioms pinned; the theorem `level_covers`: of
every reachable state, for a lock b with no window open, a
turnstile that lends, lends at least every sleeper's level.
What landed (2026-11-13): concurrency/lend_walk2_level.lean, a
fourth invariant `Lvl` (the clause, with exactly w3's two windows,
and per-CPU clauses `LevOK`), proved with Inv and Cov (`reach3`);
`level_covers` as stated, `level_quiet` (no chain lock held on b
closes both windows), and `pop_takes_best` (the thread a release pops
is queued at least as well as every thread enrolled on the lock);
each under SC and x86-TSO, axioms pinned, no warning. Of the three
things named: (a) is `Scanned` with the loops' invariants, the
results standing to pcs 127 and 248, where the lends are; (b) and (c)
are one frame, `LevOK.frame`: under a chain lock a CPU holds, the
lock's inheritor, the threads enrolled on it and their levels are as
it left them, since a thread enrols holding its lock's chain (33), is
taken off under it (217) or clears a word already clear (174), and
tpri is written at 57 under the chain of the lock its writer enrols
on and at 162 under the chain of the lock its sleeper is on (`oOn`);
every other CPU's step discharges it by `Chains.one`. Not as the
grain expected: the clause needs neither the pop's invariant (proved
anyway) nor anything about the levels before a scan, since a window
closes with the turnstile lending to nobody (`inhNone`, lend_waive)
or at a scanned level. lend_walk2_sim.py checks LevOK's clauses (150
runs; four of them, stated wrongly, fail within ten). One edit
outside the grain's files: no Makefile built the lend_walk2 family
(it was checked only by a bare `lake build`), so concurrency/Makefile's
lend build line now names lend_walk2_scan and lend_walk2_level, which
import the rest, and the gate's `make` proves the family.
w5, the larger model's, after w4 ((1) and (2) done, 2026-11-13, b5a02f3; (3) checked, not proved): the cover with no chain lock
held, the theorem the row exists for. From Inv, Cov, Cnt and the
level invariant: when no chain lock section is open on b and no
releaser stands between its clear and its lend_return, (1)
sleepers on b and a turnstile that lends: the effective priority
(lend.lean's `best`, w2 connects it to the scan) of the thread
lent to is at least as good as every sleeper's level; (2) an owner
that is lent to and is itself asleep on b2 is queued there at
least at what b lends it (the walk's hop: `hop_lends` and the
exchange at 162); (3) sleepers on b imply b's turnstile lends, or
the lock is free with a thread in transit (the simulator's
`unlent_owner`, never seen in 2.5 million quiet states: this one
needs its own invariant, that a blocker that enrols behind an
owner always leaves the turnstile lending, and is the hardest).
State (1) and (2) first; (3) may be left as checked.
What landed (2026-11-13): concurrency/lend_walk2_hop.lean, under SC
and x86-TSO, axioms pinned, no warning. (1) is `quiet_covers`: with
no chain lock held on b and its turnstile lending, lend.lean's `best`
of the thread lent to, from any base, is at least as good as the
level of every thread asleep on b (w4's `level_quiet` and
`epri_covers`; the releaser's condition is not needed for it). (2) is
`lent_queued`, and NOT as stated above: a finding. "No chain lock
section open on b" does not give it. A walker standing at a lock that
is not its own lets go of that lock's chain at pc 136 and raises the
owner at 162 under the next lock's chain; in between, b lends the
owner a level it is not yet queued at, with no chain lock held on b
(`python3 concurrency/lend_walk2_sim.py 150 n=4 stall=0.01 hopquiet`:
seed 2046, step 42307, a walker at 137, lock 2 lending 0 to a thread
queued on lock 3 at 1). What is proved is the strongest true
statement the runs left: for ANY thread o that b's turnstile lends to
(owner or not) and that is asleep on a lock, tpri[o] <= tepri[b],
whenever no CPU is in `hopWin`, a walker at pcs 94 to 162 with x = b
(between its lend at b and its raise). `hop_travels` puts (1)'s
clause and (2) together: a sleeper's level has gone one lock up. The
proof is a fifth invariant, `Hop` (`reach_hop`), with an existential
witness: of a turnstile lending to an enrolled thread, the thread has
not read past the level lent in its scan of its own counts, or is
queued at least that well (`Direct`), or a walker that lent at that
level is on its way to raise it (`HopWit`). It uses Inv, Cov, Lvl
(which gained two clauses, the level read of the sleeper a walk is
about to raise), Cnt (a turnstile that lends is counted) and w2's TS.
Whether the window matters to the release is the owner's to weigh: it
is the walk's hand-over-hand shape, closed by holding the first
lock's chain until the second is held (lock order allows it: the
chains ascend, and a blocker already holds two), at the price of a
third chain lock held by a walker at its second hop; nothing is
changed here.
(3) is left as checked, with its invariant written down and checked
at every step (lend_walk2_sim.py, `check_unlent`, failures `U:`; 150
runs hold). Statement: a lock b with a thread enrolled on it has a
turnstile that lends, or a releaser of b is between its clear of the
owner word and b's chain lock, or a CPU holding b's chain is in a
window (a blocker of b at 33 to 58; a walk standing at b at 59 to
122; a releaser of b at 192 to 242). So with no chain lock held on b
and no releaser clearing, sleepers imply the turnstile lends: the
"free with a thread in transit" case of the grain does not arise
without lending (`unlent_free` is 0 because a release that leaves
sleepers lends to the thread it popped). The per-CPU clauses a proof
needs, each checked: `busy`, a blocker that lost the compare-and-swap
under its chain (26 with old not 0, 33 to 60) has a lock that is
owned or whose releaser is clearing, and that releaser cannot go on
while the blocker holds the chain; `clr`, a walk that found neither
owner nor inheritor (61 to 70, and at its own lock to 167) has such a
releaser; `hopc`, a walk arrived at a hop (59 to 62, not its own
lock) stands at a lock that lends or has such a releaser, from the
clause itself and the sleeper it raised still enrolled there (w4's
`oOn`, to be carried to 164 and 59); `tpB`, every level written is
below NPRIO, so a release whose scan returns NPRIO, or whose pop
finds nobody, leaves no thread enrolled. Owed: that proof (a sixth
invariant by lend_walk2_hop.lean's method, the witness being the
clearing releaser; `Chains.enter` is what says it cannot go on), and
then the row's theorem is whole.
w9 (on the owner's question of 2026-11-14, "is there a chance the
state of one or the other chain changes in that window"; smaller
model; the simulator only, no Lean, no C; done, 2026-11-14,
8ffeb3f). The other direction, on executions. Everything proved
and checked of the walk says a level
is at least as good as something (`level_covers`, `quiet_covers`,
`lent_queued`); nothing says a level is no better than something
warrants. Add to concurrency/lend_walk2_sim.py a check `exact`, off
unless asked for: (E1) a thread enrolled on a lock is queued at its
own base level or at a level some turnstile lends it now; (E2) a
turnstile lends at the queued level of some thread enrolled on its
lock. Find by the runs, as w4 and w5 did, the windows each needs (a
CPU holding the lock's chain mid-update), then run with the windows
excused and with a stall option that holds a walker between its
release of one chain (136) and its ticket for the next (144). Say:
whether E1 or E2 fails outside every window, with seed and step;
how many steps an excess lasts and what ends it; and whether the
same runs with the walker keeping the first chain until it holds the
second (a variant of the program text, as the file's other variants
are made) show none. The owner decides the walk's shape from that.
What the runs show (lend_walk2_sim.py, `exact`, `exact=count`,
`hold=P`, `keep`; the comment above check_exact). A thread counts as
enrolled once its level is written (on[w] set and its CPU at 58 to
174, as in the level clause): on[w] is written at 33 and tpri[w] at
57 under the chain, and nothing reads the pair in between. Three
windows, each shown needed by dropping it:
- `raising` (E2 of b): a walker that raised a sleeper of b at 162
  and has not yet lent at b (163 to 164 with l2 = b, 59 to 109 with
  x = b, not its own lock). Dropped: seed 2000, step 29429, pc 162.
- `hopping` (E1 of w): a walker that lent to w at x and has not yet
  raised w (99 to 162 with o = w), the hop's own window. It spans
  136 to 144, where no chain is held. The level is then WORSE than
  what w is lent, never better; the window excuses only that.
  Dropped: seed 2028, step 43301, pc 98.
- `counting` (E1 of w): a lender with t = w between its count of
  the loan and the turnstile showing it (92 to 93, 98, 121 to 122,
  127, 241 to 242, 247). A thread that blocks meanwhile reads the
  count and queues at the new level first. Dropped: seed 2150, step
  54621, pc 57, a walker at 92 (`300 n=4 stall=0.01 exact=count
  drop=counting`).
No release window is needed: no failure of either clause is ended
by a release's own lend.
E1 never fails outside every window: 0 in each batch below. E2 does,
first at `python3 concurrency/lend_walk2_sim.py 300 n=4 stall=0.01
exact`: seed 2000, step 38708, pc 217 (lock 1 lends 1 to thread 2;
nobody enrolled on lock 1; thread 3 in transit for it at level 1).
Every E2 excess has the same shape. It begins at a release's pop
(217) of the last enrolled thread at the level the turnstile lends,
while the turnstile lends to some thread other than the releaser:
one popped before and still in transit, one that took the lock
meanwhile (now the owner), or an owner that has cleared the owner
word and not yet taken the chain. The release's own lend is then
refused, or not made because nobody is left. In every such excess
the popped thread is in transit for the lock at that level. No E2
excess began with a walker between 136 and 144. Over all runs of a
batch (300 n=4 stall=0.01 exact=count), in steps, max and median:
to a thread in transit, 371 excesses, 5979 and 272; to the owner,
568, 1266 and 306; to an owner clearing, 421, 904 and 197. What
ends them: a blocker that writes its level equal to the lent level
(57: usually the popped thread enrolling again), the inheritor
giving its loan back (41 on enrolling again, 199 at its release), a
walker lending a better level (98), or a walker's waive of the
stale loan (109). A few lasted to the end of the run.
With hold=0.5 the batch is the same (1362 excesses, the same maxima
and medians within one step); the hold fired 2 times in 300 runs,
because the window exists only on a walk's second hop or later
(x not l), which NLOCKS = 3 makes rare (hop_steps, steps with a
walker in it, 5348 and 5545 per batch).
`keep` (the walker holds x's chain until it holds l2's; pcs 135 to
137 jump to 139, and nine instructions appended at 259 to 267 drop
x's chain after l2's ticket is served or before the walk ends; the
checks stated by the original's pcs are off, so it runs three chain
locks): E1 never fails outside every window; E2 the same as without
it (1360 excesses; 1356 with hold=0.5, which fired 3 times), with
the same shape and ends.
The default mix of n (300 stall=0.01 exact=count, with and without
hold=0.5) gives the same: E1 none, E2 704 and 710. NTHREADS is 4 in
lend_walk2.lean, so n=4 is the largest n the file supports. The
documented must-fail and must-pass lines give the same results
before and after.
w10 (cut by the coordinating session 2026-11-14 from w9's result;
done, 2026-11-14, 15b3856;
smaller model; the simulator only). w9's hold fired 2 or 3 times in
300 runs, because a walk's second hop is rare at NLOCKS = 3 with the
test's own choices: the window 136 to 144 was hardly exercised, so
"no excess began there" is thin. Make the second hop common: an
option that biases the simulator's choices (which lock a thread
takes next, and how often it blocks while holding one) towards
chains two locks deep, without changing the program text; report
how many times a walker stood in 136 to 144 with the hold, and of
those how many saw the thread it lent to leave and enrol again
meanwhile (count it: the thread's `on` word cleared and set between
the walker's 133 and 150). Then E1 and E2 as w9 ran them, with and
without `keep`, over enough runs that the window is entered with the
hold at least a thousand times. E2's clause counts a thread in
transit for the lock as enrolled at its level (w9 found every E2
excess had one), and reports what is left.
What the runs show (lend_walk2_sim.py, `deep`, `win`, `transit`; the
header's comment). The bias is the simulator's alone; the program
text is not changed. Each CPU has a role by its id: it starts at lock
id mod 3 + 1, with base level (id + 1) mod 4, so the last CPU, a
second starter at lock 1, is the best. With probability P = 0.98 a
thread takes its role's level (choose p) and, holding nothing, its
role's lock (choose l); holding one lock below 3 it nests to top + 1
(choose op, choose l); otherwise it releases until it holds nothing.
The scheduler does not pick a CPU spinning asleep while another can
step, and stalls a thread holding lock 3 alone 300 to 3000 steps at
pc 5. All four parts were needed: a walk goes on past a hop only if
the walker's level is better than the sleeper's (157), base levels
are drawn once a run, and a walker walks only when it blocks. The
hold is w9's at P = 1 (every walker at 142 with x != l is stalled
500 to 5000 steps).
Batches: `800 n=4 stall=0.01 exact=count transit deep hold=1`, and
the same with `keep`. Without `keep`, then with it:
- the window: entered (a walker at 133 with x != l) 12385, 12293;
  on to l2's ticket at 142, and so held, 1218, 1142 (w9: 2 or 3 in
  300 runs); of the held, o's `on` word cleared and set again
  between the walker's 133 and 150, 33, 15; of those, the re-read at
  150 equal to l2 (the walk goes on to raise o), 30, 15.
- E1 outside w9's windows: 7 excesses without `keep`, none with it.
  Each is a level better than every warrant, begun at 162 (the
  walker's raise), no walker in 136 to 144 as it began; they lasted
  max 1559 and median 321 steps; 6 were ended by a release's pop
  (217), 1 lasted to the end of its run. The first: seed 2125, step
  32162, pc 162, thread 2 on lock 3 queued at 0, base 2, lent
  nothing; it lasted 604 steps and a pop (217) ended it. Its
  history, traced: walker 4 (level 0) lent 0 to thread 2 at lock 2
  (98), read l2 = 3 at 133 and was held at 142. Meanwhile thread 2
  was popped from lock 3 (217) and left it (174), released lock 2
  (its loan given back), took lock 2 again and enrolled on lock 3
  again at its own level 2 (33, 57). The re-read at 150 matched
  (on = 3), and 162 wrote 0: a level lent at lock 2 by a loan that
  no longer stood. The other six were not traced.
- E2, as w9's clause: 721, 736 excesses, each with a thread in
  transit for the lock at the lent level, begun at a release's pop
  (217) as in w9; to a thread in transit 249, 267; to the owner
  283, 264; to an owner clearing 189, 205; max 1286 and 1195 steps.
  None began with a walker between 136 and 144.
- E2t (a thread in transit for the lock counts as enrolled at its
  level): 483, 488 left. All begin when that thread stops being in
  transit without yet being enrolled: it takes the lock (11: 269,
  273; or 25: 7, 8) and the turnstile still lends at its level,
  until its release (199), a waive (109) or a lend (98); or it enrols
  again (33: 207, 207) and is counted at its level only from 58,
  ended at 57 (182, 173 of them, to the owner) or later. Max 996 and 935
  steps. The first: seed 2001, step 18512, pc 11, lasted 68 steps,
  ended at 199 (with `keep`: seed 2003, step 9516, 16 steps, 199).
  None began with a walker between 136 and 144.
- `keep` changes E1 only: no excess in 800 runs (its 15 re-enrolled
  and re-matched passages raised none); E2 and E2t are the same in
  number, shape and end.
The simulator's documented must-fail and must-pass lines and w9's
batches (its 300-run batches with exact, exact=count, hold=0.5,
keep, and the default mix of n) give the same output before and
after the change.
w11 (cut by the coordinating session 2026-11-14 from w10's result;
done, 2026-11-14, 27d2d4f;
smaller model; the simulator only). A third shape of the walk, on
executions, beside the walk as it is and `keep`: `epoch`. A word a
thread counts its enrolments (one more at 33, under the chain). The
walker reads it with `on[o]` at 133 and again with the re-read at
150, and goes on to raise only if both are as they were; otherwise
it lets the chain go and ends its walk as it does when the re-read
differs. No third chain lock. The thought behind it, to be tested
and not assumed: a thread that enrols afresh scans its own counts
from level 0 (lend_walk2_hop.lean's `Direct`), so it queues at what
it is lent by itself and its own walk carries the level on; the
walker that lent to it need not. Made as `keep` was, a variant of
the loaded text. Run w10's batches (`deep hold=1 exact=count
transit`) with it: E1 outside w9's windows (w10: 7 without `keep`,
none with it), E2 and E2t, and every check the file has that still
applies (the level clause and the hop's above all: stopping the
walk must not leave a level worse than what is lent once the window
is past). Report the counts beside w10's.
What the runs show (lend_walk2_sim.py, `epoch`; the comment above
`if 'epoch'`). Nine instructions appended at 259 to 267, no pc of
the original moved, no third chain lock: 34 jumps to 259 (ep[self]
+= 1, then 34's own ts := l, back to 35), so the count goes up one
step after on[self] = l at 33, under l's chain; 103's target and
132's jump become 262 (e0 := ep[o], then 133); 151 jumps to 264
(e1 := ep[o]; to 152 if e1 != e0; then 151's own branch; else 152).
Restated, not switched off: every check stated by pc reads each CPU
at an appended pc at the pc of the original it stands for (259 to
260 at 34, 261 at 35, 262 to 263 at 133, 264 to 267 at 151); the
count of chain locks stays two.
Batch `800 n=4 stall=0.01 exact=count transit deep hold=1`; walk as
it is, `keep`, `epoch`:
- the window: entered 12385, 12293, 11767; held 1218, 1142, 1112;
  o enrolled afresh meanwhile 33, 15, 28; the re-read matched 30,
  15, 24. `epoch`: the new comparison ended 26 of the held passages
  (2 more than matched: their o enrolled afresh after the walker's
  read of ep[o] and its read of on[o]), and 454 walks in all
  (ep[o] differed at 509, 55 of them with the re-read differing
  too); the other 428 on a walk's first hop (x = l).
- E1 outside w9's windows: 7, 0, 0.
- E2: 721, 736, 637 (to a thread in transit 249, 267, 233; to the
  owner 283, 264, 242; to an owner clearing 189, 205, 162), each
  begun at 217 with a thread in transit at the lent level.
- E2t: 483, 488, 433, of the same shapes and ends as in w10.
No check failed under `epoch`: the invariant, the level clause,
LevOK, the hop's (`H:` and `D:`) and check_unlent held at every
step of that batch (hop clause checked in 24.3 million states), of
`150 n=4 stall=0.01`, of the default (16 runs), and of w9's
`300 n=4 stall=0.01 exact=count` with and without hold=0.5 and
`300 stall=0.01 exact=count` with and without it (E1 0 in each; E2
1301, 1306, 685, 689; the comparison ended 22, 22, 12, 12 walks).
`300 n=4 stall=0.01 exact epoch` stops at an E2 as w9's did: seed
2000, step 4827, pc 217, a thread in transit at the lent level.
The documented must-fail and must-pass lines, the default, w9's
batches and w10's two give the same output before and after the
change (the must-fail ones the same message; their tracebacks'
line numbers moved).
DECIDED by the owner, 2026-11-15: "Enrollment count it is." The
walk becomes `epoch`'s.
w12 (larger model; the owner's "lending change first", 2026-11-15;
done, 2026-11-15: 7a9103b, 278b7b0, 1364dd4, 3af0e0d; E1 stated and
checked, its proof owed).
The enrolment count in concurrency/lend_walk2.lean's program, as
lend_walk2_sim.py's `epoch` variant has it (w11's paragraph says
which nine instructions and which three jumps; no pc of the
original moves), then the family's proofs of the new text: Inv, Cov,
Cnt, Lvl and Hop, the theorems of lend_walk2_level.lean and
lend_walk2_hop.lean under SC and x86-TSO (the count is a new shared
word, exchanged or stored under its thread's lock's chain: say
where it falls in the TSO argument). New: the statement w10 showed
false of the walk as it was and w11 showed true on executions of
this one, E1: a thread enrolled on a lock is queued at its own base
level or at a level some turnstile lends it now, outside w9's
windows; stated first as the simulator's check has it, then proved,
or the strongest true form. `epoch` becomes the simulator's default
and the old walk a variant. Whatever emitted C carries the walk
follows the new text in the same landing; if no emitted program
has the walk yet (PLAN, "G8", the lending calls in adaptive.lean),
say so and change nothing emitted.
What landed (2026-11-15; 7a9103b and 278b7b0 the program and the
simulator, 1364dd4 the proofs, 3af0e0d E1 stated).
(1) The program. lend_walk2.lean has two listings: `prog0`, the
walk as it was (259 instructions, `prog0_eq`), and `prog`, the walk
with the count (268, `prog_eq`), which is `prog0` with 34, 132 and
151 made jumps, 103's target moved, and nine instructions appended
at 259 to 267, as w11's paragraph has them. No pc of the original
moved. Two things are not as `epoch` had them. The count's
fetch-and-add at 259 writes the old count to a local of its own,
`en`, not to `_`: `_` is a local `prog0` writes, and the proofs
read `prog` as `prog0` by dropping the count's state. And 4, the
test's `while (true)`, has a target never taken that was the end of
`prog0`, 259; it is now the first appended pc, harmlessly.
`prog_storeFree` holds of the new text as it stands: the count is
written by a fetch-and-add, a locked instruction, never by a plain
store, so the program still has none, a TSO run has empty buffers
and is the SC run of its instructions, and the count needs no
argument of its own under x86-TSO. It is incremented under its
thread's lock's chain (right after on[self] = l); the walker's two
reads of it are under x's chain and under l2's.
The simulator's default is `prog`, read from the file; `noepoch`
is `prog0` (and `keep` edits `prog0`). The header's must-fail and
must-pass lines were rerun and their figures corrected (each still
fails at the clause it is about, at another seed or step; `150 n=4
stall=0.01` passes, the level clause in 10.9 million states, the
hop's in 1.6 million, E1's invariant in 26.8 million). w10's seven
E1 excesses are reproduced by `800 n=4 stall=0.01 exact=count
transit deep hold=1 noepoch`, the first at seed 2125, step 32162.
(2) The five invariants and the six theorems, of `prog`, under SC
and x86-TSO: lend_walk2_epoch.lean (`four_reach`: Inv, Cov, Cnt,
Lvl; `ep_reach`: Hop with them; `level_covers`, `level_quiet`,
`pop_takes_best`, `quiet_covers`, `lent_queued`, `hop_travels`, and
each `_tso`). Their form: the per-pc proofs stay proofs of `prog0`
(namespace `Base`), and lend_walk2_view.lean reads a state of
`prog` as a state of `prog0` (`seen`: an appended pc at the pc it
stands for, 259 and 260 at 34, 261 at 35, 262 and 263 at 133, 264
to 266 at 151, 267 at 152; the count's word and three locals
dropped) and proves that a step of `prog` is, seen, no step, the
step of `prog0`, or `leave`: at 265 with the count changed, a
walker at 151 put at 152 though `m` is `l2`. That is the one step
`prog0` cannot make; each invariant has a lemma across it
(`inv_leave`, `cov_leave`, `cnt_leave`, `lvl_leave`, `hop_leave`).
So the statements are those of lend_walk2_level.lean and
lend_walk2_hop.lean with a CPU's pc read through `seenPc`, and one
is stronger. The hop's invariant as it stood is NOT kept by
`leave`: its witness, a walker on its way to raise the thread, is
the walker `leave` ends. The true invariant has the witness fresh
(the count of the thread as the walker read it, once it has), and
then `leave` never ends a witness; `Base.Hop` takes that condition
as a parameter (`True` for `prog0`). So `lent_queued`'s window is
narrower than `hopWin` (any walker at 94 to 162 standing at b). The
true window is `hopWit`: a walker that lent to that thread at b, at
or below the level b lends, at 94 to 133, or at 134 to 162 with the
thread still enrolled on the lock the walker read, and, once the
walker has read the thread's count (262), the count unchanged.
`lent_queued_pc` is the old statement, which follows.
Not carried: lend_walk2_scan.lean's run theorems (`scan_bounds`,
`scan_covers`) are of `prog0`'s runs; the scan's pcs are untouched
by the count and its invariant `TS` is carried, but a run of `prog`
is not a run of `prog0`. Owed, small.
(3) E1: lend_walk2_exact.lean states it from the simulator's
clause (`exact_failing`, `exact_windows`, `better`: enrolled, at
58 to 174, queued at the base or at a level a turnstile lends it
now, unless a lender is `counting` for it, or a walker is `hopping`
for it and it is queued no better than every warrant; w9's third
window, `raising`, is E2's). NOT PROVED. Landed as w5 left its
clause (3): the invariant it would be proved by, `Exact` (the
header says each clause and why it should be inductive), the
theorem that the invariant gives E1 (`e1_of_exact`), and the
invariant checked at every step by the simulator (`X.<clause>`,
on by default: it held in 26.8 million states of `150 n=4
stall=0.01` and 27.4 million of `200 n=4 stall=0.01 deep hold=1
exact=count transit`, where E1 had no excess and the comparison
ended 120 walks). It fails of `prog0` where E1 does (`noepoch
e1inv`, seed 2125, step 32162, pc 162: `X.queued`). `drop=counting`
shows that window is needed (seed 2055, step 36065). Owed: the
proof, a seventh invariant over `prog0` by lend_walk2_hop.lean's
method with `leave`'s lemma; it reads Cnt (a count read at 48 that
differs from `back` is a loan standing or one lowered since) and
Hop's witness.
(4) Nothing emitted carries the walk (so again since G8r: G8
printed turnstile.c with it on 2026-11-15, and G8r took it back
out the same day): adaptive.lean's block and
release make no lending call, no generated C has the walk's text,
and no Guarantees.lean row cites the family. Nothing emitted
changed. What G8 must now carry, beside the walk: a word in the
thread for its enrolment count (`ep`), beside the word that says
which lock it sleeps on; one locked increment of it in the block
path, right after that word is written and under the same chain
lock, before the turnstile is read; in the walker, a read of the
count of the thread it lent to before it reads which lock that
thread sleeps on (so before it lets go of the first chain lock), a
second read after its re-read under the next lock's chain, and the
raise only if the two are equal and the re-read matched; otherwise
it lets the chain go and ends, as it does on a mismatch. The model's
count is a natural number. An emitted word wraps, and the
comparison is then wrong only if the thread enrols a whole wrap of
times between a walker's two reads: G8 states that as its
assumption or bounds it. For the owner.
w13 (larger model; cut by the coordinating session 2026-11-15 from
what w12 and w5 left owed; done, 2026-11-15: 8c10498, ea565e1,
8286d6f. E1 as stated is FALSE of the walk, at the waive: a finding
for the owner; proved, of every thread no waive has taken a loan
from since it enrolled. w5's clause (3) proved as stated; with it
the row's theorem is whole, `cover_whole`). The walk's two unproved
statements, of
`prog`: E1's proof (lend_walk2_exact.lean's `Exact`, a seventh
invariant by lend_walk2_hop.lean's method with `leave`'s lemma,
reading Cnt and Hop's fresh witness), so that `e1_of_exact` gives
E1 of every reachable state under SC and x86-TSO; then w5's clause
(3), which waited on the walk's shape and no longer does (a lock
with sleepers and no section open has a turnstile that lends, or a
releaser is clearing: its invariant is written in w5's paragraph
and checked by the simulator's `check_unlent`), a sixth invariant
by the same method, the witness the clearing releaser. Each lands
on its own.
What landed, (1), E1 (2026-11-15). A FINDING first, the owner's to
rule on: E1 as w9 to w12 state it is FALSE of the walk, with the
count too. The cause is the walk's waive, not the hop. A walker
reads the owner of the lock it stands at (60) and, when the
turnstile lends to another thread, takes that loan away (109) and
lends to the owner it read. The owner word changes without the chain
lock (183, 11). Between the walker's 60 and its 109 the owner may
release and the inheritor, a thread in transit, take the lock, block
on a second lock, read its counts, find the loan standing and queue
at its level; the waive then removes the loan, and the thread stays
queued at a level nothing lends it, no lender counting for it and no
walker hopping for it, until it is popped. Found on paper while
proving `Exact`'s clause at the waive; no random batch reaches it
(the walker must stand between two instructions while three other
threads make some forty moves). The simulator's lines, a schedule
each (four threads, two locks, 907 and 908 steps, every other check
holding at every step; the comment above waive_schedule):
  python3 concurrency/lend_walk2_sim.py waive
  python3 concurrency/lend_walk2_sim.py waive=owed
(the second: the waive made before the thread enrols, its count, pc
110, after the thread has read `back`: the thread reads the loan as
standing). What the unwarranted level is: one the lock did lend, to
the thread that now owns it, while the thread at that level (the
waiving walker's own, or a sleeper's) waits for the lock still; the
walker then lends to the owner it read, which has released, and the
real owner is lent again only when a thread next walks at the lock.
Options, none taken here (the walk's text is the owner's): (a) leave
it, E1 being true but for a waived thread and the excess bounded by
the next walk at the lock; (b) the walker re-reads the owner word
after the refusal and lends to the inheritor if it is now the owner
(narrows the window to the instructions between that read and 109,
does not close it: the owner word is taken by a compare-and-swap
outside the chain); (c) a thread in transit takes the lock only
under its chain lock, so that a walk at the lock sees the owner it
will have (closes it; costs the fast path of a woken thread's
retry). Recommended: (a) for the release, (c) considered with G8.
Proved, the strongest statement the waive leaves, under SC and
x86-TSO, axioms pinned, no warning (lend_walk2_exact.lean):
`e1_run`, E1 holds of every thread no waive has taken a loan from
since it enrolled; `e1_unwaived`, so E1 at the end of a run that
leaves no thread so marked. A run carries its marks (`Run s W`,
`waived`: 109 marks the thread the turnstile lent to; a thread's own
33 clears its mark, unless a walker stands at 110 owing the count of
a waive to it). So the waive is the only way a queued level outruns
its warrants. The proof is a seventh invariant, `Ex`: w12's `Exact`
with each clause under "not waived", and what `Exact` lacked: that
the loan of a walker on its way to raise stands at the lock it lent
at while the thread stays enrolled and the count is as the walker
read it (`Stands`: this is where the count does its work for E1),
that a waive's owed count is to a waived thread (`owed`), two facts
of the count (`E0Le`, `Passed`), and the hop's invariant with a
narrower witness (lend_walk2_hopn.lean, made from lend_walk2_hop's
text: a walker at 95 to 98 has not lent and is no witness). New
modules lend_walk2_hopn.lean, lend_walk2_warr.lean (the invariant of
`prog0` with three parameters, and one frame lemma) and
lend_walk2_warr_step.lean (220 of 259 instructions by a table of the
text, 39 cases); lend_walk2_exact.lean is the instance for `prog`.
The simulator checks every clause, of the threads not waived
(`X.<clause>`): held in 26.8 million states of `150 n=4 stall=0.01`
and 27.4 million of `200 n=4 stall=0.01 deep hold=1 exact=count
transit` (174032 and 1955036 standing loans checked; no thread
waived in either: `e1_waived` 0).
What landed, (2), w5's clause (3) (2026-11-15). Proved, under SC and
x86-TSO, axioms pinned, no warning: concurrency/lend_walk2_lends.lean.
`lends_or_busy`: of every state the walk reaches, a lock with a
thread enrolled on it has a turnstile that lends, or a releaser of
it stands between its clear of the owner word and the lock's chain
lock, or a CPU holding its chain is in a window (a blocker of it at
33 to 58; a walk standing at it at 59 to 122; a releaser of it at
192 to 235 or 239 to 242). `quiet_lends`: so with no chain lock held
on it and no releaser of it clearing, a thread enrolled on it means
its turnstile lends. As w5 stated it, with one window narrower: a
releaser whose lend to the popped thread is refused (236) leaves
the turnstile lending, so 236 to 238 need no excuse. The invariant
is `Un`, a sixth of `prog0` kept by `leave`: w5's clauses (`busy`,
`clr`, `hopc`, `tpB`) and what the proof wanted beside them. `busy`
runs to 164, not 60: a walk that returns from a hop to 59 is still
a blocker of its own lock. `hop1` carries the clause from the raise
(162, where it is the clause itself of the lock the raised sleeper
is enrolled on, with `oOn`) over 163 and 164 to `hopc` at 59. A
release whose pop found nobody has no thread enrolled on its lock
(`noEnr`, from the pop's scan and `bq4`, `wPos`: its best level is
NPRIO while `wk` is 0), and `wkPos` says the thread a release lends
to is a thread. What says a clearing releaser cannot go on is not
`Chains.enter` but the first invariant of the state after the step:
at 188 the releaser enters the chain's section, and no other CPU
held that chain, or two would hold it there. The proof's shape is
(1)'s: one frame lemma, two tables of the text (the per-CPU
clauses; the four words and the windows), 44 cases most of which
need only one of the tables. lend_walk2_sim.py's check_unlent is
restated as the invariant is proved, and held in `100 n=4
stall=0.01` and `100 stall=0.01 deep hold=1`.
With it the row's theorem is whole. `cover_whole`, one statement:
with no chain lock held on a lock and no releaser of it clearing, if
a thread is asleep on it then its turnstile lends, and the thread
lent to has an effective priority (lend.lean's `best`, from any
base) at least as good as that sleeper's level: w5's (1) and (3).
w5's (2) is `lent_queued`, with its own window (a walker on its way
to raise the thread). The other direction is (1) above, and is true
only of a thread no waive has taken a loan from.
Not touched, and stale by this: lend_walk2_hop.lean's header still
says (3) is not proved (an edit there rebuilds the family; it
under-claims).
What G8 should read (for the coordinating session to put at G8):
"The lending calls in concurrency/adaptive.lean: lend_return(ts,
self) at release and in the block path after enrolment, the walk
with the enrolment count (w12's (4) says what the count needs in
the thread and where it is written and read), sched_requeue where
the walk changes a RUNNABLE thread's level; and the simulation from
adaptive.lean's abstract turnstile to turnstile2's bodies. Proved
of the walk as a model, to be carried to the emitted text
(lend_walk2_epoch.lean, lend_walk2_lends.lean, lend_walk2_exact.lean,
lend_walk2_scan_ep.lean): lock order, the hop bound, level_covers,
pop_takes_best, cover_whole, lent_queued, the scan's run theorems,
and e1_run. Before G8 writes the walk's statement, the owner rules
on the waive (w13's finding: a walker's waive on a stale owner read
can leave the new owner queued above every standing loan; options
(a) to (c) there): the statement G8 emits is the one the family is
proved of, so a changed waive is a changed `prog` and its cases
again. G8 states the count's wrap as its assumption or bounds it."
w14 (smaller model, by imitation; cut the same day; done,
2026-11-15, dacb467). The scan's run
theorems of `prog`: lend_walk2_scan.lean's `scan_bounds` and
`scan_covers` are of `prog0`'s runs and the scan's pcs are
untouched by the count; carry them to `prog` through
lend_walk2_view.lean's `seen`, or restate them of `prog`'s runs,
whichever is the shorter proof. New module beside the family.
What landed (2026-11-15): concurrency/lend_walk2_scan_ep.lean
(namespace `Scan`), `scan_bounds`, `scan_covers`, `scan_self` and
`scan_bounds_tso` with the originals' statements, of `prog`'s runs
from a state `prog` reaches. Restated, not carried through `seen`:
a run of `prog` with another CPU's `leave` in it (151 to 152 with
`m` equal to `l2`) is, seen, no run of `prog0`, and a scan can run
beside such a walker, so the originals do not apply to it. The
scan's own argument over `prog` needs only that pcs 45 to 56 are
`prog0`'s (`scan_text`, by the text), that every write to `back`
or `lent` is a fetch-and-add (`prog_countsAdd`), and Inv, Cnt and
`TS` of reached states, read back from `four_reach` through `seen`.
No emitted byte changed. Nothing owed.
w6, mechanical, a smaller model's (done, 2026-11-12, 7c8f99b), when the owner has confirmed the
release (PROVISIONAL until then): delete the first family
(concurrency/lend_walk.lean, lend_walk_inv.lean, lend_walk_step.lean,
lend_walk_cover.lean, lend_walk_count.lean, lend_walk_sim.py), their
five lakefile roots, and their lines in README.md and HACKING.md's
build table; rename nothing. If the owner chooses another release,
the second family is the one to change: its release is pcs 181 to
257 of lend_walk2.lean, and the per-pc proofs were made by a
generator (classify each instruction, close the common cases with
the macros at the head of each file, write the rest by hand), so a
changed release costs its own cases and the pc map of what follows.
Decided by: `make test`.
What landed (2026-11-12): the six files, five roots and their lines
deleted; nothing outside the family imported them, and no theorem
only they held (two_chains_tso, hop_lends_tso, lends_to_owner,
hop_owner) is relied on, w4 and w5 imitating the second family. The
second family's headers and lend_release_sim.py say CONFIRMED. Left
as they were (outside the grain): turnstile2.lean's and
turnstile2_inv.lean's docstrings still cite concurrency/lend_walk.lean
for the walk's order, and lend_walk2.lean's and lend_walk2_count's
headers still call the family the first's second.
How the per-pc files were made, for whoever continues: each of
lend_walk2_step, _cover and _count is lemmas, closer macros, then
one case per instruction in windows; write the cases to a scratch
file, compile it alone with `lake env lean` (two to three minutes),
read the leftover goals, and write only those by hand.
The invariant is stated (2026-11-12, row B2, the second checkpoint):
concurrency/turnstile2_inv.lean, definitions only, no theorem. The
witness is a list per turnstile and level, the forward chain from its
head at every instant; each other word may lag inside a chain lock
section, excused by the role the CPU there plays at its pc
(tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh,
emptyWin, sobjWin). turnstile.lean's `donor` (the head's word names
the lock's turnstile) is `carry` here: of a lock's sleepers and the
thread a CPU has in transit for it, exactly one has ts equal to the
lock's turnstile, and none for the one instruction of the swap. The
scans' bound is in CpuOK (tHead, tNone, scanLt, with the levels below
empty). The statements owed are there as definitions under
turnstile_step's names (ChainExclusive, WakeFindsBlocked, Ownership,
ActiveNamed, Fifos, PopUnlisted, PopExclusive) with WakeTakesBest.
turnstile2_sim.py's check_inv checks every clause under its name
after every step (40 runs: 3638 wakes, 1463 moves, 784 swaps, 2174
wakes of a last sleeper), and for every pc of every role that
dropping it fails a run, two aside (emptyWin at 111 and 118, where
another sleeper stands); pc 64 no run reaches (the wake's thread is
a head, so its unlink never goes through a predecessor);
it also checks first in first out within a level by a ghost stamp.
Its driver was changed so that a run does not end with every CPU
asleep (B1's ran 199 wakes in 40 runs). Owed, in order: the step
theorem (turnstile2_step); the named theorems; the order
(turnstile2_fifo: first in first out within a level; a sleeper at
position i of level p taken within i + 1 pops that find the better
levels empty; the per-lock membership as a function of the state);
the x86-TSO form; turnstile_wakers at the wake's pc, 91 here.
The program changed once since B1's draft, for the walk (2026-11-12,
row B2; 125 instructions): `on` is a real word per thread, written by
an atomic exchange, the first thing turnstile_block does after it
reads the current thread, and cleared by an exchange in the wake
after the unlink; and the level a blocker sleeps at is read inside
turnstile_block after that exchange (in the model a choice under the
call's text, `p = lend_epri(self, base)`), not passed in:
turnstile_block(l, b). The walk's argument needs that order (a
blocker says where it sleeps before it reads what it is lent). In
the invariant the blocker's own window is `enrolling` (its `on` names
the lock and it is on no list yet, pcs 18 to 29 and 31), under the
chain lock, so no mover sees it; the statement and the simulator's
clauses are at the new pcs (the wake's are unchanged, 48 to 92; the
move's are one higher; the block's link is at 29 or 31).
For the walk, stated in turnstile2_inv.lean and checked by the
simulator, owed as theorems with the rest: OnUnderChain (inside l's
chain section, on[t] = l means t is linked on l at the level tpri[t]
says, the holder's own windows aside: the blocker's exchange is made
under the chain lock, and turnstile2.lean's header says what breaks
if it moves out), AwakeOff (a thread not in its block has on = 0)
and WakeCleared (on[t] is 0 before the wake's compare-and-swap):
lend_walk.lean's test has the woken thread clear its own `on` in
place of these, to be discharged against them when the two are
composed. MoveEnrolled is the move's precondition kept through it.
concurrency/turnstile2_lem.lean (2026-11-12) begins the proof:
inv_init (the initial state satisfies Inv, so the statement is not
vacuous there), Inv.chainExclusive, and each role inside the chain
section. The step theorem proper is next, by window: the steps that
write no word of the structure; the block; the wake; the move.
First window in (2026-11-12): concurrency/turnstile2_fr.lean, the
frame (ListsOK.congr: two states that agree on the eleven words and
in every CPU's roles satisfy the lists' clauses together; CpuOK.same;
Inv.local), and concurrency/turnstile2_step.lean with a tactic for a
step that writes none of the words and crosses no window's edge
(t_local, t_branch) and the eighteen such instructions outside the
chain section proved with it (step_pre 4 to 7, step_spin 9 to 13,
step_sleep 40 to 44, step_tail 3, 46, 123, 124). The proof asked the
statement for three things, each added to turnstile2_inv.lean and to
the simulator: lChosen (the lock before its shift), st2 (what the
sleep's test read) and movSpin (a move's thread is asleep and
BLOCKED); and `sleeping` now runs to the thread's own store of
RUNNING (pc 45), so that leaving the sleep is one step, that store.
Second window in (2026-11-12): inside the chain section, the sixty
instructions and sides of branches that write no word and cross no
window's edge, each by the same tactic (step_14 ... step_121,
step_15_t ... step_104_f). For it the frame's RolesEq was loosened to
what ListsOK can tell (a role that only excuses may begin; the thread
in transit need agree only for a lock that names a turnstile and a
thread whose word names it), and the statement changed in form, not
in content, where the proof asked: every clause that equates a local
with a word reads "word = local" (two orientations made the
simplifier loop); prevStale is of a thread, not of 0; `below` runs
through the whole wake (54 to 85); the block's emptyWin and transit
take in pc 31; carry0 is asked of a lock that names a turnstile; new
clauses tsLoaded at 49, mOn at 96, qLtW (59 to 80). All checked by
the simulator. Left of the 125: the prologue (0 to 2), the ticket
(8), the releases (39, 122), the wake-up store (45); every
instruction that writes a word (block 17, 22, 23, 25, 27, 29, 31 to
33, 35, 37, 38; wake 62, 66, 68, 69, 71, 73, 74, 86, 87, 91; move
105, 107, 109, 111, 112, 114, 116, 118 to 120); and the twenty-one
local steps that need a fact of the whole structure (the scans'
advance 56 and 82, the loads 60, 85, 97, the window edges at the
branches 20, 28, 65, 72, 78, 81, 96, 99, 108, 115 and the jump 76).
Third window in (2026-11-12): concurrency/turnstile2_step2.lean, nine
of those twenty-one (the branches at 65 and 108, both sides; 78 not
taken; 96 taken; the jump 76; the load 97; 99 not taken), with a
tactic that takes the facts a step needs (t_localw, t_branchw), and
Inv.enrolled: from inside a lock's chain section and outside the
CPU's own windows, a thread whose `on` names the lock is on the level
its `tpri` says, of the lock's turnstile (on_under_chain, of one
state). New clauses, each in the simulator: ltsGone (74 to 76),
more76, onPop (the thread a wake unlinked names the lock until the
exchange that clears it); the frame's emptyWin may end where the
turnstile holds a sleeper. The other twelve followed in the same file
(56, 82, 60, 85, 20 not taken, 28, 72, 81 not taken, 115), on lemmas
that say one lock's turnstile is one CPU's (Inv.idx_own,
Inv.no_tailStale, Inv.no_prevStale), that a scan which found a level
empty is not at the last (Inv.scan_on), that the count is the total
outside its windows (Inv.cnt_total), and that an awake thread in no
CPU's hand does not name a lock's turnstile (Inv.awake_not_carrier).
Fourth window in (2026-11-12): concurrency/turnstile2_lock.lean, the
chain lock's own steps: the ticket (8) and the releases (122, 39),
by Inv.frame (Inv.local with the lock's three clauses left to the
step). For the block's release the frame was loosened: a linked
blocker goes to sleep in that one step (RolesEq.rAS, rSleepNew), its
place on a list read off the invariant (Inv.at39). The wake-up store
(45) followed, by a frame for a step that writes one thread's state
(ListsOK.congrS, CpuOK.sameS, Inv.frameS: what the lists' clauses ask
of states and of sleep is asked of the step; RolesEqL is RolesEq
without what it says of sleep). Left of the 125: the prologue (0 to
2) and the writes.
Also owed on this family, asked by the coordinating session for
lend_inherit's argument (the owner's working assumption for "sleepers
left behind at a release": the releaser lends the turnstile's best
remaining waiting level to the thread it wakes): the best waiting
level of a lock as a function of the state, readable under the lock's
chain lock (the scan the wake makes for the swap's partner), with its
theorem: it is the least level with a head, and after the pop the
best remaining.
B2's row, owed, in order, as grains (2026-11-12, at the wind-down the
owner asked for; one grain to a session; each ends pushed, with the
simulator concurrency/turnstile2_sim.py still passing 40 runs and
`lake build` of the family with no sorry). Where the family stands:
of turnstile2.lean's 125 instructions, every step that writes none of
the structure's words is proved (turnstile2_step.lean,
turnstile2_step2.lean), and the ticket, the two releases and the
woken thread's store of RUNNING (turnstile2_lock.lean). A step's
theorem has the shape `step_<pc>` (or `_t`, `_f` for a branch's
sides): from `Inv s`, its witness's `ListsOK s W` and `CpuOK` of
every CPU, and the pc, `Inv (step prog s k v)`. Grains T.1 to T.6
touch different instructions and can run side by side if each puts
its theorems in a file of its own (turnstile2_w<n>.lean) and leaves
turnstile2_inv.lean's statement alone; a grain that finds a clause
missing adds it to turnstile2_inv.lean and to the simulator first,
alone, and says so here.
T.1 (done, 2026-11-12, d826db6; step_91 under one hypothesis, a
clause owed), the two other state writes. Files: turnstile2_lock.lean.
Statement: `step_38` (the blocker's exchange of BLOCKED) and
`step_91` (the wake's compare-and-swap of BLOCKED to WAKING, both
outcomes). Imitate: `step_45`, by `Inv.frameS`. For 91 the popping
role ends: RolesEqL's `rPopping` is an iff and must become "popping
after implies popping before", with the one use of the other
direction (ListsOK.congrS's `spinMem`) taking a hypothesis, as hSlP
was made. The check: the build. Landed: `step_38`, by `Inv.frameS`.
`step_91`, by a new `Inv.frameW` beside it in turnstile2_lock.lean
(`RolesEqW` with `rPopping` one way, `ListsOK.congrW` whose `spinMem`
takes the hypothesis `hPop`, the other CPUs' `CpuOK` asked of the step,
the woken CPU's by `CpuOK.sameW`), so turnstile2_fr.lean is unchanged.
The swap always succeeds there (`blockedT`), so the failing outcome is
not reached. But `step_91` holds under `hon : s.g "on" ((s.cpu k).l
"t") = 0`, which `Inv` does not give: `onPop` ends at the exchange at
69 that clears `on`, and nothing else stops a move from holding the
thread a wake has popped (the move's thread is excused from `onMem`
by `unlinked`); the store of WAKING would then break the move's
`movSpin`. The clause to add, in turnstile2_inv.lean's `CpuOK` (the
grain did not add it, by its rules): `onClr : (70 ≤ c.pc ∧ c.pc ≤ 91)
→ g "on" (poppedT c) = 0`, established by the exchange at 69 (T.5's
`step_69`) and kept since only the blocker's own exchange (pc 17, a
running thread) writes a nonzero `on`; with it `hon` is `onClr` at pc
91 and T.7 calls `step_91` with it. turnstile2_sim.py's 40 runs keep
the clause in every state at 70 to 91 (checked by a wrapper, not yet
in the simulator's `check_inv`).
T.2 (done, 2026-11-12, bdef882), the prologue, pcs 0 to 2. Files:
turnstile2_w1.lean. They
write `current`, `state` and `ts` of the CPU's own thread, and the
thread becomes live at pc 3. Needs: a frame like `Inv.frameS` for
one thread's `ts` (GSameL less `ts`; what `carry`, `ownInj`,
`ownLiveT` and `ownDead` ask is asked of the step). Imitate:
`ListsOK.congrS` and how `ListsOK.congr` is its instance.
Landed: `step_0`, `step_1`, `step_2` by one frame, `Inv.prologue`.
`ListsOK.congrT` is `congrS` with `ts` and liveness let go, the
clauses that read them asked of the step; `ListsOK.prologue` is its
instance. No clause added; the sim's 40 runs hold.
T.3 (done, 2026-11-12, aac0bc5, 45c03ba, 629a9f3, with T.3b's
ec0ab5b and 6fbc6cf: 17, 22, 23, 25, 27, 33, 35, 37 proved, no
hypothesis left), the block's writes that change no list: 17 (`on`), 22 and 23
(the donation: `lts`, `sobj`), 25 and 27 (the blocker's own links),
33 (`tpri`), 35 (`cnt`), 37. Needs: for each word a frame "the store
differs at one index, and no clause reads that index now" (the
blocker is `enrolling`, on no list: from `onMem` and `mem`); for 22
the turnstile becomes active (`inactive`, `ltsInj`, `ltsLive`,
`carry` with the blocker in transit). Imitate: `ListsOK.congrS`.
Landed, concurrency/turnstile2_w3.lean: one frame for all of them,
`Inv.frameB` (`ListsOK.congrB`: `congr` with `on`, `tnext`, `tprev`,
`tpri`, `cnt`, `sobj` let go, the twelve clauses that read them,
`ListsW`, asked of the step; `CpuOK.sameB`), and `step_17`,
`step_23`, `step_33`, `step_35`, `step_37`. `step_25` and `step_27`
hold under `hz : ∀ p, p < NPRIO → W p = []`. Owed, by the grain's
rules not added: (1) in turnstile2_inv.lean's `ListsOK`, `zero : ∀ p,
p < NPRIO → W p = []`, the lists of turnstile 0 empty. `inactive`
speaks only of a turnstile no lock names, and every idle lock names
0, so `Inv` admits the blocker's thread on a list below NPRIO, whose
chain and mirror the stores at 25 and 27 break; with it `hz` is the
clause. (2) For 22, in `CpuOK`, `swapFree : c.pc = 87 → ∀ τ, g "ts" τ
≠ c.l "ts"`: at the swap no thread names the lock's turnstile (made
at 86, whose store takes it from the woken thread, `carries`, the
others not having it by `ownInj`). The donation needs the blocker's
turnstile named by no lock; for every lock but one in its swap's
instruction that is `carry` with `ownInj`, but there `carry0` says
only that no sleeper or thread in transit names it, so `Inv` admits
the blocker's turnstile as the swapping lock's, and the store at 22
breaks `ltsInj`. turnstile2_sim.py's 40 runs keep both clauses in
every state (a wrapper, not yet in `check_inv`; 3686 states at 87).
Then `step_22`: a frame with `lts` let go (most clauses read it); the
new lock's clauses from `inactive` (or `lastOne`, a turnstile just
handed back at 74) and the blocker as the one carrier; `onMem` holds
since a thread naming the lock is enrolling or unlinked, so this
CPU's.
T.3b (done, 2026-11-12; the two clauses added to the invariant by the
coordinating session's ruling). b402eb8: `zero` and `swapFree` in
turnstile2_sim.py's `check_inv` by name, 40 runs hold. ec0ab5b: `zero`
in `ListsOK`, kept by every frame (none changes the witness);
`step_25`, `step_27` without `hz`. 719e10b: `swapFree` in `CpuOK`, the
prologue's store of `ts` asked it by `CpuOK.sameP` (a thread not yet
live, the lock's turnstile a live one's). 6fbc6cf: `step_22` in
concurrency/turnstile2_w3d.lean (`don_free`, `don_empty`,
`ListsOK.donate`, `Inv.frameL`, `CpuOK.sameD`). Owed to T.5: the step
into pc 87 (`step_86`) must establish `swapFree`, from `carries` and
`ownInj`.
T.4 (done, 2026-11-12, 0ab07ac; step_29 under one hypothesis, a clause owed), the block's link: 29 or 31, and 32. The witness changes: the
level's list gains the blocker at its end. Needs: model/Chain.lean's
`append_last`; `tl0` and `tlLast` (proved at 28); the lemma that the
new list is duplicate-free and disjoint from the others (the blocker
on no list). Imitate: scheduler/fifo.lean's push and
scheduler/runqueue2_inv.lean's enqueue (a doubly linked list with a
mirror). Landed, concurrency/turnstile2_w4.lean: the witness after a
link is `wlink W i x` (list `i` with `x` at its end); `ListsOK.link`
is the lists after either link store, given the level's new chain
(at 29 the one node, by `tl0` and `tnextSelf`; at 31 `append_last`
from `tlLast`), the blocker's transit traded for membership in
`carry`; `CpuOK.sameK` and `CpuOK.afterLink` carry the other CPUs'
clauses (another lock's section reads another turnstile, `other_ts`);
`ListsOK.tailK` and `CpuOK.sameTail` the tail store. `step_31` and
`step_32` are proved. `step_29` holds under `h73 : ∀ c, 73 ≤ pc ≤ 76
→ (s.cpu c).l "ts" ≠ (s.cpu k).l "ts"`, which `Inv` does not give:
`lastOne` reads the lists of a turnstile a waker has just handed back,
where `tsActive` no longer speaks, and nothing stops that turnstile
from being the blocker's lock's (`inactive` and `don_free` let a lock
take it once 73 has cleared `lts`, since nothing says the woken thread
still holds it); the head store at 29 then breaks `lastOne`. At 31
the level is not empty, so the hypothesis is proved there. The clause
to add, in turnstile2_inv.lean's `CpuOK` (the grain did not add it,
by its rules): `lastKeeps : (73 ≤ c.pc ∧ c.pc ≤ 76) → g "ts" (c.l "t")
= c.l "ts"`, the last sleeper keeps the turnstile handed back (made at
72: the count was 1, so the unlinked thread is the lock's one carrier;
kept since only 2, 86 and 87 write `ts`). With it `h73` follows: a
blocker whose lock named the waker's turnstile would be that lock's
one carrier (its levels empty by `lastOne`, no other CPU in the lock's
section), naming the woken thread's turnstile, which `ownInj` forbids;
T.7 calls `step_29` with that. turnstile2_sim.py's 40 runs keep the
clause in every state at 73 to 76 (38217 states, 150 of them with a
blocker at 29 beside; a wrapper, not yet in `check_inv`), and its own
40 runs still hold. T.5 may want `tsActive` at 73 too (the
store of `lts` there must know which turnstile it unnames).
T.4b (done, 2026-11-12; lastKeeps added to the invariant by the
coordinating session's ruling). e4ae977: `lastKeeps` in
turnstile2_sim.py's `check_inv` by name, 40 runs hold. e991720:
`lastKeeps` in `CpuOK`, initially by the constructor; kept by every
frame that keeps `ts`, and by the prologue's (`CpuOK.sameP`, from its
existing hypothesis on a popped thread's `ts`). Step 72 was already
proved, so it was mended: `step_72_t` makes the clause by
`Inv.lastCarrier` (turnstile2_step2.lean: the levels empty and no
other CPU in the lock's section, the one carrier `carry` gives is the
thread in this CPU's hand). ada97b0: `step_29` without `h73`, by
`no_last_ts` (turnstile2_w4.lean). Owed by the unproved steps: 73 and
74 keep it for their own CPU (no `ts` written, the pc stays in 73 to
76); 86 and 87 keep it for a CPU at 73 to 76 whose woken thread they
must not name (86's is another popped thread, `popU`; 87's partner is
on a list, that thread on none, `popNot`). T.5's `step_73` will want
`tsActive` (or a clause like it) at 73 to know which turnstile its
store of `lts` unnames; not added here.
Order, from the coordinating session (2026-11-12, 15:20 UTC): T.2b
was written after T.3, T.3b and T.4 had been proved at the old pcs,
and T.4b is in flight on the same files. So T.2b follows T.4b and
renumbers what those grains proved by its table; T.5 and later wait
for T.2b and are proved at the new pcs.
T.5 (done, 2026-11-12, 4f508ad and 3f3282c; 67, 74 and 75 under one hypothesis
each, three clauses owed), the wake's writes: 63, 67, 69 (the unlink at a head: the witness
loses its first thread; `Gap`), 70 (`on` cleared), 72 (`cnt`), 74 and
75 (the turnstile handed back), 87 and 88 (the swap; `carry0` during
88). Imitate: scheduler/runqueue2_inv.lean's pick for the unlink;
`step_86` for how `carry` is used. Landed:
concurrency/turnstile2_w5.lean, 69, 70, 72 by `Inv.frameB`
(`CpuOK.sameB2` asks of a CPU's own thread's `on`, `tnext`, `tprev`
only at the pcs that read them: the word these steps write is a
sleeping CPU's thread's). turnstile2_w5s.lean, 87 and 88 by
`ListsOK.congrU` (`congrT` with the swap's window let go too, `carry`
and `carry0` asked of the step) and `CpuOK.sameU`; 87 makes `swapFree`
from `carries` and `ownInj` (T.3b's note), and no lock names the
partner's turnstile (`no_lock_m`). turnstile2_w5u.lean, 63: the
witness after it is `wpop W i`, list `i` less its head
(`ListsOK.popHead`, `CpuOK.samePop`, `CpuOK.afterPop`), and 67
(`ListsOK.tailQ`). turnstile2_w5h.lean, 74 and 75
(`ListsOK.handBack`, `no_lock_ts75`). `lastKeeps` (T.4b's note) is
kept by 74 and 75 for their own CPU and by 87 and 88 for a CPU at 74
to 77 (`CpuOK.sameU`: its thread is no other waker's, `popU`, and on
no list, `popNot`). Three steps hold under a hypothesis `Inv` does not
give; the clauses that give it, in turnstile2_inv.lean's `CpuOK` (the
grain did not add them, by its rules): (1) `step_67` under `hn : n =
0`: the branch at 66 comes to 67 only with `n` 0, but no clause says
so there, and with `n` not 0 the store of 0 at the level's tail breaks
`tail`. The clause: `n67 : c.pc = 67 → c.l "n" = 0`, made by
`step_66_t` (its condition). (2) `step_74` under `h74 : lts[l] = ts`:
`tsActive` stops at 73, and with another turnstile named there the
store would leave that one named by no lock with its sleepers
(`inactive`). The clause: `tsActive`'s second range to 74 (`54 ≤ pc ≤
74`), made by `step_73_t`, which writes no word. (3) `step_75` under
`hon : on[t] = 0`: after the store of `sobj` `inactive` asks that no
lock name `ts`; another lock that did would have the handed-back
thread as its carrier (`ownInj`), in that lock's transit only as a
mover's thread, and a mover's thread names its lock (`onT`). The
clause: T.1's `onClr`, at this program's pcs `(71 ≤ c.pc ∧ c.pc ≤ 92)
→ g "on" (poppedT c) = 0`, made by `step_70`. turnstile2_sim.py's 40
runs keep the three in every state at their pcs (a wrapper, not yet in
`check_inv`: 12190 states at 67, 8043 at 74, 7653 at 75), and its own
40 runs still hold. With the clauses added, T.7 calls the three with
them.
T.5b (done, 2026-11-12; n67, tsActive to 74 and onClr added to the
invariant by the coordinating session's ruling). 4b7df58: the three in
turnstile2_sim.py's `check_inv` by name, 40 runs hold. f15e2a0: `n67`
in `CpuOK`, made by `step_66_t` from its condition and kept by every
proved step's own closer (it reads one local); `step_67` without `hn`.
d8bbd89: `tsActive`'s second range to 74, made by `step_73_t`; the two
places that spelled the range out (`CpuOK.sameD`, `other_ts`) take in
74; `step_74` without `h74`. 82d7933: `onClr` in `CpuOK`, made by
`step_70`; `CpuOK.sameB` and `sameB2`, the frames that let `on` go,
ask it of the step (`hpo`), given by `popSpin` at 17 and by `popU` at
70, trivially elsewhere; `step_75` and `step_92` (T.1's step_91, the
clause it waited on) without `hon`. Owed by the unproved steps: none
writes `on`, `lts` or a CPU's `n` at 67, so T.6's frames give `hpo` as
the stores do and nothing else; T.7 calls 67, 74, 75 and 92 with no
hypothesis. The docstrings of turnstile2.lean and turnstile2_inv.lean
point at concurrency/lend_walk2.lean (0cce3ec). The family builds with
no sorry and no warning.
T.6 (done, 2026-11-12, f838f72; 110, 117 and 119 under one hypothesis
each, two clauses owed), the move's writes: 106 or 108, 110 or 112 (an unlink anywhere in
a list, by `Gap`), 113, 115, 117 or 119, 120, 121 (the append at the
new level, as T.4). Imitate: scheduler/runqueue2_inv.lean's requeue.
Landed: concurrency/turnstile2_w6.lean, 106 and 108 by one lemma,
`ListsOK.cut`: the witness after it is `wset W i (l1 ++ l2)`, the
level `l1 ++ t :: l2` less `t` (`cut_facts`: `pv` the last of `l1` by
the mirror and `Inv.no_prevStale`, `n` the first of `l2` by the
chain), the new chain `l2`'s at 106 and `chain_cut` at 108;
`CpuOK.sameC` and `CpuOK.afterCut` the other CPUs'.
turnstile2_w6t.lean, 112, 113 and 115 by `Inv.frameB` (`lev_other`:
a sleeper of the mover's lock is no other CPU's thread; `mov_t_other`:
nor is the moved one), 110 by `ListsOK.tailM` (w5u's `tailQ` at the
move's pcs). turnstile2_w6l.lean, 117 and 119 by `ListsOK.linkM`
(T.4's `link` with the moved thread: `moving`, `cntHigh`, `emptyWin`
close, the carrier traded back to a sleeper), `CpuOK.afterLinkM`,
`no_last_tsM` at 117 (T.4b's `no_last_ts` for the move), 120 by
`ListsOK.tailK2`, 121 by `Inv.frameB`. Three steps hold under a
hypothesis `Inv` does not give; the clauses that give it (the grain
did not add them, by its rules): (1) `step_110` under `hn : n = 0`:
the branch at 109 comes to 110 only with `n` 0, no clause says so
there, and with `n` not 0 the store of `pv` at the level's tail
breaks `tail`. The clause: `n110 : c.pc = 110 → c.l "n" = 0` in
`CpuOK`, made by `step_109_t` from its condition (as T.5b's `n67`).
(2) `step_117` and `step_119` under `hlk : ∀ c0, c0.val + 1 = t →
sleeping (s.cpu c0) → (s.cpu c0).l "l" = (s.cpu k).l "l"`: `mem` asks
of every sleeper a CPU asleep on its lock, and `movSpin` says of a
moved thread only that its CPU sleeps, not on which lock; with
another the link breaks `mem`. The clause: in `ListsOK.movSpin`,
`(s.cpu c').l "l" = (s.cpu c).l "l"` beside `sleeping (s.cpu c')`,
made at 106 and 108 by `mem` of the thread taken (`ListsOK.cut`
proves the mover's `movSpin` there) and kept since (a sleeping CPU's
`l` is not written, `lockL`, nor the mover's); every frame that
proves `movSpin` carries the conjunct as it carries `sleeping`.
turnstile2_sim.py's 40 runs keep both (a wrapper, not yet in
`check_inv`: 5172 states at 110, 49988 moving), and its own 40 runs
still hold. With the clauses added, T.7 calls 110, 117 and 119 with
them. The family builds with no sorry and no warning.
T.6b (done, 2026-11-12; n110 and movSpin's lock conjunct added to the
invariant by the coordinating session's ruling). bed5fdc: the two in
turnstile2_sim.py's `check_inv` by name, 40 runs hold. a87ed1e: `n110`
in `CpuOK`, made by `step_109_t` from its condition and kept by every
proved step's own closer (it reads one local); `step_110` without `hn`.
80c10a0: `ListsOK.movSpin`'s `(s.cpu c').l "l" = (s.cpu c).l "l"`,
made at 106 and 108 by `mem` of the thread taken (`ListsOK.cut`), kept
by every frame as `sleeping` is: the sleeper's `l` by `lockL`, the
mover's by `movL`, a field new beside `movT` in the six roles
structures and proved where `movT` is (`rMovL` beside `rMovT` in w5h,
w5u and w6t); `ListsOK.linkM`, `step_117` and `step_119` without
`hlk`. Owed by the unproved steps: none; every live pc has its step
lemma and none takes a hypothesis beyond its pc and, at a branch, its
condition. The pcs with no lemma are 53, 65 and 102, which
`CpuOK.dead` says no CPU reaches. T.7 calls 110, 117 and 119 with no
hypothesis. The family builds with no sorry and no warning.
T.7, the step theorem (done, d120737). Files: turnstile2_thm.lean. Statement:
`inv_step` (every step keeps `Inv`: cases on the pc by model/
Tactics.lean's `pc_cases`, a branch's sides by cases on its
condition) and `inv_reach`. Imitate: concurrency/turnstile_step.lean.
T.7 (done, 2026-11-13, d120737). concurrency/turnstile2_thm.lean:
`inv_step` by `pc_cases` in four windows of the pc (0 to 32, 32 to 64,
64 to 96, 96 to 126), each case one step lemma applied: a branch's
two sides by cases on its condition (`_t`, `_f`), 3, 47, 124 and 125
by `step_tail`, 4 to 7 by `step_pre`, 9 to 13 by `step_spin`, 41 to 45
by `step_sleep`, 53, 65 and 102 by `CpuOK.dead`, past 125 by
`CpuOK.pcMax`; `inv_reach` from `inv_init`. No lemma took a hypothesis
beyond its pc and condition. The module builds in about two seconds
once its imports are built; its axioms are propext, Classical.choice
and Quot.sound. No sorry, no warning.
T.8, the named theorems, each from `Inv` of a reachable state, their
statements being in turnstile2_inv.lean already (`ChainExclusive`
(in), `WakeFindsBlocked`, `Ownership`, `ActiveNamed`, `Fifos`,
`PopUnlisted`, `PopExclusive`, `WakeTakesBest`, `OnUnderChain` (its
core is `Inv.enrolled`), `AwakeOff`, `WakeCleared`, `MoveEnrolled`),
and `turnstile_wakers` at the wake's pc 92. B1's walk relies on the
last four and on a popped thread staying asleep until its popper
wakes it (`popSpin`, `popU`).
T.8 (done, 2026-11-13, 39e8b09). concurrency/turnstile2_named.lean: the twelve,
each `Reach prog (init n) s → P s` by `inv_reach`, under
turnstile_step.lean's names (`chain_exclusive`, `wake_finds_blocked`,
`ownership`, `active_named`, `fifos`, `pop_unlisted`,
`pop_exclusive`, `wake_takes_best`, `on_under_chain`, `awake_off`,
`wake_cleared`, `move_enrolled`). A list a reader walks from a head
is the witness's (`ListsOK.chain_eq`, by `Chain.unique`).
`awake_off` is `onMem` with each excuse ruled out: an enrolling CPU
is the thread's own (`self`, `ids`), outside 18 to 32; an unlinker's
or mover's thread is asleep (`popSpin`, `movSpin`) and BLOCKED
(`blockedT`), so at pc 46, where `woken` says WAKING; a member is
appended or asleep and BLOCKED (`mem`), the same. The others are
one clause each. concurrency/turnstile2_wakers.lean, the pc 92
form: `pop_asleep` (a popped thread asleep and BLOCKED up to the
compare-and-swap), `wake_takes_one`, `queued_in_block`. Every
statement followed from `Inv` as it stands; no clause was added.
Axioms propext, Classical.choice and Quot.sound; no sorry, no
warning; turnstile2_sim.py's 40 runs hold.
T.9, the exports B1b and B1 wait for (done, 2026-11-13, 5084318). Statement: the best waiting
level of a lock as a function of the state (the least level whose
list in the witness is not empty), equal to what the wake's scan
finds (`below`, `tHead`), and after a pop the best remaining; and the
body's theorem for turnstile_change_pri under the walk's precondition
(the thread enrolled on the lock, the lock's chain held).
What landed: concurrency/turnstile2_export.lean. `bestLevel g u`,
the scan `best` from level 0 with a bound of NPRIO (NPRIO when every
level is empty), with `bestLevel_spec`, `bestLevel_eq`, and
`best_witness` (the least level whose witness list is not empty).
`best_is_min`: with no CPU on the lock at a `lagging` pc (block 18
to 34, wake 64 and 66 to 70, move 107 to 121), the best level is the
least `tpri` over the threads whose `on` names the lock, had by the
head of that level: lend_walk2's `turnstile_best` from NPRIO;
`best_is_min_held` discharges the hypothesis for any CPU in the
lock's chain section off those pcs. `wake_scan_best` (branch 56 with
a head, and 60 to 63) and `second_scan_best` (branch 82 with a head):
`q` is the best level, `t` its head. `pop_best_rest` (71 to 85): the
popped level is no worse than the best remaining, the popped thread
names no lock, and the best remaining is the least `tpri` of the
threads naming the lock: lend_walk2's pop then best. The move:
`move_frame` (98 to 122 write only head, tail, tnext, tprev, and
tpri only at 121 of `t`), `move_stays` (pc 100, `q = p`: the thread
already on level `p`), `move_lands` (the step at 121: `t` last of
level `p`, `tpri t = p`, `on t = l`, nothing else changed), with
`move_enrolled` the precondition from 98 to 122. Every statement
followed from `Inv` as it stands; no clause was added. Axioms
propext, Classical.choice and Quot.sound; no sorry, no warning.
T.10, the order: turnstile2_fifo.lean (first in first out within a
level; a sleeper at position i of its level is taken within i + 1
pops that find the better levels empty; membership per lock as a
function of the state, the count the sum over levels). Imitate:
concurrency/turnstile_fifo.lean. The simulator already carries the
ghost stamps.
T.10 (done, 2026-11-13, 40a46b8). concurrency/turnstile2_fifo.lean:
`fifo_step`, the witness after a step from the one before
(`fifoAfter`: a link, 30, 32, 117, 119, appends at level `p`; the
wake's head store, 63, and the move's unlink, 106, 108, take `t` out
of level `q`; nothing else changes a list, by a frame over the
instructions that store no `head` or `tnext`, decided on the listing,
`writes_ht`); `queued_step` (a position stays or moves up; a pop of
the level moves it up one or takes it from the head; a move takes
only its own thread); `enrol_last`, `move_last`; `wake_order` (at
most `m + 1` pops of the level while a thread is at position `m`,
model/Progress.lean's `Ranked`), each finding the better levels empty
(`pop_better_empty`); `leaves_by` (off a level only by a pop of it at
the head or by its own move); `waiters` as a function of the state
(`level`, the chain from a head), `mem_waiters`, `count_waiters` (the
count the number of waiters, the sum over levels, outside the
windows) and `pop_first` (the pop takes the first waiter, best level
first). No ghost or clause was needed beyond `Inv`: the lock's
turnstile stays while a level holds a thread (`lts_keep`, from
`tsOwn` and `lastOne`). The position counts pops of its own level
only: a better level can refill, so no bound on the lock's pops holds
without one on its blockers. Each statement was checked first on
turnstile2_sim.py's program (40 runs, 2758 pops, 1174 moves). Axioms
propext, Classical.choice and Quot.sound; no sorry, no warning.
T.11, x86-TSO: turnstile2_tso.lean, by model/DRF.lean's footprint
form (`on` and `state` are read-modify-written and are not in the
plain-store footprint). Imitate: scheduler/runqueue2_tso.lean.
T.11 (done, 2026-11-13, a41dee7). concurrency/turnstile2_tso.lean, by
`drf_tso_foot`: `turnstile2_tso`, `Inv` of the drained view of every
x86-TSO state the program reaches (`turnstile2_view`: the view is
SC-reachable), and through it the twelve of turnstile2_named.lean and
the three of turnstile2_wakers.lean as `_tso` theorems of `T.view`;
`pending_tso` and `buffers_tso` (nothing pending outside the four
store windows, 23 to 39, 63 to 70, 72 to 92, 106 to 123);
`unprot_tso` (a word not stored plainly is in memory as the view has
it), so `wake_finds_blocked_mem` and `awake_off_mem` hold of memory as
it is. The footprint fits as it is: every word stored plainly (`lts`,
`sobj`, `cnt`, `head`, `tail`, `tnext`, `tprev`, `tpri`, `ts`, `blk`)
is accessed inside the chain lock's section but by the first
exchange, at pc 2, of a CPU's own thread's `ts`, which no footprint
holds (the thread names no lock and is not asleep); `on` and `state`
are read-modify-written and outside it, as the grain said. The
footprint is the CPU's slots, by pc and locals (`table`), and from 88
to 92 the `ts` of every thread naming its lock (the swap's partner,
which the locals lose at 89); the move's slots at the shared release
(123, reached from the wake and from a move that returned early too)
carry a guard on the locals (`Gd.mv`). Apartness is by claims (a CPU
claims the threads naming its lock, the thread it unlinked, its
lock's turnstile and its threads' turnstiles; two CPUs claim nothing
in common, by `sameLock`, `popU`, `ownInj` and `carry`). Facts `CpuOK`
does not state and the claims read are `Aux` (which operation a CPU
is in at the release, the move's level changing, a successor,
predecessor or old tail in a local naming the lock, whose turnstile
the wake holds at its compare-and-swap), proved of every reachable
state with `Inv` (`aux_reach`) in this module; the program, `Inv` and
every proved statement are unchanged. The text checks (`prog_text`,
the fourteen `f_` checks) are `decide +kernel`; the module builds in
about fifteen seconds once its imports are built. Axioms propext,
Classical.choice and Quot.sound; no sorry, no warning; no hardware
line added.
Then, on the scheduler's second family and unchanged from the
backlog: the online-count clause's bite as a theorem; the tighter
constant for the root guarantee; the tick's own machine as a monitor
refining `tick TS`; wakeup latency as one statement.
Two answers from the owner (2026-11-12, to B2's questions), each a
grain here. T.2b (done below), ahead of T.3: B1's "release wakes
one" is CONFIRMED
(lend_return, wake one, the releaser lending the best level left;
concurrency/lend_walk2.lean's header has what it forces), and the
block's text changes with it. Files: concurrency/turnstile2.lean,
turnstile2_inv.lean, turnstile2_sim.py, then the step files, whose
pcs past the block's exchange move by the instructions added. Change:
in turnstile_block, under the chain lock, after the exchange that
writes `on[self]` (pc 17) and before the level is read (pc 18,
lend_epri), the blocker gives back its own loan: `lend_return` of the
lock's turnstile and itself, a call as lend_epri is, modelled as it
is in concurrency/lend_walk2.lean. The order is then: `on`, the
return, the level, the queue, the walk. The simulator first (the new
program, every check, 40 runs); then the pcs renumbered through
turnstile2_inv.lean and the proved step files by a table (as
scheduler/whole2.lean's `old2new`), the new instruction a local step
by `t_local`. The check: the family builds with no sorry and the
simulator passes; B1's session says its walk composes. Do this before
T.3 to T.6, which would otherwise be proved at pcs that move.
T.2b (done, 2026-11-12, 6cd9621 and bb396fe). 6cd9621: the
simulator with the new program, every clause at its new pc, 40 runs
hold (moving `enrolling`'s bound off the new pc fails at once, so the
pc is reached). bb396fe: in turnstile_block the call
`lend_return(l, self)` after the exchange on `on`, a primitive here
(lending's words are not modelled; lend_walk2.lean has the body), now
pc 18; nothing else in the program changed. The table is
turnstile2.lean's `old2new` (`grown`, `fresh`, `fresh_is`,
`old2new_mono`): pcs 0 to 17 the same, 18 to 124 one up, a range
whose lower bound was 18 keeping it (the state at the new pc is the
one the choice of `p` sees). turnstile2_inv.lean and every proved
step file renumbered by it, `step_<pc>` names with them, and
`step_18` the new local step by `t_local`; no clause added. The
family builds with no sorry and no warning. Clause and lemma names
that carry a pc (`blocked39`, `c72`, `more76`, `more91`, `m86`,
`p87`, `Inv.at39`, `swap87`) keep their old names, as `pv104` did
before; the pcs in T.1 to T.4b's paragraphs above are the old ones
(`old2new` maps them), and T.5 to T.11's are the new.
F.1, "Fairness": DECIDED, the lag bound is restricted to threads that
use their slices (it is false as written of a thread that yields
early, scheduler/root_fair2.lean's header). Files: a new
scheduler/root_lag2.lean, scheduler/INVARIANTS.md ("Fairness"), the
root INVARIANTS.md where it states the bound. Statement: among
threads of one level that never yield before their slice ends, no
thread's lag exceeds the timeslice, in symbols (TS, LIVE_MAX n), over
whole2's program with the tick's discipline of
scheduler/loop_irq2.lean; and the guarantee's sentence reworded to
that restriction, saying of a thread that yields only the per-round
bound already proved (`peers_bounded`). Imitate:
scheduler/root_fair2.lean and model/Lag.lean. The simulator first:
scheduler/loop_irq2_sim.py measuring lag with and without a yielding
thread. After lending lands, since a lent level changes who a
thread's peers are.
Row C2, the bound on the whole cross-call, cut into grains
(2026-11-12; the decision is in the decisions below, "Cross-calls,
realised", its second DECIDED of 2026-11-12). One grain to a session.
Grain C2.1 runs first; C2.2 may run beside it; C2.3 and C2.5 run side
by side once C2.2 is in; C2.4 needs C2.2 and C2.3; C2.6 is last and
alone.
C2.1, the simulator. Files: concurrency/xcall2_sim.py (new), from
concurrency/xcall_sim.py, and concurrency/xcall2_flood_sim.py from
xcall_flood_sim.py. Change: in the wait's drain (xcall.lean's pcs 32
to 47) a step "intr_off" before the exchange of pc 33 and a step
"intr_on" where the drain's loop leaves with `cur` empty, before the
pause of pc 47; the interrupt mode's masked set becomes the push
window and that stretch. Imitate: xcall_sim.py's `run_irq`. The
check that decides it: every check of xcall_sim.py holds on the new
program; the flood's schedule is refused by the discipline (stub 0
may not start while thread level 0 is in its masked poll) and, run
with the thread level allowed its steps, issuer 2 returns; and the
simulator prints, for 2, 3 and 4 CPUs, the longest call seen in
awaited steps beside the expression C2.4 will prove, with a run that
attains it. DONE (2026-11-12, in 4584dfb). `python3 -B
concurrency/xcall2_sim.py` builds the 70 instructions from xcall.lean's
literal (and checks xcall2.lean's `prog_eq` against them once it is in)
and runs every clause of xcall_sim.py's `check`. Each new pc is checked
as the old pc it comes before (33 as 33, 48 as 47). It shows that, with
the push window and the poll masked, no drainer waits on a frozen
linker. It also checks C2.3's `held_moves` in every state, and that
the check fails with the poll unmasked. With the push window open it
still reaches the deadlock. xcall2_flood_sim.py shows the flood's first
stub refused, request 4 drained by thread level 0 in 11 steps, issuer 2
returning, and then CPU 1 answered. The bound is checked under the two
clauses C2.4 will state. The arrival is a clock per CPU, ticked by its
thread level's steps while the mailbox is not empty and the stub is
idle; at IPI on an unmasked CPU the stub is the CPU's only move. The
online count is at most n. Every call is asserted within CALL(n) =
19 + 14(n-1) + (n-1)(IPI + 30(n-2) + 19) + 10 + 15(n-1) awaited steps.
That is the issue, then per target a stub that took a chain without
the request, the arrival (IPI plus the push window), and its chain;
then the issuer's own last poll. Each request on a chain is costed
with a pending link (15 steps). At IPI = 12 the longest seen is 82
(CALL 89) for 2 CPUs, 117 (209) for 3 and 131 (389) for 4, each
printed with its seed. Changed from the brief: CALL(n) is a ranking's
sum and is not attained. A pusher parked on its link is parked on one
chain at a time, so not every link is pending at once. `directed2`
builds the longest two-CPU call by hand, CALL(2) - 5, and its docstring
says why the last 5 cannot be taken. The arrival's masked stretch is the
push window, not INTR_OFF_MAX's poll, because the poll's exchange takes
the mailbox. Owed to C2.4: its ranking checked step by step on these
executions, as loop_irq2_sim.py does; a tight constant for 3 and 4
CPUs, if one is wanted.
C2.2, the program and its safety. Files: concurrency/xcall2.lean
(new), lakefile.toml, concurrency/Makefile, README.md. Change:
xcall.lean's `test` with `.prim "intr_off"` after the assignment of
`m` (pc 32) and `.prim "intr_on"` at the drain's exit; `prog_eq` (70
instructions); the table from xcall.lean's pcs (to 32 the same, 33 to
46 one more, 47 on two more) as theorems, and every theorem of
xcall.lean under its name in namespace Xcall2 (`run_owed`,
`push_fresh`, `wait_covers`, `no_use_after_return`, `count_eq`,
`pending_has_linker`). The two new instructions write nothing, so a
clause that held between two old pcs holds at the new one between
them. Imitate: scheduler/whole2.lean (`old2new` and how a port keeps
names), HACKING.md's traps for a longer listing (maxRecDepth). The
check: `lake build concurrency.xcall2`, no sorry, `#print axioms` of
each exported theorem as xcall.lean's. DONE (2026-11-12, 5913a8a and
393443c): the program as stated, the table (`old2new`, `fresh`,
`fresh_is`, `old2new_mono`, `table`, and back, `new2old`), and the six
theorems under their names, unweakened, with the pcs moved by the
table (the call 13 to 51, a drain's walk 36 to 45 through `dq`). They
are not re-proved: the two primitives stutter, so model/Refine.lean
maps the program onto xcall.lean's (`simOK`, `respects` by decide;
`reach_old`: the same store and locals, each pc by `new2old`), and
each theorem is xcall.lean's read back. Later grains reason about a
state through `reach_old` and xcall.lean's `Inv`. The wait's drain is
its own body, `poll`, called as `xcall_poll()`, for C2.6 to print.
C2.1's simulator checks its program against this `prog_eq`.
C2.3, the interrupt discipline. Files: concurrency/xcall2_irq.lean
(new). Statement: xcall_irq.lean's `IReach` with `masked` the push
window and the poll's stretch in xcall2's pcs; `spin_runnable` as
there; `lax_deadlock` kept for the open push window; and new,
`held_moves`: in every state the discipline reaches, a request that
is off a mailbox and not yet acknowledged (some agent's `cur`,
between its exchange and its fetch-and-add) is a stub's or a thread
level's at a masked pc, so its holder's CPU runs no other agent.
Imitate: concurrency/xcall_irq.lean, `IReach.unmasked` and
`spin_runnable`. The check: `lake build`, no sorry; the simulator of
C2.1 asserting `held_moves` at every state. DONE (2026-11-12, in
983a456). `lake build concurrency.xcall2_irq` is clean, and `#print
axioms` of each theorem is xcall_irq.lean's. `masked` is pcs 21 to 24
and 34 to 48, the simulator's MASKED. `held_moves` covers every agent
in a drain's walk (pcs 35 to 47, the stub's 56 to 68), so the whole
chain its exchange took, not only `cur`. It says the holder is allowed
every step, and the other level of its CPU none. `lax_deadlock` is
proved with the poll masked and the push window open (`pollOnly`), and
`dead_forever` for any masked set. The schedule is xcall_irq.lean's
`laxTrace` unchanged. `python3 -B concurrency/xcall2_sim.py` passes:
`held_moves` in every masked state (5254 thread-level states holding
a request), failing in 6522 with the poll open.
C2.4, the bound (done, 2026-11-12). Files: concurrency/xcall2_bound.lean (new),
concurrency/INVARIANTS.md ("Cross-calls"). Statement: under two
named clauses of discipline, a call returns within a sum of symbols.
The clauses: the interrupt's arrival, a clock in model/Pace.lean's
form as scheduler/loop_ipi2.lean has for the reschedule interrupt (an
unmasked CPU whose mailbox is not empty has its stub started within
IPI awaited steps); and the initiator's online count is at most the
CPUs that exist (else it counts a mailbox nobody drains). The sum:
the pushes, one window per target; then per target the arrival, the
target's longest masked stretch (INTR_OFF_MAX, of which the masked
poll is now one case) and its drain of a chain of at most one request
per initiator, each a handler's run. Symbols only (IPI, INTR_OFF_MAX,
a handler's bound, a per-request constant like scheduler/
whole2_live.lean's CORE); the constant is the one C2.1 printed.
Imitate: scheduler/loop_ipi2.lean (`listed_enter_bounded`) for the
arrival and model/Progress.lean's `PRanked.bound` for the ranking;
concurrency/adaptive_bound.lean for a bound over a lock-free
exchange. The check: `lake build`, no sorry, and the simulator
attaining the constant. Only when this is in does
concurrency/INVARIANTS.md's sentence "A cross-call completes within
..." cite a theorem; reword it to the theorem's constant.
IN PART (2026-11-12, in d64fc46). C2.4a, the arrival, is proved
(concurrency/xcall2_bound.lean): `arrive IPI`, the discipline in
model/Pace.lean's form (xcall2_irq.lean's `Allowed masked`; a clock per
CPU, running while its mailbox is not empty and its stub idle, ticked
by its thread level's steps; the thread level refused at an unmasked
pc once its clock reads IPI; the online choice at most n), `busy_sent`
(a busy CPU's clock runs), and `arrival_bounded`: a CPU whose mailbox
is not empty and not yet taken has it taken, by its stub's exchange or
its poll's, within IPI + ARRIVE_MAX of its two levels' steps
(ARRIVE_MAX = 9: the push window the clock may run out in, and the
stub's five steps to its exchange). The whole call's ranking is
written and checked step by step on executions,
concurrency/xcall2_bound_sim.py (`mu`, `W`, `awaited`; n = 2, 3, 4: no
step raises it, every awaited step lowers it): in the issue, the
issue's remainder and each target budgeted at WAIT; from pc 30, the sum
over the targets still owed of what each has left of the request (held:
the holder's walk to its fetch-and-add; on the mailbox: the front, as
`front` here or a drain that took its chain before the request, the
requests ahead, a budget H for each other initiator not ahead, which
may be answered, return and push again ahead, and the request's own
walk), and the issuer's remainder once nothing is owed. Changed from
the brief: the constant. C2.1's CALL(n) is a sum by hand, and three of
its terms are short of what a ranking must count: a request with a
pending link costs H = 16, not 15 (a drainer that read PENDING at the
spin's jump, pc 40, takes six steps once the link is stored); the
issuer that read `done` stale at pc 51 has a step more than from pc
31; and a drain that took its chain before the request was pushed may
hold the issuer's own earlier request, answered, two steps short of
its loop's top. The ranking's constant is CALL(n) = 19 + 14(n-1) +
(n-1)(IPI + 32(n-2) + 21) + 11 + 16(n-1): 93, 220 and 411 at IPI = 12
for 2, 3 and 4 CPUs (the longest seen in `python3 -B
concurrency/xcall2_bound_sim.py 25`: 81, 125, 110; `directed2`'s 84).
The rest is too large for one session; owed, in order, a session each:
C2.4b, the lists as a function of the state (done, 2026-11-12). Files:
concurrency/xcall2_lists.lean (new). Statement: xcall.lean's
`ListsOK` over xcall2's program on n + n agents with the lists
computed, `Lstep s a L` (a push's exchange conses the request onto the
target's list; a drain's exchange, pc 34 or 55, moves the mailbox's
list to the agent's chain; the advance drops the chain's head;
otherwise unchanged) and `ListsOK s L -> ListsOK (step s a v) (Lstep s
a L)`; and that no CPU's own request is on its mailbox (`owe` of
(m + 2) * 4096 + m is never 1), so a chain holds at most one request
per other initiator. Imitate scheduler/whole2_w.lean (`Lists.push`,
`take`, `drop`, `Lstep`, `JW.xchgPushStep` to `advanceStep`) over
xcall.lean's `Succ`, reading xcall.lean's `Inv.push`, `take`, `run`.
The check: `lake build`, no sorry.
DONE (2026-11-12, in f9bd559). `lake build concurrency.xcall2_lists`
is clean, and `#print axioms` of each theorem is propext,
Classical.choice and Quot.sound. A state is read as xcall.lean's
through C2.2's refinement (`oldS`). The theorems: `lists_exist`,
`lists_unique` (the lists are a function of the state) and
`lists_init`; `lists_step`, for any agent count up to 4096, and
`lists_step_irq` on n + n agents; `not_own`; `on_thr`, under the
discipline every request on a mailbox is `c + 2` for a thread level c
other than the mailbox's; and `len_le`, each list holds at most n - 1.
Proved on xcall.lean's program, then carried over: each instruction
except the two primitives is `matchOK` (by decide), and the primitives
stutter. The chains are unique, so only `Lstep`'s chains are shown to
be chains of the next state (one frame lemma and five chain lemmas);
`Inv.step` supplies the rest. Changed from the brief: the head leaves
the chain at the handler's run (pcs 44 and 65), not at the advance,
since `droot` is `nxt` from the run on. `not_own` needed a small
invariant of its own (`OwnOK`: at the count, pc 18, `t` is not the
agent's own CPU). Tried on executions first, by a scratch script over
xcall2_sim.py (n = 2, 3, 4, plain and disciplined): `Lstep` matched
every step, and no own request and no list longer than n - 1 was
seen.
C2.4c, a target's part (done, 2026-11-12). Files: concurrency/xcall2_bound_t.lean (new).
Statement: for issuer i and a target t still owed, the simulator's
`W(t)` as a function of the state, the clocks and C2.4b's lists; no
step `arrive IPI` allows raises it, a step of the agent the simulator's
`awaited` names for t lowers it (on a pending link, the linker:
xcall2_irq.lean's `spin_runnable`), and from pc 30 it is at most
WAIT(n) = IPI + 32(n-2) + 21. Imitate scheduler/whole2_live.lean
(`rest` and `pn`, a chain's walk in the ranking, another CPU's step by
a table) and this module's `front` and `arrive_ranked`. The check:
`lake build`, no sorry; xcall2_bound_sim.py's `W` is the definition.
DONE (2026-11-12, in dec2d5b). `lake build concurrency.xcall2_bound_t`
is clean, and `#print axioms` of each theorem is propext,
Classical.choice and Quot.sound. `W` is the simulator's, over C2.4b's
lists. `W_wait`: a target that owes r has `W` at most WAIT(n), in every
owing state. `W_step`: a step `arrive IPI` allows does not raise `W`
while t still owes r, and a step of `Aw`'s agent lowers it. `Aw` is the
simulator's `awaited` for one target; on a spin it names the linker.
Proved by who steps. Another agent's step only clears a link
(`next_one`), or pushes onto the mailbox (`W_push`: one budget spent on
one request ahead), or is the linker's store (`wl_lt_spin`). t's two
levels (`W_thr`, `W_stub`): a holder's walk moves by `WStep`
(`walk_step`, pc by pc over both copies of the drain), the exchange
takes r with the list, and every other step lowers the front. Three
small invariants were needed. `AckOK`, on xcall.lean's program: at
the acknowledgement the request's `owe` word is clear, so it is on no
list of its mailbox, and it is not the mailbox's own. `IReach.mb`: each
CPU's levels drain their own mailbox. `reach_nx`: at pcs 38 and 39 the
link read was pending. Changed from the brief: `Owes` (t still owes r)
is read off the lists, not off the `owe` word. The budget is written
H (n - 2 - |ahead|), which is the simulator's count, since the
requests ahead are distinct and other initiators'. Tried on executions
first, by a scratch script over xcall2_bound_sim.py (n = 2, 3, 4): per
target, no step raised `W`, every awaited step lowered it, and only an
awaited step ended a debt. Owed to C2.4d: that `Owes` and the
simulator's `owed` (the `owe` word) agree in the wait, and that no step
makes t owe r again.
C2.4d, the call (done, 2026-11-12). Files: concurrency/xcall2_bound.lean,
concurrency/INVARIANTS.md ("Cross-calls"). Statement: `call_bounded`:
on every schedule `arrive IPI` allows, issuer i's call (pc 3 to the
return, pc 52) takes at most CALL(n) awaited steps; the ranking is the
simulator's `mu`, over C2.4c's parts. Then INVARIANTS.md's "A
cross-call completes within ..." cites it, in its symbols. Imitate
scheduler/loop_ipi2.lean (`wake_enter_bounded`) and model/Pace.lean's
`PRanked.bound`. The check: `lake build`, no sorry, the simulator.
DONE (2026-11-12, in 900342d). `lake build concurrency.xcall2_call` is
clean, and `#print axioms call_bounded` is propext, Classical.choice
and Quot.sound. `call_bounded`: from any state `arrive IPI` reaches
with issuer i at pc 3, on every schedule it allows, the agents the call
awaits take at most CALL IPI n = ISSUE n + (n - 1) WAIT IPI n + FIN n
steps before the return. `mu` is the simulator's. C2.4c's two debts
are paid: `done_eq` (in the wait, no target owing the request means
`done` reads k) and `owes_back` (no step makes a target owe the request
again). `done_eq` needed a new invariant, concurrency/xcall2_owe.lean's
`OweP` (an `owe` word that reads 1 has its request on that mailbox's
lists, or its initiator between the count and the push: xcall.lean's
`memO` the other way), and the discipline's `PInv` (the online count
is at most n while it is used, so no `owe` word beyond the CPUs is
set). Changed from the brief: the module, concurrency/xcall2_call.lean,
since xcall2_bound.lean is imported by C2.4c's module, whose parts the
ranking sums. And the awaited set: Pace.lean's awaited predicate cannot
read the monitor, and C2.4c's `Aw` reads the clock where an unmasked
CPU's stub is idle, so `AwX` names both levels there. Each lowers the
part: the thread level steps only while the clock is short of IPI, and
the stub's first step lowers the front (`W_stub0`). The bound counts
more steps, not fewer. Tried on executions first, by a scratch script
over xcall2_bound_sim.py (n = 2, 3, 4): every step of an agent the
wider set names lowered `mu`, the lists' `Owes` equalled the `owe`
word in the wait, and `done` read k when nothing was owed. `python3 -B
concurrency/xcall2_bound_sim.py` passes, as before. concurrency/
INVARIANTS.md's "A cross-call completes within ..." now cites
`call_bounded` in its symbols, for the second family's program; the
first family's call stays unbounded until C2.6 switches.
C2.5, x86-TSO (done, 2026-11-12). Files: concurrency/xcall2_tso.lean,
concurrency/xcall2_tso_irq.lean, concurrency/xcall2_tso_irq_sim.py
(new). Statement: the theorems of xcall_tso.lean and
xcall_tso_irq.lean under their names over xcall2's program
(`return_drained`, `return_drained_irq` and the footprint facts); the
two new instructions are primitives that store nothing, and the
masked poll only removes interleavings of a stub with its own thread
level. Imitate: the two first-family files, ported by the pc table
of C2.2. The check: `lake build`, no sorry; the ported simulator.
DONE (2026-11-12, in 5ad34d7). `lake build concurrency.xcall2_tso_irq`
is clean, and `#print axioms` of each theorem is the first family's
(`reachT_old`: propext and Quot.sound). Changed from the brief: model/
Wait.lean's obligations are not re-proved at moved pcs. A `prim`
neither stores nor drains under model/TSO.lean, so C2.2's stutter
refinement holds of the TSO machine with the buffers kept
(`reachT_old`, from a table `okAt` checked by decide), and
xcall_tso.lean's theorems read back under their names at the moved
pcs: `run_owed_tso`, `push_fresh_tso`, `no_use_after_return_tso`,
`wait_covers_tso`, `count_eq_tso`, `pending_has_linker_tso`,
`spin_waits_tso`, `return_drained` (pc 52). `xcall_view` is therefore
of an SC state of xcall.lean's program, agents read at `new2old`. The
theorems are of `T` itself. xcall2_tso_irq.lean is xcall_tso_irq.lean
by the table (stub pcs 54 to 69, past the exchange 56 to 68, the
acknowledgement 66) over xcall2_irq.lean's `masked`:
`return_drained_irq`, `spin_runnable_irq`, `stub_drains`. `python3 -B
concurrency/xcall2_tso_irq_sim.py` passes: 40 runs, no load across
levels, and with the push window open (poll masked) 96 of 120 runs
reach a drain waiting on a frozen linker.
C2.6, the switch (first step done, 2026-11-12; the second blocked). Files: concurrency/xcall_gen.lean (print xcall2's
program; `intr_off` and `intr_on` already print as `was =
intr_disable()` and `intr_set(was)`), concurrency/xcall.c by `make
check` and never by hand, concurrency/INVARIANTS.md, the root
INVARIANTS.md and arch/x86_64/INVARIANTS.md (the poll among the
masked code, its length in symbols), concurrency/LOCKORDER if it lists
masked code, lakefile.toml, the Makefile; then the first family deleted and
citations moved. The check: the whole gate (`make` with no warning
and "xcall.c matches xcall.lean", the boot test PASS).
IN PART (2026-11-12, in 8509a3e). The first step is in.
concurrency/xcall.c is printed from xcall2.lean by xcall_gen.lean, which
imports xcall2_call.lean and xcall2_tso_irq.lean. The stub's
xcall_drain is unchanged. The new xcall_poll is masked from before its
exchange to the end of its chain, and xcall_issue's wait calls it. The
check line is now "xcall.c matches xcall2.lean". The gate passed:
`make` with no warning, boot PASS, differential PASS. The documents
moved to the second family: the root INVARIANTS.md lists the poll among
masked code, at most n - 1 handler runs at H = 16 model steps each.
arch/x86_64/INVARIANTS.md has the poll in INTR_OFF_MAX's binding, and
its trusted intr_disable/intr_set cover xcall_poll. concurrency/
INVARIANTS.md has the bound of the emitted program and held_moves. So
do vm/INVARIANTS.md, README, HACKING, paper/README.md and the Makefile.
LOCKORDER lists no masked code. lakefile.toml needed no change.
The second step, the first family deleted, is not done. It is not
mechanical: the second family is proved by refinement onto the first.
xcall2.lean reads xcall.lean's theorems back (`reach_old`),
xcall2_irq.lean imports xcall_irq.lean (`laxTrace`, the discipline),
and xcall2_tso.lean and xcall2_tso_irq.lean read back xcall_tso.lean
and xcall_tso_irq.lean. The simulators xcall2_sim.py,
xcall2_bound_sim.py and xcall2_tso_irq_sim.py import xcall_sim.py.
Nothing outside the cross-call imports a first-family module. So
xcall.lean, xcall_irq.lean, xcall_tso.lean, xcall_tso_irq.lean and
xcall_sim.py stay, as the abstract program the emitted one refines,
proof only. Retiring them means proving xcall2's theorems directly,
and that is the owner's call. Only xcall_flood_sim.py (the decision's
evidence, on the first program) and xcall_tso_irq_sim.py (superseded
by xcall2_tso_irq_sim.py) are imported by nothing.
The run queue's second family is split in two: B1b's session has
scheduler/runqueue2* (the program is in, c589f2c: qprev, and the
membership words qof and qlv; its invariant, the named theorems,
the requeue's, the section bound and the x86-TSO form are in,
runqueue2_thm.lean, runqueue2_bound.lean and runqueue2_tso.lean),
and
B2's session has scheduler/whole2* (the loop's real program over
runqueue2's bodies: the listing with the table of scheduler/
whole.lean's pcs old to new first, since M1's, B2's and S4's ports
read it; then whole2_j, _r, _w, _thm and _live as runqueue2's
invariant and theorem names are fixed), and after it the port of its
own four modules. whole2's first checkpoint is in (2026-11-12):
scheduler/whole2.lean, the program (239 instructions, prog_eq;
whole.lean's with runqueue2's pick and enqueue in its calls and
nothing else changed; sched_requeue is not in it, the loop does not
call it) and the table: old2new, whole.lean's pc to this program's,
with `table` (every instruction of whole.lean's program is here at
old2new of its pc, its targets moved by old2new), `fresh_is` (the
sixteen new pcs: the stores of qprev, qlv and qof and the branch
around the pick's) and ENTRY 183. A port reads the module's header
for the ranges in words. scheduler/whole2_sim.py runs it with
whole_sim.py's checks, the simulation's relation with loop.lean's
program included (the abstract pc of a pc is that of the pc it came
from: the relation and its linearization points do not change), and
runqueue2_sim.py's of the new words; the longest lock section seen is
41 steps, and whole_live's ranking redone for this program holds on
executions with CORE = 53 (49 in whole.lean; 52 fails) and SCHED_MAX
n = 12 * (40 + n * CORE) + 2 + (81 + n * CORE + 6) + 5 * (64 + n *
CORE) + 10: the constants whole2_live is to prove. One thing the simulator found for
runqueue2's invariant: in this program, which has no remove, a thread
arrives at an insert with qprev already 0 (the store of qprev at an
empty list is needed by the requeue only). scheduler/whole2_w.lean is
in (2026-11-12): the wake-list invariant JW and its step theorem over
this program, whole_w.lean's statements and proofs with the pcs moved
by the table (the names are whole_w's, in Scheduler.Whole2; its step
macros are w2_local, w2_branch). A module of this family sets
maxRecDepth 2000: the default is not enough for a simp that walks a
listing of 239 instructions to a pc, where 223 passed.
scheduler/whole2_j.lean is in (2026-11-12): the queue invariant JQ and
JQ_step over this program, whole_j.lean's statement and proof.
whole_j does not rest on runqueue.lean's invariant: it states the
FIFOs with scheduler/fifo.lean's QS, which reads qhead, qnext and
qtail only, and the sixteen new instructions write none of the three,
so they are frame steps and each clause holds at a new pc as at the
old one after it. So this family and the ports on it do not wait on
runqueue2's step theorem. What that leaves unstated of this program:
the new words' own facts (runqueue2_inv.lean's mirror, memOf, ofMem
at these pcs), checked on executions by whole2_sim.py and to be
proved of runqueue2's test, which runs the same bodies; and, proved
by no module, that the loop's theorems stand with a requeue beside
the loop (no program has both: argued from the queue's lock and
runqueue2's test; an owner's or coordinator's call whether a module
is wanted: "The requeue beside the loop", in the proof backlog).
scheduler/whole2_r.lean and scheduler/whole2_thm.lean are in
(2026-11-12): the simulation with scheduler/loop.lean's program
(rel_reach; loop.lean and the abstract queue's contract untouched) and
whole_thm's twelve theorems, of this program, under whole_thm's names
in Scheduler.Whole2 (context_running, owner_unique, current_running,
preempt_one_at_switch, idle_honest, runnable_queued, queued_runnable,
waking_held, listed_waking, queues_separate, lists_separate,
lock_exclusive). phi is whole_r's of the pc a pc came from; the names
other rows read (rel_reach, E's accessors, rm, phi, phi_roles,
phi_big, inScan, JQ.cr_ne, QC.cr_ei, QC.fnd, found.cr, crIdx,
state_of_abs, run_eq) are unchanged. What differs in a statement:
ranges where whole.lean's family had lists of pcs (popped is 140 to
146; linked and linkedB take in the stores of qlv and qof; phi_eq_31
and phi_eq_106 give a range), and whole_r's answers named by pc carry
the old pc in their names (ans_170 is the switch, at 182).
scheduler/whole2_live.lean is in (2026-11-12): whole_live's ranking
and theorems of this program (schedule_bounded, drain_bounded,
drain_takes, drained, chain_out, tenure_bounded, schedule_fair, waits,
waits_of, good_reach, lock_cases, mu_own, mu_other), with the
constants the simulator found: CORE = 53 (SEC 47 for the pick, 15 for
an enqueue), TB n = 40 + n * CORE, RB n = 64 + n * CORE, FIN n = 56 +
LK n, and SCHED_MAX n = 12 * TB n + 2 + B108 n as before in form
(whole_live's B146 and B100 are B158 and B108 here, named for the
pcs). So the whole2 family stands where the whole family does. Row
B2's four are ported too (2026-11-12): scheduler/loop_irq2.lean,
root_live2.lean, root_fair2.lean and loop_ipi2.lean, the first
family's statements and proofs at this program's pcs under the same
names in Scheduler.Whole2 (enter_bounded, work_bounded, enter_fair,
lax_runs_on; claim_bounded, claim_from_work, claim_in_pass,
claim_fair, pick_best, claimed_running; peers_bounded, peers_fair;
wake_enter_bounded, wake_work_bounded, listed_enter_bounded,
wake_enter_fair), scheduler/loop_irq2_sim.py checking the rankings on
executions first. What changed besides pcs: WORK n = 47 + n * CORE
(43 before: an arrival's enqueue is four steps longer), ENTER_MAX and
LIVE_MAX the same expressions over the new SCHED_MAX and WORK; the
pop's flag in root_fair2 stands from pc 140 to the claim, the pop
being followed by the stores of qprev and qof. So phase 2 is done for
this row: every module of row B2 on the first family has its twin on
the second, and the contract (phase 3) can take the first family's
away without losing a theorem of this row. Owed on this family: the
tighter constant for the root guarantee's second SCHED_MAX and the
online clause's bite as a theorem (both held for this family since
7e; "Proof backlog"). (At the contract, 2026-11-12, scheduler/
INVARIANTS.md's citations moved from the first family's modules to
these.)
Update this line and the milestone table as work lands. Decisions
below are marked decided or open; an open decision is made in a
commit that changes its mark.


Success criterion
-----------------

The boot harness in test/ runs the kernel under QEMU with N CPUs and
passes when every CPU has reported at least K ticks on the serial
console within one second of wall time, and no CPU has reported an
exception. N and K are harness constants.


Components
----------

The MVP allocated nothing dynamically: a static thread table, static
stacks, thread ids as indices, the CPU control blocks a static array.
Item 8 ended that: the frame allocator and the slab are up, thread
records come from the slab (8b) and only the idle threads, one per
CPU in its CCB, and the kernel stack pool (until item 9) are
allocated at boot. In the proofs a thread is still an id; the printer
spells it as a pointer, and the ids the test programs name are a
bound on the program, not on the kernel.

  Component                                  Where               Kind
  ------------------------------------------ ------------------- ----------------
  Multiboot header, 32-bit entry, long-mode  arch/x86_64/boot    asm, trusted
    switch, higher-half page tables, bss
  Linker script, kernel layout               arch/x86_64/boot    text, trusted
  AP trampoline                              arch/x86_64/boot    asm, trusted
  ISR entry and exit, need-resched on return arch/x86_64/hal     asm, trusted
  Context switch                             arch/x86_64/hal     asm, trusted
  Primitives: port I/O, rdmsr/wrmsr, hlt,    arch/x86_64/hal     inline asm,
    cpuid, atomics, gs-base                    *_prims.h           trusted
  Serial console                             arch/x86_64/hal     C, trusted
  Text-mode (VGA) console                    arch/x86_64/hal     C, trusted
  printk and console multiplexer             devices/console     C, trusted
  IDT, GDT, exception handlers (print, halt) arch/x86_64/hal     C, trusted
  string and panic                           lib                 C, trusted
  x2APIC init, EOI, timer, IPI               arch/x86_64/hal     C, trusted
  CPU bring-up: SIPI broadcast, CCB table,   arch/x86_64/hal     C, trusted
    self-registration
  Boot bump allocator over the multiboot     memory_management   C, trusted
    memory map; hands pages to the frame
    allocator (item 8)
  Page frame allocator (free list under the  memory_management   Lean-emitted
    adaptive lock)
  Slab (kmalloc, kfree)                      memory_management   Lean-emitted
  Kernel stacks mapped into the area with a  vm                  C, trusted
    guard page below each, cached (kstack.c)
  Per-CPU TSS with the double-fault stack    arch/x86_64/hal     C, trusted
    (gdt.c, idt.c)
  Generalized TLB model and the shootdown    vm                  Lean, proof only
    protocol (tlb.lean)
  Kernel virtual area: map, unmap, the       vm                  Lean-emitted
    shootdown (kva.lean -> kva.c); the lock
    and in-flight record (kva_table.c) and
    the entry encodings (kva_prims.h) trusted
  Kernel virtual area region allocator       vm                  Lean-emitted
    (runs of pages, kva_region.lean ->
    kva_region.c); the storage and its start
    (kva_region_table.c) and the bad paths
    (kva_region_prims.h) trusted
  Kernel page tables, the direct map, the    arch/x86_64         C, trusted
    TLB primitives (mmu.c)
  Cross-calls: mailbox, counted wait         concurrency         Lean-emitted
    (xcall.lean -> xcall.c); the handlers
    (xcall_handlers.c) trusted
  Thread cache, thread_alloc, thread_free    threads             Lean-emitted
    (thread_alloc.c)
  A unit made and reset, the reaper's loop   threads             C, trusted
    (thread_alloc_unit.c)
  Thread exit and the reaper's pass          threads             Lean-emitted
    (thread_life.lean -> thread_life.c)
  Core lock (ticket spin, preempt off)       concurrency         Lean-emitted
  Wake list (push-only, drain-all)           scheduler           Lean-emitted
  Thread table and state transitions         threads             Lean-emitted
  Run queue, select, stub wake, tick, idle,  scheduler           Lean-emitted
    preempt
  Tick stub and pending-flag handoff         time                Lean-emitted
  Shared Lean language: syntax, semantics,   model/              Lean
    printer
  QEMU runner, serial-grep harness           tools/, test/       scripts

"Trusted" means: not proved; modelled as primitives whose axioms are
listed in arch/x86_64/INVARIANTS.md, in the manner of the cli/sti
entries there. The trusted base of the MVP is roughly a thousand lines
of asm and C, and each piece is listed there before it is merged.

"Lean-emitted" means: written as terms in the model/ language, proved,
and printed to C by the same build, as arch/x86_64/hal/intr.lean does.
See README.md, "Models and proofs".


Designs
-------

Three designs gate the work. The first is the long pole and starts in
parallel with milestones 1 to 3.

1. The C subset and its concurrent semantics (model/). EXISTS as of
   2026-10-27: model/Lang.lean (structured statements with explicit
   atomic load/store/fetch-add/CAS, compiled to a flat instruction
   list so each CPU has a numeric pc; a printer over the structured
   form) and model/Sem.lean (n CPUs over shared globals, one atomic
   instruction per step, an interleaving chosen step by step,
   reachability, and the invariant-induction lemma). Validated by the
   core lock, thread and wake-list proofs. Added since: indexed
   references (arrays by thread or CPU id), a `choose` for test
   programs, the CPU's own index as an expression, `xchg` (atomic
   exchange, for the wake list), `mul` (index arithmetic), `call`
   (a callee's statement, inlined for the proofs and printed as the
   C call: the run queue inlines the core lock this way), functions
   returning a value, and ghost locals (declared unused in C). Still
   missing, added as modules need them: interrupts as the environment
   injecting a stub program onto a CPU. intr.lean keeps its own bool-only machine for now; folding it
   into model/ is a later cleanup.

2. The CPU control block and the thread table. Each CPU has a CPU
   control block (CCB): one block per CPU, cache-line aligned and
   padded to whole lines (128 bytes on x86, to defeat the adjacent-
   line prefetcher), reached through the GS base. The CPU id is a
   dense logical index assigned at bring-up, never the APIC id, and
   is used as an array index exactly once, to compute the GS base.
   Cross-CPU access to another CCB happens only where the design
   requires it: stealing and remote wake.

   Lines inside a CCB are split by writer, which is what actually
   prevents false sharing:
     lines 0 and 1, owner-written and hot: current thread, preempt
       count, local need-resched, tick count, the loaded space;
     line 2, remote-written: the wake list head (remote stubs push
       with an exchange) and the cross-call mailbox head (initiators
       push with an exchange);
     line 3 onward: the run queue locks and the queue heads, then the
       idle thread.

   The run queue is intrusive. The CCB holds heads only: a FIFO per
   priority level plus a bitmap of non-empty levels, so select is a
   find-first-set. Link fields live in the thread's own struct and
   are written by whichever CPU holds the queue lock the thread is
   on. A thread record is whole lines with the same split: state and
   wake-list link (remotely written) on a different line from saved
   context and stack pointer (written only by the running CPU).
   Records come from the slab, class-aligned, through the thread
   cache (8b); a CPU's idle thread is the last lines of its CCB.

   The CCB table is allocated early in boot, before any other CPU
   runs, from the first physical pages handed over by the boot
   allocator, sized by the CPU count discovered at bring-up, and
   published at a globally visible address. This is the first dynamic
   allocation in the kernel and predates the slab allocator; the boot
   allocator (memory_management/) is a bump allocator over the
   multiboot memory map and nothing more. Hence the MVP's "nothing
   allocates dynamically" rule has exactly one exception, and it is
   this table. The slab allocator is not an MVP item.

   Cache geometry is a performance property, not a correctness one.
   The Lean model stays abstract (arrays indexed by cpu id and thread
   id); alignment and line splits are a printer concern, and the
   build checks them with static assertions on sizes and offsets. No
   theorem mentions a cache line, so the layout and the select
   function can change (an ordered structure for the lag-bound
   scheduler, later) while the conservation proof stays.

   These layouts are shared between asm and emitted C, so either the
   Lean printer emits the struct definitions or the asm reads offsets
   from a generated header.

3. The interrupt return path. The HAL guarantee "honours need-resched"
   is implemented in the ISR exit asm: if need-resched is set and
   preemption is enabled, call the scheduler before iret. The one
   place asm calls proved C. The scheduler's "interrupt threads
   preempt" bound depends on this contract being stated precisely.


Proofs, in order
----------------

1. Core lock: mutual exclusion, release-only-by-owner, FIFO among
   spinners, and a CORE_MAX step bound per critical section, under
   the interleaving semantics. First concurrent proof; it validates
   design 1. DONE for mutual exclusion (concurrency/corelock.lean,
   over model/Lang.lean and model/Sem.lean, any number of CPUs, every
   interleaving). FIFO and the step bound are not yet stated.
2. Thread conservation: every thread is in exactly one of running,
   runnable, waking, blocked (root INVARIANTS.md), over the thread
   table's transition functions. DONE (threads/thread.lean): over the
   state word and per-CPU current, for any number of CPUs each
   forever picking a thread and trying to run or wake it, no two CPUs
   run the same thread (running_unique), current agrees with state
   (current_running), and a WAKING thread has one waker
   (waking_unique). The claim and wake CASes are what make it true.
   Membership in a run queue or wake list is proof 3.
3. Run queue and wake list: a thread is on at most one queue or list;
   select returns a highest-priority runnable thread; every push is
   drained exactly once; stub wake is bounded, lock-free, and callable
   masked. Liveness and the fairness lag bound wait for a calibrated T.
   3a, the wake list, DONE (scheduler/wakelist.lean): for any number
   of CPUs each forever blocking a thread, waking one onto any CPU's
   list, or draining its own, the lists and the drainers' private
   chains are duplicate-free and pairwise disjoint (chains_separate),
   WAKING is exactly "won the wake CAS or on a list or chain"
   (waking_in_flight), the drain's RUNNABLE store is to the head of
   its own chain (drain_pops_head), and a PENDING link has exactly one
   CPU about to write it (pending_has_linker). The push is exchange
   plus two stores, straight-line; the drainer spins on PENDING for
   that one store. 3b, the run queue, DONE (scheduler/runqueue.lean):
   per-CPU FIFOs per priority level under per-queue ticket locks
   inlined from corelock.lean, for any number of CPUs each forever
   arriving a thread (the wake CAS, then sched_enqueue on its own
   queue) or picking from any queue (own or another's: a steal),
   running it, and yielding or blocking it. Proved: the FIFOs are
   duplicate-free and pairwise disjoint (queues_separate); RUNNABLE is
   exactly on-a-FIFO-and-not-mid-insert or just-popped
   (runnable_iff), WAKING and RUNNING threads have exactly one owner
   (active_owned) and are on no FIFO outside the inserting section
   (owned_off_fifo), BLOCKED threads are nowhere (blocked_nowhere);
   the pop takes the head of the lowest non-empty level with every
   level above empty (take_is_best); the claim CAS after a pop always
   wins (claim_wins); no two CPUs are in one queue's lock section
   (lock_exclusive); and a CPU in a lock section leaves it within
   SECTION_MAX = 26 + 10 * NPRIO of its own model steps
   (section_bounded, by a ranking function). The two halves compose
   through the state word: 3a ends with the drainer holding a WAKING
   thread exclusively, which is what 3b's arrive begins with.
4. Handoff protocol: every stub execution is followed by a handling
   pass that begins after the stub's store. DONE 2026-10-29
   (time/handoff.lean, emits time/handoff.c): over one CPU with the
   thread pinned to it, the thread is never blocked with the flag
   set (blocked_clean), blocks only under the mask with the flag
   clear (block_clean, masked_before_block), and the flag is cleared
   only by the thread's exchange, which then handles. Pinning is what
   makes the argument go through; see "Pinned interrupt threads".
5. Idle is honest: the idle loop halts only with queue and wake list
   empty and interrupts unmasked, and sti-then-hlt has no window.
   The sti;hlt half is done (intr.lean, wait_no_window, milestone 3);
   the queue half waits for the run queue.

3c. The scheduler loop (scheduler/sched.c: schedule, sched_finish,
   thread_start, thread_create) as a program over the proved
   primitives plus ctx_switch as a primitive, proving that the
   composition keeps the thread-table and run-queue invariants, that a
   thread is published only after its stack is dead, and that
   ccb.current is consistent at every store. Needs calls between
   functions with results in the model (partly there) and a primitive
   that swaps the running program's pc and locals.

Model, in this order: (a) DONE 2026-10-28, the all-RMW reduction
(`ReachT_storeFree`) applied to the core lock; (b) DONE 2026-11-09,
the thread state machine under TSO, by a theorem rather than a port
(model/Lag.lean: the lagging SC state, each store at its flush),
applied to it and to the run queue; (c) DONE 2026-11-05, the
data-race-freedom theorem for TSO (model/DRF.lean), for one lock;
applying it to the locked code is per module; (d) later, a
release/acquire model for aarch64 and riscv.

After the MVP, which has no blocking: the adaptive lock and the
priority-lending invariant (effective priority is maintained at every
step and the scheduler dispatches on it), and the static rank-order
theorem over program text. Then the cross-call facility (every target
runs the handler exactly once before the initiator's wait returns,
within its bound; a two-party protocol like the handoff), and, in
vm/, TLB coherence: after unmap returns no CPU can reach the old
frame through that address, which needs a per-CPU TLB in the model
that fills from current PTEs and empties on the flush primitives.

Boot, context switch, APIC, IDT, the kernel page tables and the TLB
instructions are not proved; they are primitives with stated axioms,
kept small.


Decisions
---------

Boot protocol. DECIDED: multiboot1 loaded directly by QEMU's -kernel,
with our own long-mode entry and our own AP trampoline. No bootloader
binary, no ISO. QEMU's loader wants a 32-bit ELF wrapper or the
a.out-kludge header fields for a 64-bit kernel.

APIC mode. DECIDED: x2APIC through MSRs, with QEMU's max CPU model.
Primitives are rdmsr and wrmsr only. xAPIC MMIO comes with real
hardware.

CPU discovery. DECIDED: broadcast INIT and SIPI to all-but-self; APs
register themselves. No ACPI parsing in the MVP.

Timer calibration. DECIDED (2026-10-29): the boot CPU measures the
APIC timer against PIT channel 2 for one period and every CPU
programs that count; T = 10 ms, recorded in arch/x86_64/INVARIANTS.md.
Deadlines (callouts, sleep) are in a CPU's own ticks. TIMER_SLOP
waits for a one-shot source.

Pinned interrupt threads. DECIDED (2026-10-29): an interrupt thread
is pinned to its stub's CPU. Each CPU has a second run queue, the
pinned queue (index MAX_CPUS + cpu), served before its stealable
queue and never read by stealers; the proved run queue code is
parametric in the queue index, so it is reused unchanged. The
stub-to-thread handoff is then serialised by the CPU's interrupt
mask (the thread re-reads the flag and blocks under one mask; the
switched-to thread publishes the block before unmasking), which is
what time/handoff.lean proves. Alternative considered: a permit bit
in the thread state word (park/unpark), general but a rewrite of
proofs 2, 3a, 3b and 3c; see the next decision.

Blocking across CPUs. DECIDED (2026-10-29): a sleep-queue core lock
held across the switch, the Solaris discipline. The problem: a thread
on one CPU waking a thread about to block on another can lose the
wake, because thread_wake is a CAS from BLOCKED and BLOCKED is
published after the switch. Milestone 6 avoids it for interrupt
threads by discipline (arm the wake source and block under one mask
on the home CPU, waker pinned there), which stays as is. The general
answer: sleep queues are a scheduler structure, hashed by wait
channel, each under a core lock of class sleepq. A thread blocks by
taking its channel's sleepq lock, testing its condition, inserting
itself, and calling schedule still holding the lock; the thread
switched to publishes BLOCKED and then releases it (sched_finish).
A waker takes the same lock, so it sees the sleeper either before its
test or after its publish, never between: "No lost wakeups" in
concurrency/INVARIANTS.md. Consequences: (1) a core lock is owned by
a CPU, not a thread, and the sleepq lock is the one lock released by
a different thread than acquired it, on the same CPU; (2) schedule
entered holding a sleepq lock takes over its preemption reference
rather than adding one, so the count stays 1 across every switch;
(3) the sleepq critical section spans two program texts, the
blocker's test-and-insert and sched_finish, with the switch between,
and CORE_MAX covers it (loop.lean already step-counts the switch);
(4) sleepq ranks before rq in the scheduler layer, because schedule
takes rq locks under it (concurrency/LOCKORDER); (5) a stub can never
wake a thread on a sleep queue, so stubs wake only pinned handoff
threads through wake lists, as now; (6) an uncontended adaptive lock
release must not take the sleepq lock, so the lock word carries a
waiters bit; (7) while a thread sleeps, its sleepq lock is its thread
lock: the stable view of its state and blocked-on chain that
priority lending walks (turnstiles; see "Wait queues"). Alternative
rejected: a permit bit in the state word (a wake that finds the
thread RUNNING sets it; a block with it set becomes a yield). Cheaper
to prove and keeps the state word the only synchronisation atom, but
gives lending no stable view of a sleeping thread; rejected because
priority inheritance and its structures are planned. The release is
in the emitted loop (2026-10-29): the blocker records the lock's
index in ccb.block_lock before schedule(SCHED_BLOCK); sched_finish
clears the slot and serves the lock (corelock_serve, the release's
lock half, concurrency/corelock.lean) after the BLOCKED and current
stores; the lock table is scheduler/sleepq.h. The lock's protocol
(acquire in the blocker and the waker, serve in the finisher) is
proved with the first adaptive lock.

Locks. DECIDED (2026-10-27): two kinds. Adaptive locks (spin while
the holder runs, else block; holder preemptible; transitive priority
lending; barging release) for everything above the scheduler core.
Core locks (ticket spin, preemption off, interrupts on, section
bounded by CORE_MAX, proved by step counting) for the scheduler's own
structures. Stubs take no locks; they push onto per-CPU lock-free
wake lists. Idle never blocks. A masking core lock is permitted only
for a structure a stub writes, and the aim is none. Lending is
charged to the thread's own fairness share. Spelled out in
concurrency/INVARIANTS.md.

Lock order. DECIDED: a global ranking by layer, then by class rank
within a layer, then ascending CPU id for per-CPU instances; lower
layers never call up holding a lock. Registered in
concurrency/LOCKORDER; proved over program text for Lean-emitted
code, asserted in debug builds for trusted C.

Layer cycle. DECIDED by the owner (2026-11-13, about 00:15 UTC):
files and vm call each other (page cache versus backing store), and
the pager interface is split so that one direction never holds a
lock across the call. Which direction follows from the ranking
already settled, files above vm (concurrency/LOCKORDER): a call
from files into vm (a write or a truncate finding or dropping
cached pages; exec mapping frames) is made under the file layer's
locks and takes vm's beneath them; a call from vm into files (a
fault asking for a page's contents) is made with no lock of vm
held. So a fault that needs a page from a file records what it
needs, releases the space's lock, calls the pager, takes the lock
again and looks again: the mapping may have changed while it was
away, and it then retries or gives the frame back. That recheck is
the price, and it is the fault path's to prove. (This reading, the
caller in vm holding nothing, is the coordinating session's of the
owner's words; the other, the caller in files holding nothing,
would turn the ranking over.) Owed, the larger model's and not
started: the interface itself as a design paragraph (the two
calls, what each may hold, what each may assume on return), then
memory objects and the page cache over it (the virtual-memory
row); with them a file's mmap, SIGBUS past the end of a file in
the loader, and copy-on-write's mark moved from the entry to a
mapping record.

Wait queues. DECIDED (2026-10-29, amended 2026-10-31): turnstiles
(Solaris). Every thread owns one turnstile, allocated with it; a lock
has no queue storage beyond one word naming its active turnstile (0
uncontended). The first thread to block on a lock donates its
turnstile to the lock; later blockers keep theirs; a woken head takes
the next head's turnstile and the next head's becomes the lock's, so
every thread leaves with one and the active turnstiles are exactly
the contended locks. The lock's chain, chosen by its class and then
its address (since 2026-11-11; by its address alone before), names
the sleepq lock that guards its turnstile, the one held across the
switch ("Blocking across CPUs"); there is no chain list and no free
list, both of them walks the 2026-10-29 text had and the proof would
have paid for (block and wakeone are O(1)). A blocker takes the chain
lock, re-tests the lock word, appends itself to the turnstile's FIFO,
records the chain in ccb.block_lock and switches; a waker takes the
chain lock, pops the head, swaps turnstiles and wakes it. The
turnstile records the lock, head, tail, a count of waiters and, when
lending arrives, the inheritor; its sleep queue is FIFO now and
priority-ordered then. The adaptive lock word is the owner's id
with a waiters bit: set under the chain lock by a blocker before its
re-test, read by the releaser's fast path, cleared under the chain
lock by the waker when the count reaches 0. Rejected: a wait queue
embedded in each adaptive lock, which costs every lock the queue's
storage and gives lending no single place per blocked thread to look.
Proofs: concurrency/adaptive.lean (the word protocol and no lost
wakeups, with the turnstile call-refined to membership and a count)
and concurrency/turnstile.lean (the structure under the chain lock),
both emitted.

Lending. DECIDED (2026-11-11): priority lending follows the Solaris
turnstile (illumos, usr/src/uts/common/os/turnstile.c, "Big Theory
Statement for turnstiles") in semantics and, where this project's
rules allow, in implementation. Of the four choices the proposal
below leaves open: (a) is the proposal's counters, by the owner's
choice over Solaris's list of inheriting turnstiles (`t_prioinv`
under `t_pi_lock`): a count per priority level in each thread, moved
by fetch-and-add under the turnstile's chain lock, new level before
old. The two give the same effective priority here (a sleeper's
level only rises, and base priority is set at creation), the counts
need no new lock class, and every write is a read-modify-write.
(b) is the proposal's walk in lock order and
not Solaris's try-lock and restart, because nothing bounds the
restarts and "eventually" is not a bound (root INVARIANTS.md); it is
the same hand-over-hand walk, with the order fixed by how chains are
hashed, a device turnstile.c itself uses for its user-level mutexes.
The rank discipline is what makes this possible and is not by itself
enough: it orders the adaptive locks, so every waiting chain ascends
in rank, but the walk's locks are the turnstile chains' sleepq locks,
and a lock's chain is chosen by a hash of its address, so two walks
can meet the same two chains in opposite index order. Making the
chain index monotone in (layer, rank) carries the one order to the
other. LOCKORDER's rank column is corrected first, where a row
contradicts the rule: slab below frame, tty below console. Both are
done (2026-11-11): the ranks, and adaptive_chain, which takes a
lock's class (adaptive.h, enum adaptive_class, in LOCKORDER's order)
before its address. With NSLEEPQ 16 and twelve classes a class has
one chain; a wider table gives each a band.
(c) is Solaris's queue, as proposed: descending effective priority,
first in first out within a level, a sleeper whose level changes
going to the back of its new level. (d) is Solaris's
`thread_change_epri` in this kernel's locks, as proposed: a RUNNABLE
thread is requeued under its run queue lock, a RUNNING one is left
to its next enqueue, a releaser whose level falls sets its own
need-resched; the run queue is then entered by effective priority,
which it is not today (sched_enqueue is passed the base priority).
The edit to adaptive.lean's test (point 5 below) waits until the
first wave's other rows have landed, since every session pays its
rebuild; the levelled turnstile, the record and its lock, and the
scheduler's side come first. Built so far (row B1): the run queue
is entered by t->epri; LOCKORDER's ranks agree with the nesting; the
record of (a) is concurrency/lend.lean, where the count per level is
two words that only grow, `lent` and `back`, since the model's
language has an atomic add and no atomic subtract (`lent_covers`: a
turnstile whose words say it lends is counted at every instant). A
Solaris-style record with a per-thread lock was also proved before
(a) was settled and is not in the tree. The effective priority is a
function of the counts and the base (`best`). The scan that reads
it while the counts move is in (2026-11-11, row B1b in the gap
before the levelled turnstile: `lend_epri` in lend.c, proved in
concurrency/lend_scan.lean). It is not a snapshot; `scan_bounds`:
its result is the base or a level lent at some instant of the scan,
and every level above the result was not lent at some instant of
it, so (`scan_covers`) a level lent throughout is at or below the
result; under SC and x86-TSO. The order of the two reads is part of
the proof: `back` first, since the other order passes a level that
two lendings in turn kept lent throughout (found by
concurrency/lend_scan_sim.py before the proof). Who stores the
result in t->epri belongs to (d)'s requeue. The proposal as written, for the record (row B1):
nothing is implemented, and three of the choices below are not
forced. What is forced, by decisions already made and by what is now
proved. (1) Lending is not a remedy for barging. A woken thread
contends again and can lose without bound (`barging_starves`); only
handing ownership to the thread woken changes that, and "Release
wakes one" decides against it. Lending bounds something else: how
long a holder is kept off a CPU by threads of lower priority than a
thread blocked on its lock. (2) The guarantee cannot hold "at every
instant". A barger's compare-and-swap takes a lock whose turnstile
still holds sleepers, and at that instant no code has run on their
behalf. What does hold has `wake_coming`'s shape, with priorities:
for every thread blocked on l, the holder of l inherits at least its
priority, or a releaser of l is between its clear and its wake, or a
thread of at least that priority is on its way to l's fast path. The
third is why the wake must take the highest-priority sleeper, oldest
within a level: the thread on its way then runs ahead of whatever
would keep the barger off a CPU, and when it finds the barger not
RUNNING it blocks and lends. concurrency/INVARIANTS.md, "Priority is
lent", is to be reworded so. (3) The lender is the blocker, under the
chain lock it already holds: turnstile_block reads the owner word
after enrolling, and that owner becomes the turnstile's inheritor.
Nobody else knows both ends, and the chain lock is the one stable
view of the turnstile ("Wait queues"). (4) The releaser unlends
itself, in the section it already enters when the flag is set; a
release that takes the fast path has no waiters and nothing lent
through that lock. (5) adaptive.lean's test must let a holder be off
its CPU. It is the only state in which a waiter blocks (`never_blocks`
is this fact from the other side), so lending cannot be modelled, or
its absence shown wrong, in the program as it stands; the edit that
mends the one is the edit the other needs, and they should be one
change to adaptive.lean. Proposed, where there is a choice. (a) How
much is lent is counted, not recomputed: a thread carries NPRIO
words, lent[t][p] the number of turnstiles whose inheritor is t and
whose best waiter is at level p, moved by fetch-and-add under the
turnstile's chain lock (add the new level before taking away the
old, so a reader never sees less than is lent), and its effective
priority is its base or the best level with a count, whichever is
higher. Every write is a read-modify-write, so the x86-TSO form is
`ReachT_storeFree`'s, and the equation is model/Count.lean's shape.
Against it: a per-thread stack of held locks walked at release,
which races a lender arriving during the walk and needs a retry no
step count bounds. (b) Transitive lending walks in lock order. If
the inheritor is itself asleep, on l2, its level in l2's turnstile
changes and l2's inheritor must hear of it, which needs l2's chain
lock under l's. Rank order makes every waiting chain ascend
(a thread asleep on l2 holding l took l2 after l), so if a lock's
chain index is monotone in its class rank, with the address hash
below that, the walk takes sleepq locks in index order, which is the
nesting LOCKORDER already allows a requeue; adaptive.lean takes the
chain to be any function of the lock, so its proof stands. The walk
is at most one hop per adaptive class and lengthens the sleepq
section by that factor, a new symbolic constant. Against it: one
global lending lock (simpler, and a point every contended block in
the kernel passes through), or Solaris's try-lock and restart
(unbounded). (c) The turnstile's queue becomes a FIFO per level,
doubly linked as the sleep queues' lists are, since a sleeper whose
level rises is taken from the middle; turnstile.lean's proof is
redone on that structure, and turnstile_fifo.lean's order becomes
"highest level, oldest within it". (d) A thread made RUNNABLE at one
level and lent another is requeued by the lender under that CPU's
run queue lock (sleepq before rq, as now), with the reschedule
interrupt if it now outranks what runs there; a RUNNING thread is
left to its next enqueue; a releaser whose level falls sets its own
need-resched. Order of work if (a) to (d) stand: the preemptible
holder in adaptive.lean's test; the counts and the reworded
guarantee as an invariant beside adaptive_live.lean; the levelled
turnstile; the walk; the scheduler's requeue. Not proposed: lending
to spinners' targets (a holder that is RUNNING needs none), to
futexes (decision 12), or by idle, which never blocks.

Memory model. DECIDED (2026-10-28): the protocol proofs are against
the sequentially consistent semantics in model/Sem.lean and the C is
emitted with acquire/release atomics, or with plain assignments for a
word the module says is accessed under one lock alone (`Ctx.plain`,
2026-11-04: the C then says what the proof uses). model/TSO.lean is an
operational x86 total-store-order semantics with store buffers and a
`fence`; its store-buffering litmus is reachable there and proved
unreachable under SC. The bridge from SC to TSO is handled by the
kind of module:

  All writes are read-modify-writes (no plain store): TSO reduces to
    SC by `ReachT_storeFree`, and the module states its TSO theorem
    by reduction. The core lock does (`mutual_exclusion_tso`).
  Plain stores read by remote CPUs through RMWs (the thread state
    machine): justified by model/Lag.lean (2026-11-09), proved once
    like the DRF theorem below. The store and the remote exchange
    race by design (the exchange fails on the old value with the
    store still buffered), so no SC execution with the store first
    explains it; the one with each store at its flush does. A module
    states the windows (the pcs from a plain store to the next
    read-modify-write, by `decide`) and the words a CPU may plainly
    load inside one, which no other CPU may write (`Stable`: none
    for the thread state machine; a FIFO's head and tail under its
    queue's lock for the run queue). Every TSO-reachable state then
    has (`lag_tso`) an SC-reachable state with its memory itself, in
    which a CPU with stores pending is still at the oldest of them,
    and (`lag_view`) an SC-reachable drained view, the DRF theorem's
    conclusion. Applied: threads/thread_tso.lean,
    scheduler/runqueue_tso.lean. Excluded: a plain load, inside a
    window, of a word another CPU writes (Owens's triangular race),
    and a `switch` with a store pending, which is the next kind.
  A switch with stores pending (the scheduler loop, which stores
    `prev`, `prevst` and `next` in its CPU's control block and
    switches, the resumed thread loading them back): justified by
    model/Switch.lean (2026-11-11). DECIDED there, what a switch
    does to the store buffer: nothing, and the save is in it. The
    buffer is the processor's; ctx_switch (arch/x86_64/hal/ctx.S)
    has no locked instruction, so the outgoing thread's stores are
    still pending when the incoming one runs and it reads them from
    the buffer; and the save is itself plain stores (the pushes, the
    stack pointer), in the same buffer behind them, invisible to
    other CPUs until flushed. model/TSO.lean's switch has the first
    half only (it writes the context table at once), so the machine
    is a new one beside it, `stepF`: a buffer entry is a store or a
    save, a switch resumes what its own CPU sees, a flush moves the
    oldest entry of either kind; for a program with no switch it is
    model/TSO.lean's machine step for step (`reachT_reachF`). No
    fact of the hardware is added: it is the per-CPU FIFO buffer of
    arch/x86_64/INVARIANTS.md read against ctx.S's text. (The other
    course, a switch that drains, would have needed an MFENCE or a
    locked instruction in ctx.S, a cost on every switch to buy a
    simpler theorem.) The theorem is model/Lag.lean's with saves
    among the entries: the SC state lags behind each CPU's oldest
    pending entry, a switch with stores pending extends the run,
    which goes on in the resumed context, and the flush of a save is
    the SC switch. Beside the windows and the stable words a module
    gives the contexts a windowed switch may resume, which no other
    CPU saves or prepares meanwhile (`CStab`), and where a switch
    resumes (`resume`), from its SC invariant. Then `switch_view`,
    the drained view (saves included) is SC-reachable;
    `no_stale_load`, no CPU is at a switch that resumes a thread
    whose save is in another CPU's buffer, given the SC fact that no
    CPU is about to resume what another is about to save
    (ownership), which is what makes the context table a sound
    account of the stacks; and `pending_save`, while a save is
    pending the SC invariant speaks of the machine's own memory at
    the instruction that made it. Applied: scheduler/loop_tso.lean,
    to the program the C is (scheduler/whole.lean's, the loop with
    the real run queue and wake list in its calls; loop.lean's own
    program has stand-ins there whose plain stores are not the C's).
    Its stable words are the CPU's own control block (`me` is the
    CPU's index wherever it is used, and not between a switch and
    its reload) and a FIFO's head and tail under its queue's lock;
    the wake list's link is not loaded inside a window there, the
    drain's enqueue releasing a lock first, so the loop needs no
    stale reader. Found on the way to stating it: nothing drains
    between the switch and the publication of `prev` on the block
    path, and nothing needs to: BLOCKED is stored behind the save in
    the same buffer (`pending_running`: a thread whose save is in a
    buffer reads RUNNING in memory itself), so a waker's
    compare-and-swap succeeds only on a thread whose context is in
    the table (`blocked_saved`), with a sleep-queue lock or without.
    Excluded: an interrupt inside a window (a stub is a CPU of its
    own in the model; row M2b has the two levels of one CPU sharing
    a buffer), and a plain load of an unstable word, as above.
  Plain stores inside lock sections (the run queue, every future
    locked structure): justified by the data-race-freedom theorem
    for TSO, proved once (model/DRF.lean, `drf_tso`) and applied
    generically, never by porting a locked module by hand. A module
    states the pcs between its lock's acquire and release (the
    release a read-modify-write), the protected words, and the
    discipline by `decide`; the lock's mutual exclusion is the
    hypothesis, from its SC invariant. Every TSO-reachable state
    then has an SC-reachable view with the same pcs, locals and
    contexts and memory with the buffers drained. Several locks (a
    run queue per CPU, a chain lock per chain) are the footprint
    form, `drf_tso_foot`: the module gives, per CPU, the words its
    buffer may hold (a predicate on the SC state, so a queue's
    members can be named), proves in SC that footprints and accesses
    are apart, and the locks' mutual exclusion enters there. Applied:
    the turnstile (turnstile_tso.lean), the kernel virtual area
    (kva_tso.lean, the one-lock form), the address-space program
    (space_tso.lean, the footprint form: a lock per space, the
    footprint keyed by the CPU's id, the switch's ghost words carried
    at every pc), the frame allocator (frame_tso.lean, the
    footprint form for one lock: a frame's first owner mark is an
    exchange outside the section, so the footprint leaves an unborn
    thread's frame's owner word out) and the descriptor tables
    (files/fd_tso.lean: a table's slots are stored under its lock,
    by the copy that fills it and by the last put that closes it, so
    the footprint is by the SC invariant's stake, at most one CPU's
    per table; a new table's count is stored outside any section,
    and its footprint is "the one share is mine", kept apart by the
    count theorem; files/fscontext_tso.lean the same for the
    contexts, where that footprint also covers a new context's root,
    current directory and umask, stored by fscontext_new with no
    draining instruction after them). Unlocked reads and the
    walker-read pte are still per-module. Not the form for a word a
    remote CPU reads by a read-modify-write while its owner stores it
    plainly: the thread state word (the run queue's RUNNABLE and
    BLOCKED stores against a waker's compare-and-swap of any thread,
    the sleep queue's block) races by design, a failed exchange
    being an answer the protocol allows; that is the second kind
    above, model/Lag.lean's. (The descriptor allocator's free was
    modelled so, a plain store of `tlive` against an allocation's
    compare-and-swap; it is an exchange since 2026-11-10, which is
    what the C does: kfree takes the slab's lock before the memory
    can be handed out again.)
  A plain load, with a store pending, of a word another CPU stores,
    where the reader waits out the one value it can read stale (the
    link of an exchange push): justified by model/Wait.lean
    (2026-11-11), proved once like the two above. The wake list's
    drain is the case (scheduler/wakelist.lean): it stores a
    thread's RUNNABLE and then loads the next thread's link, which a
    pusher stores plainly, so it can hold the link PENDING after the
    pusher's later compare-and-swap has seen the old state, an order
    no SC execution has; the drained view is not SC-reachable. But
    the stale value is thrown away: the drain spins on PENDING and
    loads again. So a reader that has read only PENDING has not
    read, and (`wait_view`) every TSO-reachable state has an
    SC-reachable one with its memory as drained and its CPUs, but
    that a reader in its spin is there still at the load. It is
    model/Lag.lean's simulation with three additions. A load at a
    site that reads the stale value is no step of the SC state; the
    module gives the sites, the value and the spin relation, closed
    by cases on the spin's pcs (`Spin`), and its stable set may then
    grow as the awaited stores are made. A window is a set of CPU
    states, so a load stable on some paths only is asked for there.
    And a store its readers wait out may be made early in the SC
    state (`Tolerant`: executed with the buffer empty over a word
    that holds the stale value, read by others only at a site), so
    that its CPU does not lag behind it; what the module says of a
    word whose store is pending so (`Late`) is kept by every step
    but another CPU's load of it, the one step the simulation never
    takes. Applied: scheduler/wakelist_tso.lean (no early store; the
    stable set the written links of the drainer's private chain) and
    concurrency/xcall_tso.lean, the same push per mailbox, which is
    what the second and third additions are for: with no target the
    initiator reads its count with the argument stores pending, a
    stable word only while no mailbox is counted (the window says
    `k` is zero there); and after its last link's store it reads the
    count with that store pending, where it must not lag, so the
    link is the early store. `Late` there is: the mailbox still owes
    the run and no drain has read the link; whence `return_drained`,
    no store is buffered when an initiator that counted a mailbox
    returns, its frame going with it. Excluded: a `switch` anywhere
    in the program.
  A stub's buffer (2026-11-11, row M2b): nothing is assumed of the
    hardware at an interrupt. The three theorems above are of
    model/TSO.lean's machine, a buffer an agent, and under the
    interrupt discipline (HACKING.md, recipe 12) a CPU's two agents,
    its thread level and its stub, share one. The two modules a stub
    takes part in had bridged that with an axiom line in
    arch/x86_64/INVARIANTS.md, that an interrupt's delivery drains
    the store buffer and its return is serializing, which no one had
    checked against the SDM. It is retired, not confirmed.
    model/TSOIrq.lean is the machine with one buffer a CPU (`ReachI`:
    a stub's load forwarded from the interrupted code's pending
    stores, its locked instruction draining them, what it leaves
    pending left to the code it returns to; nothing drained at its
    start or its end), and `share_sim` its theorem: where no load is
    made with the other level's stores pending, every state it
    reaches has a state of model/TSO.lean's machine over `n + n`
    agents with its memory and agents, each CPU's buffer an
    interleaving of its two levels' there; a locked instruction's
    drain is flushes that machine's environment could have made
    (`share_view`: the same of the drained view). `Fwd` in the same
    module is why a hypothesis is needed: a stub that loads the word
    the code under it has just stored reaches a state no run with a
    buffer an agent has. The hypothesis is pc sets checked by
    `decide`, and the two modules meet it in two ways. The
    cross-call's stub brackets itself: its first access is its
    mailbox's exchange and its one store is followed by the
    acknowledgement's locked add, so it begins by draining the buffer
    and returns with nothing in it, by its own instructions
    (concurrency/xcall_tso_irq.lean; `return_drained_irq`: at an
    initiator's return its CPU's buffer is empty unless its stub is
    at its acknowledgement with its ghost word pending). The wake
    list's stub does not: it returns with its link's store pending,
    and the interrupted code goes on with a stub's store in its
    buffer. But a stub loads nothing, and a thread level loads only
    in the drain, which begins with the head's exchange and runs
    masked (scheduler/wakelist_tso_irq.lean, `drainer_alone`); so
    the masking of `schedule` is what the TSO form rests on there,
    where under SC it was only what bounds the spin. A machine that
    does drain at an interrupt has only executions the model already
    has, so the theorems hold of it too. model/tso_irq_sim.py ran the
    machine on both programs first, beside a shadow with a buffer an
    agent. Assumed still: an interrupt is taken between two
    instructions of the model. Not an instance, and owed when one
    exists: a protocol in which one level loads a word the other may
    have pending (it needs the shared buffer in its own invariant),
    and the scheduler loop, whose TSO form is owed whole.
  Neither: a plain load, with a store pending, of a word another CPU
    stores, that the reader does not wait out (Owens's triangular
    race). No module has one; it needs a `fence`. (A plain load
    with a store pending is no obstacle to the first kind when the
    loaded word is never in a buffer: the descriptor table's puts
    load a file's count so, and fd_tso.lean covers them.)

Rule: no new lock-free protocol is added without saying which of the
five it is; a new all-RMW module cites the reduction. Every module
proved over model/Lang.lean now states its theorems under x86-TSO
(the scheduler loop's, the last, 2026-11-11,
scheduler/loop_tso.lean; the sleep queues' are in,
scheduler/sleepq_tso.lean, 2026-11-10, and the wake list's and the
cross-call's,
scheduler/wakelist_tso.lean and concurrency/xcall_tso.lean,
2026-11-11); the single-thread ones too since 2026-11-10
(files/rw.lean and syscall/dispatch.lean by the reduction,
store-free; files/mem_tso.lean by model/Lag.lean, a store and no
load). aarch64 and
riscv: no weak-memory model yet; until one exists their builds emit
`Ctx.seqCst` for every proved module and claim no latency bound; each
arch INVARIANTS.md says so.

Frame ownership (vm). DECIDED (2026-10-28): a frame is owned by
exactly one memory object (file page cache, shared anonymous object,
or a process's private anonymous object); address spaces hold
mappings, which are counted references, as are pins; the object
frees the frame at count zero. A mapping's reference is dropped only
after its shootdown completes. A frame mapped writable has exactly
one mapping reference, which is what distinguishes copy-on-write's
shared-read state from its private-write state by count alone. vm/
and memory_management/ state this when written: the allocator sees
frames as free or owned by one object; vm guarantees no PTE or TLB
reaches a frame without a reference holding it.

Cross-calls. DECIDED (2026-10-27): synchronous only, request on the
initiator's stack, per-CPU mailbox on the CCB's remote-written line,
acknowledgement counter. The initiator polls its own mailbox while
waiting (Solaris), so mutual cross-calls complete and the wait is
bounded. Three IPI vectors: reschedule, cross-call (high APIC
priority), stop (fire-and-forget, for panic). Handlers are an
enumerated set per architecture, bounded, lock-free, and never
initiate. The initiator handles its own CPU directly and is never a
target. Spelled out in concurrency/ and arch/.

TLB shootdown. DECIDED (2026-10-27): no PCID in the MVP, so a CR3
load is a full non-global flush and an address space's CPU set is
exactly the CPUs running it. The set is a fixed bitmask of MAX_CPUS
bits in the address space; a CPU joins before loading CR3 with a
full fence, and an initiator writes the PTE, fences, then reads the
set. Kernel threads inherit the CR3 they were switched in on and stay
in the set. Kernel mappings are global, so kernel-side shootdowns
flush per page or toggle CR4.PGE and target all CPUs. Shoot down only
on removal or permission narrowing; the fault handler tolerates
spurious faults. A frame's ownership passes from the address space
to the allocator on the last acknowledgement, not when the PTE is
cleared; batching is the same rule over a list. Per-page versus full
flush threshold: deferred, default full above a small count. vm/ and
memory_management/ owe their first INVARIANTS.md for the set, the
spurious-fault tolerance, and the ownership transfer point.
DECIDED (2026-11-02), after the model was written (vm/tlb.lean,
vm/INVARIANTS.md): (1) the model is of generalized TLBs, leaf and
paging-structure entries alike, per CPU, as the set of pairs the CPU
may hold; the hardware rule is that a CPU may derive any pair by
walking from the root it has loaded or from a pair it already holds,
so freeing a page-table page is proved by the same protocol as
freeing a mapped frame. (2) The HAL interface is three primitives
specified on that set, not on instructions: tlb_flush_local(path),
space_switch (join the set, then load), and the cross-call of a flush
to a CPU set; x86 implements them with INVLPG, MOV CR3 and IPIs, and
another architecture with its own (a broadcast TLBI and DSB, an
SFENCE.VMA with a remote fence) against the same specification, so
the vm layer is proved once. (3) A space's CPU set is exactly the
CPUs whose loaded root is the space's: an idle CPU keeps its root and
stays in the set, and an unmap in a space sends an IPI to every idle
CPU that last ran it; accepted, against a root load per idle entry.
(4) The kernel half's top-level entries are fixed at boot and copied
into every root, so a kernel mapping change is a write below the top
level; the kernel half's CPU set is every CPU. (5) Order within the
item: theory (done), the x86_64 primitives as trusted C, the
cross-call facility, then the vm code emitted from Lean and related
to the model's steps (all done 2026-11-02). (6) Pages are zeroed
before they return to the allocator. (7) DECIDED (2026-11-02), with
the first emitted vm code (vm/kva.lean): the link from an emitted vm
program to the machine is a simulation. The program's state is read
as a machine state (`Abs`): the area's leaf entries are the entries
of one table page below the kernel root, a frame's status is
reachable when an entry names it, detached when the in-flight record
`kva_op.frame` names it (the status ghost made concrete) and free
otherwise, and the kernel owner's operation and phase are read off
the pc of the CPU inside the unmap's window. Every instruction of the
program is then a stutter or a run of the machine's steps (`sim`),
the hardware's fills and evictions are interleaved freely
(`CReachC`), and tlb.lean's invariant holds along every combined
trace (`creachC_inv`), from which the clean-frame theorem is read off
(`unmap_clean_c`). The area is one level to the model: its
paging-structure pages are made by the HAL (mmu_kpte, under the
area's lock) and never freed, so they are the one table page the
model sees; a page of the area has one owner, the mapper, which is
why the test program gives each CPU its own page. Address spaces
will instantiate the same machine with their roots and sets.
(8) DECIDED (2026-11-04): address spaces instantiate the same TLB
model, in three stages. A: the space as an object (vm/space.c,
trusted): a root frame whose kernel half is the kernel root's
top-level entries (mmu_root_init), the HAL's space_switch as join
then load, destruction only with the set empty and the user half
empty. B: the user half's map and batched unmap emitted from Lean
(vm/space.lean), kva.lean's protocol with the owner the space's user
half, a lock and an in-flight record per space, the space's set as
the snapshot; the user half is one level to the model, its tables
made by a trusted mmu_upte under the space's lock as mmu_kpte makes
the area's; the test program's CPUs each own a space and switch
between it and the kernel space, so the sets are dynamic and
space_switch is matched to the model's join and load; the set's
membership is a ghost word per space and CPU in the model, the C
bitmask kept by space_switch, and the snapshot of the set and the
acknowledgements are the trusted flush primitive's, specified as for
the kernel half. C: the model gains create and destroy steps (a root
with no parent and an empty user half; a space with an empty set and
no operation in flight has its whole subtree freed), and the emitted
destroy frees a populated user half. AMENDED (2026-11-04, stage C
done): the destroy needs no batch and no shootdown. The machine
proves it (`destroy_clean`): a CPU that leaves a space drops its
non-global pairs at the root load, so a space with an empty set has
no pair of its subtree in any TLB, and `destroy` frees the whole
subtree as it stands. The emitted space_destroy is therefore the
space's lock, the trusted check that the set is empty (a path the
proof shows dead for a space destroyed by its last user) and the
trusted walk that frees the tables and frames (the HAL's
mmu_user_free), then the root and the object; the test program's
CPUs make and destroy their spaces, populated or not, and `live`
gates the abstraction. kva.lean stays the kernel half's module;
folding it into the space module is a cleanup, not a goal.

(10) DECIDED (2026-11-05): processes' shape. A group is an object
the threads of it name; it holds the one reference to the space and
the thread records borrow it (a thread's `space` equals its group's
and changes only by exec). One adaptive lock for every group's
fields, never held across a block; blocking is on a per-group wait
channel over a sleep-queue lock with a permit, so wait4, vfork and an
exec's wait for its siblings share one protocol and one proof
obligation. Group-wide events (a fatal signal, exit_group, an exec by
another thread) are flags each thread sees at its own next return to
ring 3 and nowhere else: no thread is ever ended from outside, so
every exit path is the thread's own and takes the same locks. The
zombie is freed by the wait that collects it; children of a dead
group go to init, and after init to nobody. Images are embedded
until files exist; exec builds the whole image in a fresh space and
only then takes it, so failure leaves the old image. The eager fork
was a stopgap; copy-on-write replaced it (2026-11-12, item 9) without
changing the syscall surface.

(9) DECIDED (2026-11-05): user mode's shape. A thread's space is set
once at creation and installed lazily: the HAL's return to ring 3
(user_return_prepare, after sched_irq_exit, masked) loads it if the
CPU has another root, and sets the TSS's rsp0 and the syscall
entry's stack top to the thread's own stack top at the same time, so
whichever CPU a thread returns to ring 3 from is ready for its next
entry, and the scheduler knows nothing of either. A CPU keeps the
last user root it loaded while it runs kernel threads (every root
carries the kernel half), so a space's set empties by space_evict (a
cross-call under which each member loads the kernel space) before
its destroy; a thread of the space returning to ring 3 after that is
the caller's error, checked by the destroy. The crossings are
syscall/sysret for system calls and the interrupt frame otherwise,
both landing on the same frame shape so one return path serves; the
kernel's GS base swaps at every crossing. SMEP and SMAP are on where
the CPU has them: the kernel reaches user memory only at the copy
primitive's site, between stac and clac, and a ring-3 exception runs
in thread context and ends the thread. User pages are writable or
executable, never both (space_map's prot); the model sees the bits
(tlb.lean's `Perm`, `narrow`, `widen`; item 9) and space_protect
changes them under the batch protocol (vm/INVARIANTS.md).

(11) DECIDED (2026-11-06): the ABI target. Linux 6.12's x86_64
system-call interface (numbers, register convention, errno values,
structure layouts) is what the kernel implements, call by call as
syscall/ABI.md records; the reference kernel is Alpine Linux 3.21's
linux-virt 6.12 bzImage booted under QEMU with the binary under test
as its init over an initramfs (tools/fetch-linux.sh), and the first
libc is musl 1.2.5 linked statically, built by the kernel's own
clang (tools/musl-build.sh). A static musl binary that behaves the
same on both kernels, as the differential harness in test/diff
checks line by line, is the working definition of compatible; what
such a binary cannot observe is unconstrained. The user
floating-point state is part of the thread's context (arch/
INVARIANTS.md, "Entry and exit"), saved and loaded at the crossings
rather than at the switch, because the kernel never uses it.

(12) DECIDED (2026-11-06): futexes, and what they share with the
kernel's own locks. Proposed. A futex is a sleep queue and not a
turnstile. The kernel does not know who holds a user lock (the word
is the program's), a futex wait is interruptible and timed, and a
wake takes n threads or moves them to another word; a turnstile
has an owner, is neither interruptible nor timed, and hands to one.
So the two kinds of blocking share the bottom layer and nothing
above it: the sleep-queue core lock held across the switch
("Blocking across CPUs"). (a) The key is (space, address) while
every mapping is private (item 9's memory objects bring the shared
key); it hashes to a sleepq lock and a queue under it, the queues
that decision left open. FUTEX_WAIT takes the lock, reads the word
by the user-access site that does not block (a miss is EFAULT
today; with copy-on-write and demand paging it is unlock, fault in
by the ordinary path, retry), compares, enqueues, and switches
holding the lock; FUTEX_WAKE takes the lock and dequeues. The
section is a core lock's, so a wake or requeue of many is cut into
batches of FUTEX_BATCH with the lock dropped between. FUTEX_REQUEUE
holds two sleepq locks, in index order: the one amendment to "never
nested". (b) Separation. No thread waits on a futex holding an
adaptive lock, and the futex path takes none: the key and the word
come from the thread's own space. A wait whose length a user
program chooses therefore never stands in a turnstile's chain, hold
times of kernel locks stay bounded by kernel text, and lending
never has to follow a chain into user memory. (c) Spinning is the
program's: only it can see whether the holder runs (musl spins
before it calls). The kernel adds no adaptive wait to a plain
futex. (d) No lending to a plain futex, ever: the kernel sees a word
and a queue and cannot tell a mutex from a condition variable, a
barrier or a reader-writer lock, so there is no owner to lend to.
The priority-inheriting futex (FUTEX_LOCK_PI) is not the kernel
inferring the primitive but the program surrendering it: the op
declares the word a lock with one owner whose tid is in the word,
and on contention the kernel sets the WAITERS bit by its own
cmpxchg, parks the caller on a kernel lock object whose owner is
the thread named, and lends along its own chain; release with
WAITERS set must go through FUTEX_UNLOCK_PI, which hands the word
to the top waiter, and the owner's exit hands it over marked
OWNER_DIED. The owner field is a claim made from ring 3, so the
invariant is that a group lends only to itself: the claimed owner
must be a live thread of the caller's group (private futexes only,
which is all we have), and what is lent is the waiter's own
priority, so no thread rises above a priority its group already
held; a false claim hangs or boosts only the claimant's group. No
PI form for anything with more than one owner. Not needed by a
static shell; ENOSYS until something asks, and musl reports that as
no PTHREAD_PRIO_INHERIT. (e) One sleep for every
interruptible wait: a blocked thread records its channel, whose
sleepq lock is its thread lock, so a signal's sender and a
callout's handler can find it, take that lock and unqueue it;
wait4, vfork, nanosleep and futex use it, the per-group permit
channel and nanosleep's slices go. (f) The proof is no lost wakeup
under x86-TSO, and the futex word is the first client of a plain
store outside every section: the waker's store is made in ring 3
under no lock and may sit in its buffer, the waiter's read is under
the sleepq lock, and the waker's own acquisition of that lock is a
read-modify-write that drains the buffer first. So of a waiter that
compared with v and a waker that stored another value and then
woke, either the waiter was queued before the waker's section and
is woken, or it read after the store and returned EAGAIN. The queue
and the compare-and-block are emitted, in the turnstile's shape;
the call's arguments are the dispatcher's sites (the word, the
timeout, the second word). Alternatives: futex waiters on
turnstiles (one structure, but no owner to lend to, and timeouts
and signals forced into the kernel locks' queue and proof); an
adaptive lock per bucket with a condition wait (the wait still
needs the sleepq lock under it, and a user-length wait would hold
a place in the adaptive locks' order).

(13) DECIDED (2026-11-06): what "musl running" means, and nothing
more. The next target of item 12 is the set of calls musl 1.2.5's
own runtime makes on a program's behalf, read off its source
(src/env, src/exit, src/malloc, src/thread, src/signal, src/time,
and stdio on the console): the startup before main, exit, the
allocator, pthreads, the signal calls behind sigaction, raise and
cancellation, and the clock. Not in it: files, directories, the
console as a terminal and anything a program asks for through libc
that reaches a file (item 13), the ids that set, scheduling
classes, sockets, interval timers (timer_create, setitimer),
sigwait and sigsuspend, membarrier (weak in musl, linked only when
a program calls it), and the robust list's walk at exit. Of the
set, in already: write, writev, ioctl, mmap, munmap, madvise, brk,
rt_sigaction, rt_sigprocmask, rt_sigreturn, sigaltstack, kill,
clone as fork and vfork, execve, wait4, exit, exit_group, getpid,
gettid, getppid, the ids that get, set_tid_address,
set_robust_list, arch_prctl, clock_gettime, nanosleep, uname,
prlimit64, getrandom. Owed, and the whole of what is owed:
  - futex: FUTEX_WAIT with a relative timeout, FUTEX_WAKE and
    FUTEX_REQUEUE, each with or without FUTEX_PRIVATE (one key
    either way, there being no shared mapping), EAGAIN on a changed
    word, ETIMEDOUT, EINTR, and the wake at a thread's exit of the
    word CLONE_CHILD_CLEARTID named, which pthread_join sleeps on.
    FUTEX_LOCK_PI and the rest are ENOSYS (decision 12; musl
    reports no PTHREAD_PRIO_INHERIT and uses nothing else).
  - clone as pthread_create calls it: CLONE_VM, FS, FILES, SIGHAND,
    THREAD, SYSVSEM, SETTLS, PARENT_SETTID, CHILD_CLEARTID and
    DETACHED together, with the child's stack and TLS; the exit of
    one thread leaves the group running; the thread unmaps its own
    stack and then exits (__unmapself), so nothing of the kernel
    may touch the user stack between the munmap and the exit (a
    signal cannot: musl blocks them all first).
  - mprotect as pthread_create uses it: a PROT_NONE reservation
    made readable and writable (frames given then, zeroed), and
    narrowings and widenings of mapped pages over space_protect;
    W+X is EPERM as mmap's is; PROT_NONE on a populated range is
    decision 14.
  - tkill and tgkill with a pending set per thread beside the
    group's: raise is tkill of the caller under a full mask, abort
    and pthread_cancel the same with SIGABRT and SIGCANCEL. A
    thread-directed signal is taken by that thread only.
  - clock_nanosleep (nanosleep with a clock and TIMER_ABSTIME) and
    sched_yield, trivial once the one sleep exists (decision 15).
  - mremap stays ENOSYS: musl's realloc falls back to a copy on
    that answer and a program sees no difference.
The test is a third differential program, user/t_thread.c:
pthread_create and join, a mutex and a condition variable under
contention on four CPUs, a thread-directed raise, cancellation at a
cancellation point, a timed wait that times out and one that does
not, each a "t: " line.

(14) DECIDED (2026-11-06): mprotect to PROT_NONE on a populated
range keeps the pages and their contents, as Linux does; the fix is
in the model, not around it. tlb.lean's Perm gains a state below
read-only, a present frame with no access: a change to it is the
existing `narrow` under the protocol with the frame kept, a change
from it the existing `widen` with no flush, which is sound because
x86 never caches a not-present entry and the model says so by
refusing `fill` on such an entry. In the word, P is clear and a
software bit says the frame is kept, so unmap and destroy free it
as any other and a fault on it is SEGV_ACCERR; a word with P clear
and the bit clear is unmapped as today, and mmap's PROT_NONE stays
a reservation with no frames (a change from it to anything gives
zeroed frames). IN (2026-11-07): tlb.lean's Perm has `r`, `fill`
asks it, the invariant's `cacheR` says every cached pair is
readable, `Perm.none` and `none_le`; space_prot.lean has the fourth
code (`Code`, `floor_le`, `r_iff`, the encoding with PTE_KEPT) and
`takes_right_iff` is now exactly `¬ le old prot` on the four codes;
space.lean's protect stores NONE or read-only first
(`prot - prot % 4`, the same instruction count, so no pc moved) and
its invariant carries the codes (`pProt`, `pPrm0`, `pOld0`);
space_sim's `narrow_clean_c` says read-only or none and, for none,
no pair at all; space_tso.lean restates it; the HAL's walkers treat
a kept leaf as a mapping. t_abi agrees with Linux on 89 lines, the
eight new ones a PROT_NONE round trip that keeps a byte, faults
ACCERR and leaves the neighbour writable. Rejected: EINVAL as the answer (a guard made by mprotect, a
collector's barrier and every program that reserves then
protects would be cheated), and unmapping with the frames
remembered on the mapping (copy-on-write's machinery, out of
order).

(15) DECIDED (2026-11-06): the timed, interruptible sleep. One
primitive under wait4, vfork, nanosleep, clock_nanosleep and
FUTEX_WAIT, with three wakers of the same shape: the ordinary
waker, a signal's sender (pthread_cancel's SIGCANCEL and every
EINTR) and the timer; the last two are dynamically rare, so the
construction is the one easiest to prove, not the fastest. Each
CPU's callout list goes under a core lock and a callout's function
runs under that lock, so callout_cancel from any CPU is a locked
removal that waits for a running function: after it returns the
function is not running and will not run, which the header always
promised and is now true across CPUs. The sleep: arm the thread's
own callout (one per thread, no allocation); take the channel's
sleepq lock; if the thread's timed-out mark is set, return without
blocking; enqueue; switch. The callout's function takes the sleepq
lock, sets the mark and unqueues the thread if it is there; a
signal's sender does the same with the interrupted mark. The
window between arming and enqueueing is covered by the mark, not
by ordering. On return the thread cancels the callout and clears
the marks. Lock order: callout lock, then sleepq lock, never the
reverse, and a sleepq lock is never held across arming. The proof
is a second instance of runqueue.lean's per-CPU FIFO under a
lock; the tick stub's "is one due" becomes a locked read, so
handoff.lean's stub step turns from an unlocked read into a
section; and no lost wakeup over the three wakers is the sleepq
theorem the futex needs anyway, so there is one proof, not two.
Rejected: a generation number with no cancel (a thread woken early
cannot reuse its armed callout, and the ways out are allocation,
unbounded under long timeouts with early wakes, or a cross-call);
cancel by cross-call (an IPI on every early wake, and a second
protocol to prove). The permit channel (proc.c) and nanosleep's
slices are replaced, not kept beside it. IN (2026-11-06):
scheduler/sleepq.c, trusted C in the shape to be emitted (owed,
with decision 12's queue); time/callout.c's lists under a core
lock per CPU, the function run under it, cancel from any CPU; the
groups' channels are sleep queues with a sequence word, nanosleep
is one wait with a timeout, and a signal's sender, exit_group and
exec kick a group's sleeping threads (sleepq.c emitted from
scheduler/sleepq.lean since 2026-11-09). Two things found on the way:
the tick stub must not take a core lock (its release may schedule),
so the stub's "is one due" stays an unlocked read; and the cancel
must take the lock even when the callout has fired, or a function
still running could end the thread's next wait.

(16) DECIDED (2026-11-08): the shape of item 13, files and the
console. Three parts, in the order each produces something the
harness can see; the first is in, the other two follow it.

(a) The initramfs. One cpio archive in newc form, the format the
reference kernel already boots with, holding the user programs, the
directories and the device nodes with Linux's numbers
(user/initramfs.manifest, written by tools/mkinitrd.py into
build/initramfs.cpio). The archive is a multiboot module (QEMU's
-initrd, the same file the reference kernel gets as its initrd), so
both kernels boot the same bytes and the image table in
user/images.S goes; the boot allocator keeps the module's pages out
of every allocator and the kernel reads the archive in place through
the direct map. The tree is parsed once at mount into vnodes and
never changes. Switching to an embedded archive later is `.incbin`
and the same parser; nothing closes. Rejected: embedding (relinks
the proved image for every user program and keeps the boot
asymmetric with the reference kernel); a disk and a block layer
(nothing needs persistence before a shell runs).

(b) The VFS: trusted C in files/ with its INVARIANTS.md, in proc's
style, built as three tables of function pointers, each an
interface with a written contract that every implementation is
listed against, so a filesystem, a device or a kind of open file is
added by filling a table and the core does not change: fs_ops with
a mount table (one mount, the initramfs on "/"; a second filesystem
is a mount, not a rewrite), vnode_ops per filesystem (lookup,
getattr, read, readdir, readlink, release), file_ops per kind of
open file (regular file and directory forwarding to the vnode's,
O_PATH, a character device's from a table indexed by major number
where memdev.c registers 1 and consdev.c 5, a pipe's its own). The
contracts are the sections of files/INVARIANTS.md, and the proofs
go the same way: the core proved once against the contracts as
abstract bodies (model/Refine.lean), each implementation refining
them. What is emitted now is the one place the layer touches user
memory: files/rw.lean's chunk loops (vfs_read_user, vfs_write_user,
vfs_getdents_user) with `copy_within`, every copy inside the range
the dispatcher checked, so a filesystem's or a device's operation
sees kernel buffers only and never a user pointer; and the first
devices, /dev/null and /dev/zero (files/mem.lean, `zero_in_bounds`:
the store stays inside the buffer, the contract's half an
implementation owes). The rest is prose, with the open-file count
(a file is freed exactly when the last descriptor naming it closes,
across tables shared and copied) written in the shape to be emitted
(files/fd.c) as the next proof; emitted and proved 2026-11-09
(files/fd_inv.lean), the contexts emitted and proved 2026-11-10
(files/fscontext_inv.lean). A thread group's descriptor table
and filesystem context are proc's shareable resources (CLONE_FILES,
CLONE_FS; copied by fork; the close-on-exec slots closed by exec;
dropped by the last thread out), and init gets /dev/console on 0, 1
and 2. The dispatcher hands read, write and getdents64 the whole
checked range and copies paths into the thread's path buffer; its
proof grew to 51 sites over 702 instructions. Rejected: an
enumerated switch over the kinds (readable with one filesystem and
useless with two, and it puts every filesystem in the core's
reasoning); per-implementation copying from user memory (Linux's
iov_iter: every filesystem would carry a user-memory obligation
where one proved loop carries it for all); a descriptor table per
thread (Linux's is per group, which CLONE_FILES must share).

(c) The console as a terminal (the third slice, after pipes): a
line discipline over the serial port's receive side, the 16550's
interrupt routed by an IOAPIC redirection entry (trusted, with its
axiom entry) to the boot CPU, the stub the proved handoff_post to a
pinned serial interrupt thread and nothing else (a stub touches no
device register; the UART holds its line until the thread drains
the FIFO), the thread filling the tty's input queue under the tty
lock and waking readers through the sleep queue, readers blocking
interruptibly; TCGETS, TCSETS and TIOCGWINSZ (zero rows and columns
as Linux's ttyS0 answers, which is what makes musl buffer stdout by
line). The harness feeds the same stdin bytes to both kernels'
serial ports. The keyboard is the same thread shape on IRQ 1 for the
VGA console, deferred and owed for demo readiness. In, 2026-11-08.
Pipes come
second (pipe2 over the sleep queue, a sixth kind of open file,
EPIPE and SIGPIPE), being what the shell needs at item 14 and a
blocking file with no hardware; in, 2026-11-08.

The layer cycle (concurrency/LOCKORDER): settled as files above vm,
one direction. files takes vm's locks under its own; vm never calls
files, because the initramfs is in memory with no page cache and no
backing store. When a page cache arrives, vm asks files for a page
through a call that holds no lock of files, which keeps the ranking.

Page sizes. DECIDED (2026-11-03): the page sizes are the
architecture's and are three numbers in arch/<arch>/hal/page.h: the
base page's shift, the index bits per level of the walk, and the
levels at which a leaf may sit; every size is PAGE_SHIFT plus a
multiple of the index bits (x86_64: 4 KB, 2 MB, 1 GB; RISC-V Sv48 adds
512 GB; ARM's base page is a configuration choice of 4, 16 or 64 KB
with its block sizes following from it, so nothing outside arch/ may
assume 4 KB). The frame allocator's unit is one base page. The kernel
half uses the larger leaves where it helps (2 MB today for the image
window and the direct map; 1 GB for the direct map when the CPU has
it is a small change in hal/mmu.c and no change to the proofs, whose
paths just get shorter). User mappings are base pages in the MVP.
Explicit fixed-size large user mappings (MAP_HUGETLB style) are a
later item the TLB model already covers, since a mapping of a fixed
size is a leaf one level up, unmapped by the same protocol; they need
a contiguous allocation from the frame allocator (a buddy or a boot
reservation). Transparent promotion and demotion are out of scope
until the model has a split step (a leaf replaced by a table in
place) and its staleness argument, and copy-on-write, the reaper's
accounting and the page cache are size-aware; the differential
harness cannot see it, so nothing in the milestone plan needs it.
The contiguous-bit and NAPOT hints of ARM and RISC-V are TLB
coalescing, not table structure, and fit the generalized TLB as pairs
a CPU may derive.

Kernel address layout. DECIDED (2026-11-02), with the kernel's own
tables (arch/x86_64/hal/mmu.c, boot/layout.h): the kernel half is
three windows, one top-level entry each: the image window at
KERNEL_VMA (physical 0..1 GB, 2 MB pages, as the boot tables had it,
so nothing linked or placed at boot moves), the direct map of every
physical page at PHYSMAP_BASE (entry 256, 2 MB non-executable global
pages, up to 512 GB; phys_to_virt is this map and the allocators
hand out its addresses) and the kernel virtual area at KVA_BASE
(entry 257, 4 KB pages made at run time: the mapped kernel stacks and
whatever else needs a guard page or a non-contiguous backing). The
three top-level entries and no others are the kernel half; a user
root copies entries 256..511. No identity map after boot. Global
pages and no-execute are on; the image window is executable and the
other two are not. Not yet: write-protecting the image's text and
read-only data (it is 2 MB pages today), and a region allocator for
the kernel virtual area (the boot exercise uses a fixed page).

Cross-calls, realised. DECIDED (2026-11-02): a request carries one
link per CPU, so the one record on the initiator's stack sits on
every target's mailbox at once (the alternative, a slot per target
pair, costs MAX_CPUS squared words). The handlers are an enumeration
switched on in xcall.c, not function pointers, so the set in
arch/x86_64/INVARIANTS.md is the code. The target set of a call is
given by the caller: vm passes the space's set or kernel_cpus, and
the facility drops CPUs that are not online. The stop is its own
vector and never a request. The protocol was trusted C until
2026-11-10 and is now emitted from concurrency/xcall.lean with its
proof; the test is in the boot exercise. DECIDED (2026-11-11): a
cross-call is issued holding no core lock. The guarantee had allowed
one, counted against CORE_MAX, which is sound only for a lock no CPU
waits for with interrupts masked: a masked waiter takes no interrupt,
so it and the initiator would wait for each other. Every core class
is or may be waited for masked, no caller held one (vm's hold
adaptive locks), and the rule is now in concurrency/INVARIANTS.md and
LOCKORDER; the push window joined the root's list of masked code.
DECIDED (2026-11-12, by the owner, on B2's analysis; confirmed by the
owner a second time the same day, about 15:00 UTC, in the words
"mask interrupts from request to ack"): the wait's poll is masked.
As emitted today a cross-call has no bound. An
initiator waiting for its acknowledgements drains its own mailbox at
thread level with interrupts on; the drain's exchange takes the whole
chain off the mailbox, and from there to the acknowledgement of each
request only that thread level can answer it. Its CPU's interrupt
stub can run in between, and a third CPU that keeps calling keeps the
stub running: concurrency/xcall_flood_sim.py is the schedule, allowed
by concurrency/xcall_irq.lean's discipline, on which 200 calls are
answered by the stub while the thread level, holding another
initiator's request, takes no step and that initiator waits. Three
ways out were put: assume that between two stubs a thread level takes
a step (an assumption about hardware that x86 does not give); mask
the poll; or bound only calls whose targets are not themselves
waiting. The second is taken: the wait's drain disables interrupts
before its exchange and restores them when the chain it took is
empty, so a request off a mailbox is always in the hands of code that
moves (a stub, which runs to its end, or a masked thread level), and
the bound is a sum, not a product. What it costs, and what a session
doing the work must write down, not discover: the masked stretch is
the whole chain the exchange took, at most one request per other
initiator, so the poll joins the root's list of masked code with
(the number of CPUs less one) handler runs as its length, in symbols,
and INTR_OFF_MAX's account in the root INVARIANTS.md and
arch/x86_64/INVARIANTS.md is reworded with it; a handler therefore
stays code that never waits. The spin on a pending link inside the
masked poll is safe by the push window being masked
(xcall_irq.lean's `spin_runnable`): the pusher is on another CPU,
takes no interrupt and stores its link. The safety theorems do not
change in statement. The work lands by expand and contract (a second
family, concurrency/xcall2*, beside the first, nothing emitted from
it until the last grain), cut into grains under row C2 in "In
flight". B2's session does not make the edit.

Linker. DECIDED (milestone 1): ld.lld and llvm-objcopy from Homebrew
(formulae lld and llvm), Apple clang as the compiler. mk/flags.mk
resolves them to full paths because macOS make 3.81 execs simple
recipe lines with its inherited PATH.

Load format. DECIDED (milestone 1): a flat binary (objcopy -O binary
of the ELF) with the multiboot a.out-kludge fields, load_end_addr = 0,
loaded by QEMU's -kernel. The ELF is kept for symbols and
disassembly. GRUB on real hardware can load the ELF directly; not yet
exercised.

Struct layout sharing (design 2). DECIDED (milestone 4): asm knows no
layouts; it calls C (sched_irq_exit, thread_start) and takes only
pointers (ctx_switch). struct ccb and struct thread are hand-written
C headers with the line split of design 2 and static asserts on the
offsets; generated code reaches their fields through the printer's
`Ctx.indexed` hook (me->field, t->field, RQ_HEAD(i)), so the proofs
see only names and indices.

Thread state encoding. DECIDED (2026-10-28): BLOCKED is 0, so a
zero-initialised thread table holds threads that have not been
created and RUNNABLE means exactly "on a run queue". RUNNING 1,
RUNNABLE 2, WAKING 3.

Select. DECIDED (2026-10-28): the model's take scans the levels; the
bitmap and find-first-set of design 2 are a later refinement with the
same theorem (take_is_best), once the language has bit operations.
NPRIO is a symbolic constant bound in arch/x86_64/INVARIANTS.md.

Stealing. DECIDED (2026-10-28), narrowing the "both locks" wording in
scheduler/INVARIANTS.md: sched_pick(q) takes queue q's lock alone and
runs the popped thread on the calling CPU, so a steal is a pick from
another CPU's queue and the proof covers it. Moving a thread between
queues, which would need two locks, is not an operation.


Milestones
----------

Each milestone's completion criterion is serial output checked by the
harness.

  #  Milestone             Done when                             Status
  -- --------------------- ------------------------------------- -------
  1  Boot and print        printk("Hello from Punix\n")  done
                           appears on the text-mode console and
                           on serial, then the kernel halts. The
                           harness checks serial output and reads
                           the VGA text buffer through the QEMU
                           monitor. (make test)
  2  Exceptions            A deliberate divide-by-zero prints a   done
                           register frame and halts. Triggered
                           by the kernel command line
                           "selftest=div0"; make test boots both
                           with and without it.
  3  One core ticking      x2APIC timer fires; the tick stub      done
                           counts; the idle loop (mask, check,
                           intr_wait) prints each tick with
                           intr_disable/intr_set on the path.
                           intr.lean gained pending interrupts,
                           the STI shadow and hlt; wait_no_window
                           is proof item 5, brought forward.
  4  Scheduling            Idle thread plus one kernel thread on  done
                           the boot CPU, preemption via
                           need-resched on interrupt return.
                           Requires model/ and proofs 1 to 3.
                           Two busy kernel threads at one
                           priority alternate by timeslice; the
                           harness checks the alternation.
  5  All cores             SIPI broadcast, trampoline, per-CPU    done
                           GS base, timer and idle thread; the
                           success criterion above passes. Six
                           kernel threads run across four CPUs by
                           stealing; printk is under the core lock.
  6  Handoff and time      Per-CPU pinned timer thread woken       done
                           from the tick stub via the pending
                           flag (proof 4, time/handoff.lean,
                           emitted); callouts and sleep_ticks;
                           PIT calibration binds T = 10 ms; a
                           thread created onto another CPU by the
                           stub wake and reschedule IPI. The
                           harness checks a 50-tick sleep wakes
                           within 3 ticks and the IPI arrived.

Milestones 1 to 3 need no new proofs.


Beyond the MVP
--------------

The road to a shell, in the order each step produces something that
runs. Proofs that change the model arrive at the step that first
needs them.

  6   Handoff and time. DONE 2026-10-29: tick stub wakes a per-CPU
      pinned timer thread through the pending flag and wake list;
      remote stub wake sends the reschedule IPI; PIT calibration
      binds T = 10 ms; callouts give sleep_ticks. Proof 4 (handoff)
      in time/handoff.lean, emitted as time/handoff.c. The wake-list
      drain now enqueues on the home queue (sched_enqueue_home) so a
      drained thread is on a queue, which the composition of 3a and
      3b always said and the code did not do until a stub wake
      existed.
  7   Proof 3c and automation. The scheduler loop becomes a proved
      program and sched.c is emitted. Preceded by the per-pc and
      local-step automation every later module will reuse: DONE
      2026-10-28 in model/Tactics.lean (pc_cases, step_simp,
      step_halted, forall_upd/exists_upd/pair_upd/unique_upd),
      validated on threads/thread.lean (step theorem 203 -> 42 lines).
      Threads as saved contexts and the switch/ctxinit instructions:
      DONE 2026-10-28 in model/Sem.lean (Sys.ctx, checked by two
      decide examples; every existing proof unchanged).
      3c phase 1 DONE 2026-10-28 in scheduler/loop.lean: the loop of
      sched.c (init, create, yield, block, schedule with pick and
      steal, switch, publish-late finish) as one 87-instruction
      program every CPU and every thread context runs, with the run
      queue abstracted to membership and the wake list to direct
      enqueue. Proved: context_running (a saved continuation is never
      RUNNING-less: publication is late), owner_unique, current_running,
      preempt_one_at_switch, idle_honest.
      Phase 2 DONE 2026-10-29: the program is the C. schedule and
      sched_finish are emitted as scheduler/loop.c from a
      119-instruction program whose text is the real loop: the wake
      list drain, the candidate-queue selection (pinned, own, steal
      when idle), the decision, the switch, the publish, and the
      sleep-queue serve after a block (ccb.block_lock, corelock_serve).
      sched_pick, sched_enqueue_home and wakelist_drain are `call`s
      whose bodies are the phase 1 abstractions (membership word,
      arrival on this CPU), printed as the calls; the proofs are
      unchanged in substance and renumbered. sched.c is the trusted
      glue that remains (ids, idle, creation, stub wake, entry points,
      tick). model/Lang.lean gained `ghost` (proof-only statements),
      `sym` (named constants) and `mod` for it.
  7b  Close the composition gap in the loop proof. DONE 2026-11-10,
      in two stages (the run queue, then the wake list; both are
      at the end of this entry, which is otherwise the record of
      how the route was chosen). loop.lean
      treats sched_pick, sched_enqueue_home and wakelist_drain as
      calls with abstract bodies and proves the loop against those
      effects; the real bodies are proved on their own in
      runqueue.lean and wakelist.lean, and the argument that the two
      sides agree was prose in scheduler/INVARIANTS.md. 7b replaced
      the prose by a theorem, so one result covers queue, list and
      loop; the emitted C did not change.
      FOUND 2026-11-01, on attempting it: the abstractions are data
      abstractions, not stutters, so model/Refine.lean does not apply
      and the "a decide per call" route is not available. The
      abstract pick chooses a thread and a queue and reads a
      membership word `inq[t] = q + 1`; the real pick walks FIFO
      heads and links under a core lock and has no such word. The
      abstract drain performs each arrival's wake CAS and ctxinit
      locally; the real one walks a list another CPU pushed. The
      abstract enqueue writes `inq`; the real one writes heads, tails
      and links. Refine.lean relates programs by projection (drop
      private words, keep the rest, match the same instruction), and
      no projection of a FIFO is a membership word. Two honest
      routes remain. (a) Inline the real bodies into the loop's
      program and carry the FIFO and list invariants inside the
      loop's: one invariant over about 190 instructions, the cost of
      runqueue.lean and loop.lean together (both are thousands of
      lines), a milestone, not a sidequest. (b') Extend Refine.lean
      from projections to abstraction functions (a forward
      simulation: a concrete step stutters when the abstraction of
      the store is unchanged, matches when the abstract instruction
      takes the abstraction of the store to the abstraction of the
      result, with the choose value existential); the per-instruction
      obligations are then semantic, discharged against an invariant
      of the concrete program, and the FIFO half of that invariant is
      runqueue.lean's, re-established at the loop's pcs. (b') saves
      re-proving the loop's invariant and keeps runqueue.lean's
      lemmas, but is a new framework plus a re-instantiation, not a
      finite check. DECIDED 2026-11-09, route (a), on the ground
      that item 9's vm cross-call proof (vm/kva.lean) needed only
      model/Refine.lean's projection form, so (b')'s framework would
      be built for the loop alone and pay off once.
      REVERSED 2026-11-10, to route (b') in the form of contracts:
      prove that each real body has the characteristics the loop
      needs, and let the loop's proof treat it as a compound
      instruction, the link a simulation theorem. Three things
      changed the reckoning. Route (a) was started and measured
      (below): the combined program is 229 instructions, and its
      one invariant re-proves runqueue.lean's and wakelist.lean's
      step lemmas at every inlined site and carries loop.lean's 54
      clauses over every pc of the bodies; several sessions of the
      sleep queue proof's size. The 2026-11-09 ground was that
      nothing so far had needed more than a projection, not that
      nothing would: the proofs over proc will want the descriptor
      tables, the filesystem contexts and the sleep queues as
      compound instructions too, so the framework pays more than
      once. And a body proved to its contract stays proved when its
      client changes, where an inlined invariant is one proof per
      client.
      Why it is not available off the shelf, which is what the
      route has to supply. (1) runqueue.lean and wakelist.lean are
      closed: each proves that the states its own test program
      reaches satisfy its invariant, not that a client keeping a
      precondition gets a postcondition; and the loop is no instance
      of the queue's test, where a CPU holds one thread at a time
      (the loop holds the thread it switched from and the one it
      picked, and the drain enqueues a third). (2) Under
      interleaving a body is a compound instruction only if it is
      linearizable against the abstract state: each of its
      instructions leaves the abstraction of the state unchanged or
      is the one abstract step. That is a check per instruction,
      which is how the interleavings inside a body are covered
      without enumerating them; model/Refine.lean has it, but only
      syntactically and only for an abstraction that drops words.
      (3) The loop's abstract queue is a membership word and the
      real one FIFO heads and links: no projection of one is the
      other. (4) The abstract drain is no abstraction of the real
      one under any route (FOUND below): the loop's abstract program
      changes either way.
      The parts, in order. (A) model/Refine.lean gains a forward
      simulation beside its projection form: a concrete instruction
      stutters when the abstraction of the state is unchanged, or
      matches the abstract instruction at the mapped pc; a concrete
      load or assignment may match an abstract `choose` when its
      value is below the bound; these obligations are semantic,
      discharged against an invariant of the concrete program; the
      conclusion is Reach_refines's, every state the concrete
      program reaches abstracts to one the abstract program reaches.
      The syntactic check stays as the case with no obligation.
      (B) Ghost linearization points in the real bodies (`ghost`
      statements, which print no C): the membership word stored
      where runqueue.lean's insert links the thread and cleared
      where its pick claims; an in-flight word for the wake list,
      set by the push's exchange and cleared by the drain. With
      them the abstraction is a projection again, and the semantic
      part is one fact per body: the ghost word agrees with the
      chain. (C) The contracts: runqueue.lean's nine step lemmas
      (arrive, claim, block, runnable, link0, headStore, tailLink,
      tailStore, pop) and wakelist.lean's, restated with what the
      caller must hold as hypotheses (it has the thread, in the
      abstract state's sense) instead of over the modules' own test
      programs, which become instances; and the frame, that a step
      writing none of a module's words keeps its invariant. This is
      the costly part and route (a) needed it as well. (D) The
      abstract loop: loop.lean's test gains the waker (an arrival
      here; a wake to another CPU as the compare-and-swap, the
      context and the in-flight word) and its drain becomes "take
      the threads in flight to this CPU and enqueue each"; its
      invariant is re-proved for those pcs, not over the bodies'.
      (E) The joint induction over the concrete program
      (scheduler/whole.lean): the modules' invariants and the
      simulation relation together, the preconditions of (C) read
      from loop.lean's theorem through the relation. Its conclusion
      is 7b: every state the real program reaches abstracts to a
      state of loop.lean's, so its five theorems hold of the real
      program, with the queues' and the list's of the same program,
      and the prose in scheduler/INVARIANTS.md goes. The emitted C
      does not change at any step.
      What is in from 2026-11-10, begun under route (a) and kept:
      the concrete side and its harness. Stage 1: the combined
      program, scheduler/whole.lean (229 instructions, 78 on shared
      words, one switch, ENTRY = 177): loop.lean's schedule and
      finish with runqueue.lean's pick and enqueue and
      wakelist.lean's drain and push as those modules have them,
      locals and the wake list's two words renamed into one
      namespace (Stmt.ren; drain_is); a draft, not yet a lakefile
      root. It is (E)'s concrete program. FOUND on writing it:
      loop.lean's abstract drain is "any number of arrivals", each
      the wake compare-and-swap, a prepared context and the enqueue
      by the draining CPU, which folds a remote waker's
      compare-and-swap and push into the drain; no step of the real
      drain is that compare-and-swap, and no pc map sends one CPU's
      step to another's. So the test has what the C has, an arrival
      here (sched.c, make_runnable_here) and a wake to another CPU
      through wakelist_push: (D) above. And the number of CPUs
      online is a `choose`: loop.lean loads a word nothing stores,
      which left the candidate queue at the CPU's own two; harmless
      there, where the abstract pick chose its queue freely, but
      the real pick takes from the candidate, so without it no
      steal is reached. Stage 2a: scheduler/whole_sim.py runs that
      program (read from whole.lean's literal, contexts and switches
      included) on random interleavings of 1 to 4 CPUs and checks
      after every step what the three modules prove of their own
      programs, stated of the one: the FIFOs chains, duplicate-free
      and disjoint; a wake list a chain of WAKING threads; a thread
      on a FIFO RUNNABLE unless being inserted, a RUNNABLE worker on
      a FIFO or just popped; the claim never failing; a context's
      thread RUNNING and on one CPU; current RUNNING; the count 1
      and the target's context prepared at the switch; idle RUNNING
      and on no FIFO. Every pc is reached, and five broken variants
      (an enqueue or a pick without its lock, a drain that does not
      wait on PENDING, a wake without its compare-and-swap, an
      insert without its tail store) each fail a check. Stage 2b,
      the part done: one account of who holds a worker, by pc
      (check_owners: arriving, preparing, linking, a drainer's
      chain, inserted, popped, picked, switched), holding on every
      execution tried: a BLOCKED worker is held by nobody and is on
      nothing; a WAKING one has exactly one of an arriver, a
      preparer, a list or a drainer's chain; a RUNNABLE one is on
      exactly one FIFO or popped by one picker; a RUNNING one has
      exactly one of a context, a claimer or a publisher. Under the
      new route that account is the content of the abstraction
      relation and of (C)'s hypotheses, and the harness is where
      (B)'s ghost words are checked against the chains before
      anything is proved. What is dropped: the per-pc invariant
      over the combined program in files/fd.lean's form and its
      step theorem over 229 pcs.
      LANDED 2026-11-10, the first stage: the run queue. The loop
      with runqueue.lean's enqueue and pick in its calls, and its
      own arrivals still where loop.lean has them, is `progQ`
      (scheduler/whole.lean; 182 instructions, the enqueue at 30
      and 144, the pick at 70). `rel_reach`
      (scheduler/whole_r.lean): every state it reaches is related
      to a state loop.lean's program reaches, for any number of
      CPUs up to NCPU. The relation: the loop's ten words, the
      pcs through a map, the loop's locals and the saved contexts
      agree; the real queue words are FIFOs under the core lock
      (`JQ`, scheduler/whole_j.lean); the abstract membership word
      of a thread is non-zero exactly when the thread is on a FIFO
      or popped and unclaimed. Read across it
      (scheduler/whole_thm.lean), of the real program alone:
      loop.lean's context_running, owner_unique, current_running,
      preempt_one_at_switch and idle_honest (on no FIFO, where
      loop.lean said the membership word is 0); runnable_queued (a
      RUNNABLE worker is on a FIFO or popped); queued_runnable (a
      thread on a FIFO is a worker, RUNNABLE unless its enqueue is
      between its link and its state store); queues_separate;
      lock_exclusive. How the parts came out. (A) is
      model/Sim.lean, beside Refine.lean, not inside it: the same
      equation of projections used one step at a time against any
      related abstract state, so the abstract program may keep a
      word the real one lacks and answer one real step with
      several of its own. (B) was not needed: no ghost statement
      was added to any body. The linearization points are chosen
      in the proof, by which real step is answered with which
      abstract steps: the insert's link store is the abstract
      membership store; the claim's compare-and-swap is the whole
      abstract pick (its choice of that thread and queue, its
      test, its compare-and-swap, its clearing of the word, eleven
      steps); a scan that finds nothing is an abstract pick that
      chooses an idle thread and fails its test. (C) is
      scheduler/fifo.lean (the FIFO words as memory, one lemma per
      store, the caller's obligations as hypotheses) and the
      hypothesis `Fresh` of `JQ_step`: a thread being enqueued is
      on no FIFO. The queue cannot know that; the loop does (one
      owner per thread), and scheduler/loop_bound.lean proves it
      at the abstract enqueue (`fresh_t`, `fresh_p`), with the
      bounds on thread ids and the membership word that let the
      abstract pick name the thread the real one popped. (E) is
      `rel_step`: of 182 instructions, 171 are settled by a check
      over the program text (model/Refine.lean's `stutterOK` and
      `matchOK` evaluated by the kernel at each pc) and eleven are
      argued one by one. FOUND: the real pick uses `next` as its
      scan cursor, so inside the scan the abstract `next` is 0
      whatever the real one is, and the relation looks at the real
      CPUs through a mask; and the claim's compare-and-swap always
      wins not by the queue's own argument but because a set
      membership word with a state other than RUNNABLE means an
      enqueue between its link and its state store, which would
      have the thread on a FIFO, and a popped thread is on none.
      loop.lean changed in two places for it: the abstract pick's
      candidate is a local of its own (`pt`, where it clobbered
      the arrival's `t`), and the online count is a `choose`.
      Build: whole_j 44 s, whole_r 6 s, loop_bound 23 s; the
      theorems hold with no `sorry` and the three standard axioms.
      LANDED 2026-11-10, the second stage: the wake list, and with
      it 7b. The program is `prog` (scheduler/whole.lean; 223
      instructions, ENTRY = 171): the loop with the real enqueue
      at 32, 72 and 185, the real pick at 111, the real drain at
      66, and in the test's arrival a choice between the enqueue
      here and wakelist_push to a chosen CPU (59 to 62).
      `rel_reach` is now of `prog`; progQ and its proof are gone
      from the tree (commit 32f8b0e has them). (D) was not needed
      either. loop.lean's program and invariant are used as they
      stand, so its step theorem was not re-proved: no waker, no
      word for a thread in flight. To the abstract loop a wake to
      another CPU is an arrival: it has no wake list, and a thread
      that is on one here is already on its queue there. The
      push's exchange is answered with the whole abstract enqueue
      (the membership store and the RUNNABLE store); the drain's
      exchange and its walk with nothing; the drainer's enqueue of
      each thread with nothing, its RUNNABLE store included. The
      price: between the push and that store the two sides
      disagree on the thread's state word, WAKING here and
      RUNNABLE there, so the state word leaves the set of words
      the two must agree on and the relation says what holds
      instead (`S`: equal, except of a thread on a wake list or a
      drainer's chain). The membership clause gains a disjunct
      (`J2`: non-zero exactly when the thread is on a FIFO,
      popped, or on a list or chain), and `LQ` keeps the three
      apart: a listed thread is a worker, is not popped, and is on
      a FIFO only once its drainer has linked it. The wake's
      compare-and-swap reads the state word, so the two sides
      agree only on whether it won (`O`), which is all the loop
      reads of it. The wake list as memory is
      scheduler/whole_w.lean (`JW`: each CPU's list and each
      drainer's chain are chains through the link words to NONE,
      duplicate-free and disjoint, a pusher between its exchange
      and its link store standing for the PENDING link), kept by
      every step given `FreshW`, that a thread being pushed is on
      no list; the abstract loop gives that (a thread at the
      abstract enqueue has membership word 0, and `J2` reads that
      as on nothing). whole_j.lean's `JQ` is over `prog` with a
      third enqueue site, the drainer's, whose `Fresh` comes from
      `LQ`. `rel_step`: of 223 instructions, 197 are settled by
      the check over the program text, the thirteen of the pick's
      scan by the same check under the mask, and thirteen are
      argued one by one (as are the relation's other clauses at
      eight of the 197: five steps of the drainer's enqueue from
      its link store on, the wake's compare-and-swap, and the two
      other stores to a state word, the idle thread's RUNNING and
      the blocker's BLOCKED). Design found before proving:
      scheduler/whole_sim.py ran the real program beside
      loop.lean's unchanged literal with this relation checked
      after every step, on 32 seeds, before
      a line of the proof was written (the test's arrival was
      reshaped on the way so that each ends in an enqueue here or
      a push, never both). Read across the relation
      (scheduler/whole_thm.lean), of the real program alone: the
      first stage's nine, and waking_held (a WAKING worker is
      held by a waker, a wake list or a drainer), listed_waking
      (a thread on a list or chain is a WAKING worker) and
      lists_separate. Build on the machine used here,
      seconds: whole_j 68, whole_w 13, whole_r 12, whole_thm 2;
      loop_step, untouched in substance, 1102. No `sorry`; the
      three standard axioms. What 7b does not give: liveness (a
      pushed thread is drained), which no safety simulation
      transfers and is 7e, and the TSO forms ("Proof backlog").
  7c  Adaptive lock and turnstiles. Lock DONE 2026-10-31:
      concurrency/adaptive.lean and adaptive_step.lean, emitted as
      adaptive.c. Owner word by CAS, a waiters flag, spin while the
      holder is RUNNING, else block on the lock's turnstile under its
      chain lock (a sleepq lock, held across the switch and served by
      sched_finish), barging release that clears the owner, reads the
      flag and, if set, wakes one waiter under the chain lock (the
      oldest in the C; which one is turnstile.lean's business, the
      model picks any). Proved for any number of CPUs: mutual_exclusion, chain_exclusive,
      wake_finds_blocked (a waker finds the thread it pops BLOCKED and
      asleep: no lost wakeup), waiters_flagged (the flag is set while
      anyone is enrolled), blocked_enrolled; and the TSO forms by the
      all-RMW reduction, which this protocol is the first to need
      (its release-then-read against set-then-retest is the Dekker
      shape). The turnstile (a membership word per thread and a count
      per lock, the pop a pick of any member) and the scheduler's block
      path are call-refined abstractions in adaptive.lean (its
      docstring); an earlier abstraction of the pop as a scan over
      thread ids made the step theorem cost 40 GB of heap (HACKING.md,
      "Lean heap").
      Progress was argued in prose there and is now an invariant
      (2026-11-11, concurrency/adaptive_live.lean, `wake_coming`: a
      thread enrolled on a lock always has a wake on its way); the
      bound is in the proof backlog. Exercised at boot by the
      busy threads under preemption (harness: "adaptive lock blocks
      and wakes"). Turnstiles DONE 2026-10-31: concurrency/turnstile.lean
      and turnstile_step.lean, emitted as turnstile.c. Per-thread
      turnstiles donated to a contended lock, swapped at the pop so
      every thread leaves with one, the FIFO (head, tail, tnext, count)
      under the chain lock. Proved for any number of CPUs: fifos (every
      lock's turnstile holds a tnext chain from its head, without
      repeats, of threads blocked on that lock or appending themselves
      under the chain lock; a thread is on at most one FIFO; read with
      no window open, the count is the FIFO's length and the tail word
      its last member), ownership (one to one among live threads but
      for the swap instruction; a thread's turnstile is a live
      thread's), active_named (a lock's turnstile is marked with the
      lock; one no lock names is empty and unmarked), wake_finds_blocked
      and chain_exclusive. Under SC only: the FIFO's words are plain
      stores under the chain lock, outside the all-RMW reduction, and
      the lemma that a locked RMW (the chain serve, the wake CAS)
      drains the store buffer is in the proof backlog (model/TSO.lean).
      The invariant is a per-pc structure (CpuOK) plus an existential
      FIFO witness per lock (ListsOK) with named windows (tailStale,
      cntLow, cntHigh, emptyWin, donorWin, sobjWin, swapWin) for the
      instructions during which a word lags the structure. Priority
      order on the queue and lending come with the first lock that
      needs them.
  7d  Procedure specifications. DONE 2026-10-31, by a different
      mechanism than first planned. Planned: a specification as
      precondition, guarantee and postcondition proved from the
      procedure's own step theorem, and a linking lemma under
      stability of the caller's invariant. DECIDED: stutter
      refinement by projection (model/Refine.lean). A procedure's
      specification is an abstract body over its interface words
      (adaptive_acquire: a CAS loop on the owner word;
      adaptive_release: the exchange to THREAD_NONE), plus the pc map
      of its real body. A client writes its program once and compiles
      it twice, with the real bodies (as the C has them) and with the
      abstract ones; `Reach_refines` says every state of the concrete
      program projects to a state of the abstract one, where the
      projection keeps the client's words and locals and the
      interface words and drops the procedure's private ones. The
      link is checked instruction by instruction by `decide` (each
      concrete instruction stutters or matches), not proved per
      procedure, and needs none of the procedure's own invariant:
      safety properties of the client transfer because the real body
      touches the interface words only where the abstract one does.
      Liveness does not transfer (a stutter may last forever), which
      is what the procedure's own theorems are for. First client:
      concurrency/adaptive_spec.lean's counter under the lock, whose
      mutual exclusion is proved against eighteen abstract
      instructions and read off seventy-nine concrete ones; the frame
      allocator (item 8) is the first real one. Why not the planned
      triples: they need a relocation of the procedure's proof into
      the client's program and a stability proof per client, where the
      projection needs neither; the price is that the interface words
      stay visible in the client's model, which for a lock is what the
      client wants to reason about anyway. The frame half of the
      per-pc closer is model/Tactics.lean's `range_closer`; the word
      half remains each module's congruence lemma.
  7e  The scheduler's bounds: liveness of 7b's program. DONE
      2026-11-10 (scheduler/whole_live.lean over model/Progress.lean).
      The question was "is a pushed thread drained". The answer has
      to be a bound (INVARIANTS.md: "eventually" is not one), and
      the model has no scheduler: any CPU may step at any time, so
      nothing is bounded in steps of the whole system, and a CPU in
      schedule waits on others in two places, the ticket lock's
      spin and the drain's read of a PENDING link. DECIDED: bound
      the steps of the CPU waited on. At every state one CPU is
      awaited: the CPU itself, or the holder of the ticket being
      served while it spins, or the pusher of the link it reads as
      PENDING. A ranking that no step of any CPU raises and every
      step of the awaited CPU lowers bounds the awaited steps along
      every execution (model/Progress.lean, `Ranked.bound`), with
      nothing assumed about the interleaving; and where the awaited
      CPU exists and stays awaited until it moves (`Waits`), a
      scheduler that moves every CPU in every F steps makes it a
      bound on all steps (`Ranked.fair_exit`). Rejected: infinite
      traces with a fairness hypothesis, whose conclusion is
      "eventually"; and a bound in the CPU's own steps, which is
      false (it spins for as long as the holder is not run).
      Proved, of whole.lean's program on n CPUs (n at most NCPU):
      `schedule_bounded`, from the drain's exchange to the return
      at most SCHED_MAX n = 827 + 882 * n awaited steps (twelve
      threads drained, five rounds of the pick, the switch, the
      finish, a lock's wait for each of those that takes one);
      `drain_bounded`, the drain over within DRAIN_MAX n = 434 +
      588 * n, with `drain_takes`, `drained` and `chain_out` for
      what that means: the exchange takes the whole list, a thread
      leaves the drainer's chain only by the store that makes it
      RUNNABLE, on a FIFO, and the chain is empty outside the
      drain; `tenure_bounded`, a ticket released within (n + 1) *
      CORE steps of being taken at any of the four lock sites (CORE
      = 49: a tenure with its spin's exit), which is the trace form
      of the section bound and the bound on spinning that
      concurrency/INVARIANTS.md states; `schedule_fair`, F *
      SCHED_MAX n steps of all CPUs under an F-fair scheduler. The
      ranking is a sum: `rest`, what the CPU has left by itself by
      pc, each wait ahead budgeted at its worst; `lockPart`, the
      lock it is at (its own rank once served; before that a sum
      over the CPUs ahead of a rank or a whole tenure each); `pn`,
      the link it waits on. A new invariant was needed for "someone
      is awaited": every ticket from the one being served to the
      last issued has a holder (`Tickets`); 7b's lock invariant had
      only that holders' tickets are distinct and in range. A step
      of another CPU is one of three kinds at the locks by a check
      over the program text (`lock_cases`). scheduler/whole_w.lean's
      witness became a function of the step (`Lstep`, `JW.unique`)
      so that the chain's length can be followed. Tried first on
      executions: scheduler/whole_sim.py computes the same ranking
      and checks it after every step, and five wrong constants each
      failed there within seconds. What it does not give: that a
      CPU reaches its drain. In the test a CPU may go on arriving
      threads for ever, as a thread may run for ever; the tick and
      the reschedule interrupt bring it to schedule (T, IPI_MAX),
      and the model has neither. Nor the root guarantee "some CPU
      is running a thread that was runnable within T + ...", which
      needs the same two and the pick's choice (runqueue.lean,
      `take_is_best`) composed with this. Build: whole_live 20 s on
      the machine used here. That a CPU reaches its drain is in since
      2026-11-11 (scheduler/loop_irq.lean, row B2: "Proof backlog").
  8   Memory. Boot bump allocator over the multiboot map; page frame
      allocator (proof: one owner per frame, freed once); slab.
      (2026-11-12: the regions, the bump and the hand-over are emitted
      from boot_alloc.lean and proved; boot_map.c reads the map.)
      DONE 2026-10-31: memory_management/boot_alloc.c reads the map,
      carves the frame table and frees every other usable page below
      the boot mapping; page_alloc/frame.lean is the frame allocator,
      emitted as frame.c, a free list under the adaptive lock through
      its specification (the first real client of item 7d: the proof
      is over the program with the abstract lock, 57 instructions, and
      read off the one with the real lock, 210). Proved for any number
      of CPUs: frames (the free list is a tnext chain without repeats
      whose members have owner 0; a frame with a nonzero owner is off
      the list and its owner names the one CPU holding it; the count
      is the list's length outside the two-instruction windows after
      a head store), one_owner, freed_once. The boot population is
      trusted C; the slab (kmalloc and kfree over whole frames) was
      until 2026-11-11 and is emitted since (slab_alloc/slab.lean ->
      slab.c; "Proof backlog"). Exercised at boot (mem selftest; the busy
      threads take and return a frame and an object every round).
      Memory above 1 GB arrived with vm's page tables (item 9,
      2026-11-02): the direct map covers the whole map. The proof
      recipe: a per-pc CpuOK, a list witness with roles (pushing,
      popping, the count windows, ownsF, touches) and a generic
      `Inv.local` step for the forty pcs that write no shared word,
      with `range_closer` and hand-proved live clauses where the
      generic closer's simp_all diverged.
  8b  Dynamic threads. DONE 2026-11-01. Thread records come from the
      slab, each with its turnstile and a kernel stack, through a
      cache under a core lock (threads/thread_alloc.c), so creation
      never blocks and the idle thread can still create its CPU's
      timer thread at bring-up; a creator that is a thread refills the
      cache inline. Exactly one static thread per CPU: idle, the boot
      context, embedded in its CCB on the boot stack. Exit is a push
      on a zombie list and a final switch-out; the reaper waits for
      the thread switched to to publish BLOCKED (loop.lean's late
      publication is what makes the stack dead at that point) and
      recycles the record, turnstile and stack; tids are never
      reused. Stacks were a pool of physically contiguous stacks
      carved from the boot allocator until item 9 mapped them
      (2026-11-03, vm/kstack.c, same interface).
      DECIDED (2026-11-01): kernel stacks will be mapped from
      arbitrary frames into a region of the one kernel address space
      with a guard page below each, so a stack overrun faults instead
      of smashing a neighbour; the costs accepted are that a stack
      buffer is never handed to a device (no physical translation of
      a stack address) and that unmapping a freed stack is a
      shootdown, batched. The wake list's pending link is the address
      of a static record that is no thread. Proof impact: none to the
      existing theorems (a thread is an id to them, and NTHREADS
      bounds the test program); the lifetime theorem, that a record
      is recycled only when it is off every queue and wake list and
      its stack is dead, is in (2026-11-11, threads/thread_life.lean
      and thread_life_thm.lean, thread_exit and the reaper's pass
      emitted; the turnstile chain by a stated discipline: proof
      backlog).
  9   Virtual memory and shootdown. Address spaces as memory objects
      and mappings (see "Frame ownership"), page tables, copy-on-
      write, the cross-call facility with the TLB flush as its first
      handler; kernel stacks mapped from arbitrary frames with a
      guard page below each, replacing the boot-time pool (8b), the
      reaper's free becoming an unmap and a batched shootdown. Forces
      the TSO work: the CPU-set join's fence, the thread machine's
      TSO port, the cross-call protocol proof. In order: the theory
      (vm/tlb.lean, DONE 2026-11-02: the machine, the protocol, the
      invariant, and done_clean: a page an unmap frees is in no TLB
      and no table); the HAL's TLB primitives as trusted x86_64 C
      (DONE 2026-11-02, arch/x86_64/hal/mmu.c: space_switch as
      join-then-load, tlb_flush_local as INVLPG, tlb_unmap_fence,
      whole-word entry access); the cross-call facility (DONE
      2026-11-02, concurrency/xcall.c: the mailbox with a link per
      CPU, the polling wait, the TLB flush as the first handler, the
      stop vector for panic; emitted from xcall.lean with its proof
      since 2026-11-10); the page tables replacing the boot
      identity map (DONE 2026-11-02: the three-window kernel half,
      the direct map of all memory, the kernel virtual area; every
      CPU switches to them at bring-up and the boot exercise unmaps a
      page by the protocol across all four CPUs, checking that each
      reads the new frame after the flush); the vm code emitted from
      Lean against the model's steps, map and unmap on the kernel
      virtual area first (DONE 2026-11-02, vm/kva.lean -> vm/kva.c:
      kva_map and kva_unmap under kva_lock through the adaptive
      lock's specification, the status ghost concrete in kva_op, the
      Lang-level invariant and the simulation into tlb.lean's steps,
      unmap_clean_c; the boot exercise now unmaps through it); next
      kernel stacks mapped from arbitrary frames with a guard page
      below each, replacing the pool, the reaper's free as an unmap
      with batched shootdown (the region allocator for the area is
      in, 2026-11-03: vm/kva_region.c, first fit over a sorted extent
      list under a core lock, trusted, with a boot selftest; the
      stacks are in, 2026-11-03: vm/kstack.c maps KSTACK_PAGES frames
      above an unmapped guard page, caches them under a core lock,
      fills the cache at boot, and unmaps a freed stack page by page
      through the proved unmap, at first page by page; a per-CPU TSS gives the double
      fault its own stack, so an overrun prints its frame, which the
      harness's selftest=overrun case checks; the thread cache keeps
      a unit's stack with the record, so unmaps happen only when a
      stack is freed outright; the batched unmap is in, 2026-11-04:
      tlb.lean's `Op` carries a list of paths and `unmap` opens or
      grows an operation in its written phase, `ack` flushes every
      path at once; vm/kva.lean's kva_unmap_run clears a run's
      entries one by one into the record and runs the protocol once,
      proved to the same headline for every frame of the run and for
      the chain it returns, with the test program unmapping runs of
      four; the HAL's flush of a run is tlb_flush_local_run and the
      cross-call carries the run's base and length; kstack_free is
      one shootdown); then address spaces, in the three stages of
      decision 8 (stage A DONE 2026-11-04: vm/space.c, the object,
      made, loaded and destroyed, with a boot selftest; stage B DONE
      2026-11-04: vm/space.lean, kva.lean's two proofs over a space's
      user half with owner `.user S`, a lock and record per space,
      the HAL's mmu_upte making the tables, the cross-call's
      snapshot of S's mask and the members' acks as one program step,
      join and load matched for the test program's switches, the
      same headline for the run and the chain; stage C DONE
      2026-11-04: tlb.lean's `live`, `create` and `destroy`, with
      `destroy_clean` showing an empty set needs no flush; the test
      program creates and destroys its spaces and the emitted
      space_destroy is the lock, the set's check and the trusted
      frees, with the headline `destroy_clean_c` for the root, the
      table and the run's frames). Permissions are in the model
      (2026-11-05): an entry and a cached pair carry a permission,
      `narrow` is the unmap protocol on a page that stays mapped
      with `narrow_done_clean` as its headline, `widen` needs no
      flush. The program side is in (2026-11-06): space_protect in
      vm/space.lean -> space_vm.c, a narrowing (the entry stored
      read-only, the fence, one cross-call over the space's set,
      `done`) then a widening, simulated against `narrow` and
      `widen`, with `narrow_clean_c` as the headline; the HAL's
      encoding is related to `Perm` by vm/space_prot.lean
      (`permOfWord_wordOf`, `takes_right_iff`), the proof split in
      space.lean (invariant) and space_sim.lean (simulation); the
      boot exercise narrows a written page and shows the next write
      refused. The TSO work on the programs is in (2026-11-06): the
      gate, model/DRF.lean, is applied to the area (vm/kva_tso.lean,
      the one-lock form) and to the space program (vm/space_tso.lean,
      the footprint form: a lock per space named by a local, the
      footprint of a CPU in a section its own space's entries,
      permission words, links, record and count, keyed by its id,
      and its two ghost switch words at every pc, the discipline a
      check over the program's text and the indices read off the SC
      invariant through the refinement map), so every TSO-reachable
      state has an SC-reachable view and `unmap_clean_c`,
      `destroy_clean_c` and `narrow_clean_c` hold of it
      (`unmap_clean_tso`, `destroy_clean_tso`, `narrow_clean_tso`),
      with no two CPUs in a section of one lock and nothing but the
      switch's ghost words buffered outside the sections. The
      map's own `prot` is threaded through the test program
      (2026-11-12): space_map's word carries the permission, whose
      model word is written in the body of the space_word call while
      the entry is empty, and the test's maps take the code its last
      protection chose, so `map_step` gives the machine's `map` the
      permission the C stores; the abstraction reads a permission
      only of a mapped entry. Copy-on-write (2026-11-12), in three
      layers. (a) The code: SPACE_PROT_COW is read-only to the
      walker with a software bit (PTE_COW), in the proved encoding
      (space_prot.lean: `Code`, `takes_right_iff`, `floor_le`) and
      in the emitted space_map and space_protect, whose test maps
      and protects with it: writable to copy-on-write is a narrowing
      with its flush, copy-on-write to writable a widening with
      none; proved under SC and carried to x86-TSO by space_tso.lean
      as before. (b) The count: memory_management/page_alloc/
      share.lean -> share.c, two words a frame that only grow, by
      atomic adds, no lock: the count is the references held
      (`count_refs`), no frame is freed while one is held
      (`held_live`), the last drop alone frees (`freed_alone`), and
      a holder that reads itself sole is (`sole_sound`); for any
      number of CPUs, under SC and x86-TSO, the program store-free.
      (c) The kernel: vm/space.c, trusted. space_fork shares each
      page, a writable one narrowed to copy-on-write and flushed
      before its frame has a second mapping; space_fault makes a
      written copy-on-write page private (the sole holder's entry
      writable again; a sharer's replaced by a copy, the old
      translation flushed first, the old frame's reference dropped
      after) and answers any other fault by what the entry says now,
      so a spurious fault is run again; the kernel's own write
      faults too (CR0.WP is set) and is answered from the copy
      primitive; mprotect to writable of a shared frame gives
      copy-on-write; munmap, exit and exec drop references. Each of
      (c)'s steps is one section of the space's lock and a protocol
      the emitted code already runs, written by hand; user/t_cow.c
      agrees with the reference kernel (a fork writing on both
      sides, with and without exec, a page written by the kernel
      while shared, mprotect of a shared page, three sharers, a run
      of forks), and vm/cow_sim.py runs the steps and the count's
      protocol on random interleavings with stalls and stale
      translations and checks, with five mutations it must catch,
      the statements owed as theorems: a frame mapped writable is
      mapped by one space; a frame's count is its mappings and the
      references in flight; no frame is free while mapped; what a
      space reads at a page is what it or its parent before the fork
      last wrote; a write fault on a shared frame ends with a
      private frame of the same bytes. Not proved: those five, of
      the kernel's steps. The route: the steps as programs of
      space.lean (or a module beside it, the test program's frames
      no longer one space's each, and a leaf of the machine a
      mapping, the pair of a space and a frame, since tlb.lean's
      forest gives a page one parent), with share.lean's count in
      the state. The first leg is in, 2026-11-12: vm/cow.lean is
      that module (fork's page, the fault, the shared unmap, the
      map, over two spaces' entries, with the count's words and the
      lock's specification), and vm/cow_step.lean, cow_thm.lean and
      cow_tso.lean prove of its every reachable state, any number of
      CPUs, SC and x86-TSO, that a frame's
      count is its mappings and the references in boxes and hands
      (`count_mappings`), that a frame mapped writable has that one
      mapping and no other reference (`writable_single`), that no
      mapped or held frame is free (`mapped_live`, `ref_live`), and
      that the fault's copying path ends with the entry writable on
      a frame nothing else refers to, the old reference in hand
      (`fault_private`). Of a model whose frames have no bytes: the
      bytes' statements stay with vm/cow_sim.py. The link to tlb.lean is in (vm/cow_tlb.lean,
      a mapping for a leaf, SC): each step a run of the machine's,
      and the stale-entry statement a theorem, `share_clean`. The
      lock's real bodies are in (vm/cow_ref.lean, by refinement,
      SC). Then the concrete program's x86-TSO form, and the printer
      in place of vm/space.c's trusted steps. Nothing here forecloses memory objects: the
      mappings of a frame stand for its owner together, the count is
      the object's when there is one, and the copy-on-write mark is
      on the entry only because no mapping record exists to carry
      it. Open in
      this item: copy-on-write's theorems of the kernel's steps,
      memory objects and the pager, and the walker's reads of
      the entry as a TSO participant (the TLB-side form of the two
      orderings, the join's and the initiator's fence).
  10  User mode. TSS and interrupt stacks, syscall/sysret with
      copy-in/out as the trusted primitives, the first ring-3
      instruction. DECIDED (2026-11-02): a kernel-mode fault is fatal
      except at a user-access site, an instruction of a copy
      primitive named in a fix-up table, where it is the thread's own
      and runs in thread context; the primitives' precondition (no
      core lock, no lock the handler takes) is what keeps every lock
      argument free of faults (root INVARIANTS.md, "Kernel-mode
      faults"; arch/INVARIANTS.md, "User memory access"). Proof: every
      user pointer checked before use, over the dispatch program's
      text, and every user access at a site in the table. DONE
      2026-11-05: syscall/dispatch.lean -> dispatch.c (write, exit,
      ENOSYS; `site_checked`: at the copy primitive's call, in every
      reachable state under any arguments, n <= SYS_WRITE_MAX and
      p + n <= USER_TOP; `calls_eq`: it is the only call); the HAL
      (arch/x86_64/hal/user_entry.S, user.c, trusted): user segments
      in the GDT, EFER.SCE with STAR/LSTAR/FMASK and the kernel GS
      base per CPU, swapgs at every crossing, the syscall entry
      building the interrupt's frame on the thread's stack and
      returning by sysretq, user_enter for the first instruction,
      the TSS's rsp0 and the thread's space set on every return to
      ring 3 (decision 9), SMEP and SMAP on with uaccess_copy_in as
      the one user-access site (rep movsb between stac and clac) in
      a fix-up section the page-fault path consults, a ring-3
      exception ending its thread; space_map takes a protection
      (writable or executable, never both) and space_evict empties a
      lazily kept set before a destroy. The exercise maps a ring-3
      program (boot/user_test.S) and two stacks in a space and runs
      two user threads: both write through the checked path, one is
      refused a kernel pointer by the check and an unmapped user
      pointer by the site's fix-up and exits 0, one loads an unmapped
      address and is killed; the space is evicted and destroyed. The
      harness checks each line. Owed: the dispatcher's proof under
      the real primitive bodies (the call is opaque: its text is the
      HAL's), and the fix-up table's completeness as a theorem rather
      than an inspection of user_entry.S (both in for the two raw
      copies and their table, 2026-11-11, which are now emitted:
      hal/uaccess.lean, uaccess_table.lean, syscall/dispatch_copy.lean;
      the bodies between a primitive's call and the raw copy stay
      trusted: "Proof backlog").
  11  Processes. clone as the one primitive, thread groups, exit and
      wait with the parentage tree, exec via a static ELF loader, the
      minimum of signals a libc needs. DONE 2026-11-05 (decision 10):
      proc/proc.c (trusted) is the thread group with its pid, its
      live-thread count, its parent and children, one counted
      reference to its space, the pending fatal signal and the
      group-exit and exec flags, under one adaptive lock, with a wait
      channel per group on a sleep-queue lock by the permit protocol;
      clone makes a thread of the group (CLONE_THREAD) or a new group
      sharing the space (CLONE_VM) or sharing its pages copy-on-write
      (vm/space.c, space_fork; item 9), vfork blocks the
      parent until the child execs or exits; exit and exit_group,
      wait4 (a pid or any, WNOHANG), kill with every signal fatal by
      default and SIGCHLD ignored, getpid and gettid; the last thread
      out makes the zombie, reparents the children to init and wakes
      the parent; init is pid 1, started by the kernel. proc/exec.c
      is the thread's exec buffer the dispatcher's sites fill, the
      table of static ELF images user/images.S assembles into the
      kernel (user/init.c, user/hello.c, built by user/Makefile as
      Linux x86-64 executables), the loader (PT_LOAD into fresh
      frames, W^X, the stack with argv, envp and the auxiliary
      vector), and the switch: the group's other threads made to
      leave, the old space dropped, the frame rewritten, nothing
      changed on failure. syscall/dispatch.lean grew to the twelve
      calls and the proof to the seven that take a user pointer
      (sites_checked: write's range, exec's path, each vector word
      and each string, wait4's status), with a pointer carried
      across its block by pc range; the HAL's copies install the
      calling thread's space around the site (a thread resumed after
      a block inside a syscall may be on a CPU holding another root)
      and a second site copies out. The exercise is init: fork and
      exec with argv and envp, wait4 and the status, a thread by
      clone, vfork and exec, kill and the signal status, exit_group
      with a spinning thread, EFAULT for a kernel pointer, ECHILD at
      the end; the harness checks every line. Owed: the proofs over
      proc (the references, the tree, no lost wakeup on the channel:
      proof backlog), the file descriptor table and the other
      shareable resources (item 13), signal handlers and masks (DONE
      2026-11-06, item 12: proc/signal.c), the FPU and SSE state
      across a switch (DONE 2026-11-06, item 12:
      arch/x86_64/hal/fpu.c), copy-on-write
      in place of the eager fork (DONE 2026-11-12, item 9: trusted
      steps, the proof owed there), and a loader for segments
      that share a page with different permissions.
  12  The syscall surface for a static shell. ABI target decided
      (x86_64, a named Linux version, static musl first); about
      thirty calls, each checked by the differential harness against
      real Linux. IN PROGRESS. 2026-11-06: the ABI target (decision
      11, syscall/ABI.md: Linux 6.12 x86_64, musl 1.2.5 static,
      Alpine 3.21's linux-virt as the reference kernel under QEMU)
      and the user floating-point state (arch/x86_64/hal/fpu.c,
      trusted: FXSAVE64 at every entry from ring 3, FXRSTOR64 at
      every return, the area a frame of the thread's unit, reset by
      exec and copied by clone; user programs are built for the
      x86-64 baseline now, and init sums a series in four processes
      at once to check it). 2026-11-06, the calls a static musl
      program makes before main and the small ones a shell needs
      (syscall/ABI.md lists each): the dispatcher grew to 33 calls
      and 391 instructions, its proof to every site that touches
      user memory (write and getrandom in chunks with the loop's
      bookkeeping carried, writev's vector and buffers, the
      structure copies through a scratch area with optional
      pointers, set_tid_address's kept pointer), with the pc windows
      generated and the locals told apart by `String.reduceEq`;
      proc/sys.c (trusted) is the heap and the mmap area over the vm
      calls, the TLS base loaded on every return, dispositions and
      masks stored and honoured by kill and delivery (SIG_IGN, a
      blocked signal waits), limits, the clock off the tick, a sleep,
      uname, the ids; init's exercise checks each. The differential
      harness is in (test/diff/run.sh, `make test-diff`): the same
      static binary is init on the reference Linux kernel and on
      this one (the command line's `init=NAME`), and the lines it
      prints are compared; its first program, user/t_abi.c, found a
      thread id that was not the pid, a kill(pid, 0) that was not a
      probe and a madvise that accepted unmapped pages, all fixed.
      2026-11-06, signal delivery: proc/signal.c (trusted) takes a
      group's pending signals at a thread's return to ring 3 and
      drops, makes fatal or delivers each; arch/x86_64/hal/signal.c
      (trusted, axiom entry) writes Linux's rt_sigframe on the
      thread's stack or alternate stack and rewrites the ring-3
      frame in and out, a rewritten frame leaving by iretq;
      rt_sigreturn and sigaltstack are dispatcher cases (433
      instructions then) whose three copies are proved sites, the
      frame's own address and the floating-point image's being
      checked like any pointer; faults go to a handler when there is
      one, wait4 and nanosleep return EINTR, a child's exit sends
      SIGCHLD; a return to a rip outside the user half is refused on
      every path. The differential program agrees with Linux on 66
      lines, six of them these. 2026-11-06, a floating-point bug
      found by review and fixed: the syscall path saved the
      registers after it unmasked, so a thread preempted in those
      few instructions saved whatever the CPU it resumed on had last
      loaded, another process's registers; the save is now in
      syscall_entry before STI, and init holds a pattern in an SSE
      register across getpid calls in eight processes on four CPUs
      (it failed every run before the fix). 2026-11-06, musl: the
      second differential program, user/t_musl.c, is hosted C linked
      statically against musl 1.2.5 (user/Makefile builds it where
      the musl prefix exists; the binary is checked in): libc's
      startup, stdio and the formatter with floating point, the
      allocator's heap and mappings, sigaction through libc's
      restorer, masks, the clock, uname. It agrees with Linux on 29
      lines, after two divergences it found were fixed: write and
      writev took any descriptor (now EBADF outside 0 to 2, a
      condition on the dispatcher's two cases with the EBADF cases
      appended, 439 instructions, the sites' pcs unmoved) and ioctl
      said ENOTTY for a descriptor that is not open. One is left
      open and named in the program: the console is not a terminal
      yet, so libc would buffer it whole and the test asks for line
      buffering (item 13). With `init=NAME` the exercise's kernel
      threads run and do not report: a line of theirs had landed
      inside a test line once. 2026-11-06, mprotect (442
      instructions): a reserved page given a permission gets a
      frame, a mapped page's permission goes through space_protect,
      a hole is ENOMEM; the PROT_NONE reservations are now a table
      per group and a fault on one is SEGV_ACCERR as on Linux; the
      user half's bookkeeping went under a lock of its own (class
      mm), since its counters were read and written outside any
      lock and two threads mapping at once would have been given
      one address; t_abi agrees on 81 lines. 2026-11-06, the sleep
      of decision 15 (scheduler/sleepq.c, time/callout.c under a
      lock): the groups' channels, nanosleep and the futexes to come
      are one wait; both harnesses pass as before. 2026-11-06, the
      rest of decision 13: futex (WAIT with timeout, WAKE, REQUEUE,
      the key the space and the address, the word read under the
      sleep queue's lock by the non-faulting site, which the
      dispatcher checks as a pointer; the timeout a copied timespec
      for a wait only, since REQUEUE passes a count there), clone's
      PARENT_SETTID (clone_settid after the call, a proved site) and
      CHILD_CLEARTID (the word checked and kept, zeroed and woken at
      exit), tkill and tgkill with a pending set per thread taken
      before the group's and a kick out of any wait, clock_nanosleep
      with TIMER_ABSTIME; 491 instructions, 31 sites. The third
      differential program, user/t_thread.c (musl's pthreads): eight
      threads on a contended mutex, a condition variable's broadcast
      and signal, a timed wait that times out, raise in a thread,
      cancellation at a cancellation point, a detached thread that
      unmaps its own stack; ten lines agree with Linux on the first
      run. 2026-11-07, the present bit (decision 14): Perm gains
      `r`, PROT_NONE keeps the page behind a not-present word,
      t_abi agrees on 89 lines. Decision 13 is done; next the
      shell's calls with item 13. Owed from this step: the sleep queue emitted from Lean
      with its no-lost-wakeup theorem (decisions 12 and 15), the
      kick's fenced store-load pair in the TSO model, the walker of
      the thread list, and FUTEX_WAIT with an absolute clock.
      Owed from here: the signal frame's placement
      check proved rather than trusted, stop and continue signals,
      signals to one thread, syscall restart; the floating-point
      discipline is a machine with its theorems as of 2026-11-06
      (arch/x86_64/hal/fpu.lean, proof-only: each CPU's registers
      and each thread's area as state, the crossings, the save, the
      load, the switch and migration as steps; user_registers,
      area_is_state, val_changes, and lax_breaks, the syscall bug
      as a reachable state once a switch may precede the save), and
      the link from the entry code's instructions to its steps is in
      (2026-11-06, arch/x86_64/hal/fpu_entry.lean, proof-only: the
      entry and return code as a program over model/Lang.lean, one
      instruction per crossing-level step, the idle claiming parked
      threads by CAS and switching to them on any CPU, exec's reset
      and clone's copy included; abs_reach, every reachable program
      state is a reachable machine state under Step False, each
      program step one of the machine's or a stutter, so
      user_registers_prog and area_is_state_prog are the machine's
      theorems read off the program; lax_breaks_prog, the same
      program with the save after the unmask reaches a state with a
      thread in ring 3 holding another's registers, by a decided
      run, and lax_not_simulated; what remains by reading is that
      the program's instructions are the asm and C's, said in
      arch/x86_64/INVARIANTS.md). 2026-11-11, row S4, the switch as
      a refinement. (a) hal/fpu.c is emitted: its four functions are
      four statements of a proved program, the registers and areas
      moved by calls of primitives (hal/fpu_prims.h: FXSAVE64,
      FXRSTOR64; the bring-up, an image's bytes and rt_sigreturn's
      copy stay trusted in hal/fpu_image.c), printed by
      hal/fpu_gen.lean and checked on every build; first of
      fpu_entry.lean's program, so that abs_reach was the refinement
      of the emitted text to the machine, then of (d)'s. The machine
      is the specification:
      fpu.lean's val_step, a register file of each thread's own that
      only its own instructions and requests change, with
      user_registers. (b) A thread's end is in both: the machine's
      exit, and in the program the free of a parked thread (the
      reaper's, after the final switch-out), so a record's reuse is
      covered. (c) Under x86-TSO (hal/fpu_tso.lean): the stand-in
      scheduler's words are written by exchanges, and the footprint
      theorem applies with a CPU's footprint its registers and the
      areas of the threads it holds; the theorems hold of every
      TSO-reachable state's view, and a parked thread's area is in
      memory (parked_area_in_memory). model/DRF.lean's theorem is
      stated of the all-zero start and this program starts with
      threads made, so model/DRFStart.lean is the same proof from
      any start (a new file; DRF.lean is untouched). (d) The lazy
      restore (hal/fpu_lazy.lean; the per-CPU owner, of the two
      this line named): a second program that skips
      FXRSTOR64 when the CPU's owner word and the thread's mark name
      each other, with lazy_refines, every state of it projecting to
      a state of the eager program, by model/Sim.lean's lemmas for
      every instruction but the skip and an invariant (V) for that
      one; hal/fpu_lazy_sim.py tried V on executions first and runs
      the program without the clear of a new thread's mark to the
      bug; under x86-TSO hal/fpu_lazy_tso.lean, the owner word and
      the mark in the footprint. hal/fpu.c is that program's text
      now: the save at every entry as before, the load skipped on a
      thread's return to the CPU it last ran on with no other
      thread's return between. Found on the way: this_ccb()->current
      read from a thread context is two loads that a preemption and
      a resumption on another CPU can part, after which it names the
      thread running where the reader was; hal/fpu.c's two readers
      in thread context read it masked (thread_self), and the old
      copy_in_fpu, which wrote the area it named, did not; the
      idiom's other uses in thread context (proc/, files/, syscall/
      and hal/) are not looked at here. And: a signal handler
      starts with the interrupted registers, where Linux 6.12 gives
      it the initial state (MXCSR 0x1f80, FCW 0x37f, the registers
      zero; run on the reference kernel), a divergence of
      hal/signal.c's, mended the same day: the push resets the area
      after the frame is written, and user/t_musl.c compares.
      2026-11-12, (e) composed with the loop's switch
      (hal/fpu_loop.lean): the program is scheduler/whole2.lean's
      test with the four statements at the head of the loop's body
      (the read of ccb.current, a thread's write of its own area, the
      return, ring 3, the entry's save), so a thread is switched out
      by the real scheduler, onto a run queue or a wake list, and
      resumed by any CPU. rel_reach: it simulates whole2.lean's
      program, the floating-point code no step of it (the read of
      current is no step because the loop's invariant says it is
      self already), so the loop's theorems hold beneath;
      current_is_self and one_cpu are what the stand-in assumed.
      FInv, the invariant of the five words, is proved of this
      program directly (the loop's 239 instructions by one argument:
      none writes one of the words), and gives user_registers_loop,
      area_is_state_loop, off_cpu_saved, skip_sound_loop and
      val_step_loop: each thread's register file is changed only by
      its own ring-3 instruction and its own write of its area in the
      kernel (exec's reset, a signal's, rt_sigreturn's image, a new
      thread's start block), by no step of the scheduler or of
      another CPU. Under x86-TSO (hal/fpu_loop_tso.lean):
      fpu_loop_tso, the drained view SC-reachable; off_cpu_saved_tso,
      in memory itself the area of a thread memory shows not RUNNING
      is its state; and loop_tso2.lean's resume_saved,
      pending_running, blocked_saved of this program. The stable set
      had to name the area and the mark of the thread a CPU has
      claimed and is about to resume, not only of the one it runs:
      ctx_switch drains nothing, so the window that holds a thread's
      return to ring 3 can begin in the thread switched from.
      hal/fpu_loop_sim.py ran the invariant and those clauses on
      executions first; three wrong programs break the theorem
      there. Not composed: fork's parent (in that program a thread's
      making is its own write of its area, any image; that the image
      is the parent's is the stand-in's spawn) and a thread's end
      and its record's reuse (the stand-in's reap;
      threads/thread_life.lean has the end over the first family's
      loop). Owed
      on it: those two, over the second family with
      thread_life's program; the harness, which is still read;
      XSAVE and the AVX state. The save deferred to the switch,
      DECIDED by the owner (2026-11-12: go), is IN the same day
      (grains (7) and (8) of S4's list): nothing is saved at an
      entry from ring 3; fpu_sync, the forced save, is called by
      schedule before ctx_switch and by fpu_area_init and
      fpu_area_copy before they clear the caller's mark; on the same
      two words, no third. hal/fpu_defer.lean is the loop's program
      with that in it, simulating whole2.lean's (the hook no step of
      the loop, so no proved pc moved); the invariant is that a
      thread's state is the registers of the CPU that holds it, else
      its area (hal/fpu_defer_inv.lean, _step.lean), and the
      theorems are hal/fpu.lean's specification of that program,
      with read_is_state (a copy out of an area reads the state) and
      off_cpu_saved (hal/fpu_defer_thm.lean; x86-TSO,
      hal/fpu_defer_tso.lean). hal/fpu.c and the calls in
      scheduler/loop.c and hal/trap.c are emitted from it;
      user/t_musl.c reads the registers back from a signal frame,
      after the handler and in a forked child, against the
      reference kernel. Fork's image and a thread's end are proved
      of the scheme with the save at the entry only (the stand-in's
      spawn and reap); of this one they are read (the copy's forced
      save; the hook at a thread's last switch). CR0.TS is not
      proposed: it leaves another thread's registers in the CPU
      under ring 3, the LazyFP disclosure. What they would
      take. In the proofs, little: the model's value is the whole
      image whatever its size, so hal/fpu.lean, the two refinements
      and the composition stand, with the call texts renamed and
      hal/fpu.c regenerated; one thing must be said that FXSAVE64
      let pass, that the area holds an encoding (XSTATE_BV follows
      the processor's in-use tracking, which is not a function of
      the register values), so `area = val` becomes `dec(area) =
      val` with one law, XRSTOR of an XSAVE is the registers, and
      the proofs carry `dec` through unchanged. In the trusted
      lines, most of it: XSAVE64 and XRSTOR64 with a fixed mask
      equal to XCR0 in place of the two primitives (plain XSAVE, not
      XSAVEOPT or XSAVES: their modified-optimization skips a
      component by the processor's own record of the last XRSTOR,
      which is our mark kept by hardware that does not see the
      kernel's writes of an area, and would be a further refinement
      with a hidden per-CPU word); CR4.OSXSAVE and XSETBV per CPU at
      bring-up and CPUID leaf 0xD for the size, with the area, the
      mark's offset behind it, the start block and the reset image
      (now with a valid header) sized from it; rt_sigreturn's image
      checked before it reaches XRSTOR, which faults in ring 0 on a
      header with a bit outside XCR0, a compacted form or a reserved
      byte set, as FXRSTOR64 does on MXCSR's reserved bits today;
      the signal frame in Linux's layout (the software bytes with
      FP_XSTATE_MAGIC1 and the sizes, MAGIC2 after, UC_FP_XSTATE,
      and AT_MINSIGSTKSZ since the frame outgrows MINSIGSTKSZ with
      AVX-512), which is hal/sigframe.lean's layout proof again; and
      the tests (init's exercise and t_musl's handler lines on the
      upper halves; musl uses AVX once CPUID shows OSXSAVE, so every
      differential line is behind it),
      a real clock (an epoch and a finer source than the tick), the
      proofs over proc/sys.c's and proc/signal.c's bookkeeping.
  13  Files and the console. A small VFS over a read-only initramfs,
      devfs, a tty with line discipline over serial and keyboard (the
      first device interrupt thread). The files/vm layer cycle is
      settled here. DONE 2026-11-08 in the three slices of decision
      16, the keyboard owed.
      Slice 1 IN (2026-11-08): the initramfs as a multiboot module
      (user/initramfs.manifest, tools/mkinitrd.py; the boot allocator
      reserves it; files/initramfs.c parses the newc archive in
      place); the VFS core with its three ops tables and mount table
      (files/vfs.c), descriptor tables and filesystem contexts as
      proc's shareable resources (files/fd.c; CLONE_FILES, CLONE_FS,
      fork's copy, exec's close-on-exec, the last thread's drop);
      the copies between user memory and a file emitted from
      files/rw.lean with `copy_within` (every chunk inside the range
      the dispatcher checked, composed with dispatch.lean's
      read_checked and write_checked); /dev/null and /dev/zero
      emitted from files/mem.lean with `zero_in_bounds` under
      files/memdev.c, the console as a device (files/consdev.c,
      writes only) until slice 3; exec loads from a vnode; the
      dispatcher's 21 file calls (read, readv, open, openat, close,
      lseek, fstat, stat, lstat, newfstatat, getdents64, dup, dup2,
      dup3, fcntl, access, faccessat, getcwd, chdir, readlinkat,
      readlink) and write and writev on any descriptor, 702
      instructions and 51 sites proved; files/INVARIANTS.md with
      the three contracts;
      the fourth differential program, user/t_file.c, agrees with
      Linux line for line over the same archive. Found on the
      way: the boot exercise's busy threads and its shootdown
      selftest shared one test word per CPU (the count handler's
      increment landed on a word the read handler had just filled,
      a panic once every few boots once the boot's timing moved);
      the count op has its own words now. Owed from the
      slice: the open-file count theorem (files/fd.c is in the shape
      to be emitted), the core against the contracts, symbolic
      links, a writable filesystem (the one deliberate divergence:
      Linux's initramfs is writable, syscall/ABI.md). Slice 2 IN
      (2026-11-08): pipes (files/pipe.c): a ring in a frame under
      the pipe's lock, the read and write ends two file_ops tables,
      two wait channels on the sleep queue each with a sequence word
      in proc's wait channel's shape, the end of the file at the
      last writer's close, SIGPIPE and EPIPE at the last reader's,
      O_NONBLOCK and O_CLOEXEC; pipe and pipe2 in the dispatcher
      (728 instructions, 53 sites); t_file runs a writer child
      through a pipe faster than it is read and agrees with the
      reference kernel line for line. Slice 3 IN (2026-11-08): the
      console is a terminal. devices/tty/tty.c, the line discipline
      with the reference kernel's default termios (ICANON, ECHO and
      its forms, ICRNL, ISIG), the input ring and line queue under
      the tty lock, readers on the sleep queue in the pipe's shape;
      arch/x86_64/hal/ioapic.c (trusted, axiom entry) routes COM1's
      line to the boot CPU on VECTOR_SERIAL, whose stub is the proved
      handoff_post to the pinned serial interrupt thread and an EOI,
      the thread draining the FIFO into the terminal (the first
      device interrupt thread); /dev/console and /dev/tty read, write
      and ioctl (TCGETS, TCSETS*, TIOCGWINSZ, TIOCGPGRP, FIONREAD,
      TCFLSH) through it; the dispatcher's ioctl copies a request's
      structure in and out through the scratch area (746
      instructions, 55 sites); musl sees a terminal and buffers
      stdout by line on both kernels (the setvbuf lines are gone).
      The harness feeds user/NAME.stdin into both serial ports
      through a pipe chardev once the program prints "t: ready";
      user/t_tty.c reads a plain line, an erased and
      carriage-returned one, a killed one, an end of file and raw
      bytes, and agrees with the reference kernel; VTIME kept
      since 2026-11-11 (raw reads timed from the call or between
      bytes, the test's buckets agreeing). Owed: process groups
      for ^C, the keyboard (the same thread shape on IRQ 1), the
      discipline's proof. Item 13 is in; next item 14.
  14  Boot to shell. init execs a static shell on the console; the
      differential harness runs a scripted session on both kernels
      and matches. IN (2026-11-09): busybox 1.36.1's ash, built
      static against the musl prefix from allnoconfig plus the shell
      and twenty-nine applets (tools/busybox-build.sh; no job control,
      no line editing: the terminal edits), carried once in the
      archive as /bin/busybox with the applets as cpio hard links
      (tools/mkinitrd.py's `link`; files/initramfs.c folds a linked
      inode's names, the data on the last), so the shell execs real
      paths. The kernel gained poll (readiness from a `poll` file
      operation on pipes and the terminal, a periodic re-check until
      a wait queue per file exists), init's environment as the
      reference kernel's (HOME=/, TERM=linux), and a note on the
      console for each unknown system call (sys_enosys), which is
      what found poll. The session, user/sh.session, runs as
      `sh /etc/session.sh` typed once at the prompt (user/sh.stdin,
      user/sh.ready; one typed line, so the terminal's echo never
      lands inside a result, which it did on the reference kernel
      when the whole session was typed): pwd and cd, ls, cat, wc,
      head, pipelines of sort, grep, tr and tail, test, expr and
      arithmetic, exit statuses, id, stat, cmp, redirections, xargs,
      a subshell, a for loop, read from a pipe, missing commands and
      files, the devices: 27 lines agree with the reference kernel.
      `make run APPEND=init=/bin/sh` is the shell on the console.
      Owed: process groups and job control (^C to the foreground
      group, setpgid, tcsetpgrp: item 15), a wait queue for poll,
      select and ppoll, the keyboard for the display.
  15  Job control. IN (2026-11-09). Process groups and sessions
      (setpgid, getpgid, getpgrp, setsid, getsid; kill and wait4 by
      group) as fields of the thread group under proc_lock, copied by
      fork; the controlling terminal (a session leader's open of
      /dev/console, TIOCSCTTY, TIOCNOTTY, /dev/tty as the caller's,
      the hangup at the leader's exit) and the terminal's foreground
      group (TIOCGPGRP, TIOCSPGRP, TIOCGSID), the terminal's words
      under proc_lock so the terminal asks proc (proc_tty_check,
      proc_tty_ioctl) and sends its signals after its own lock, as
      the lock order wants; the stop signals and SIGCONT (a stopped
      group's threads park at their return to ring 3 on the group's
      channel; SIGCONT continues it as it is sent; wait4's WUNTRACED
      and WCONTINUED), SIGTTIN and SIGTTOU for a background read,
      write with TOSTOP or terminal change; system-call restart
      (ERESTARTSYS, ERESTARTNOHAND converted at the return to ring 3
      by the handler's SA_RESTART, the number kept by the entry
      glue), with pause and rt_sigsuspend; init's groups 0 as on
      Linux, so a shell as init has no job control until `setsid -c
      sh` (busybox's setsid), as on the reference kernel. The
      dispatcher gained seven cases (proved). user/t_job.c checks
      the groups, the errors, the terminal (taken by TIOCSCTTY, since
      /dev/console is not a controlling terminal by being opened, as
      on Linux), stop and continue through wait4, ^C typed to the
      foreground child, and a pipe read interrupted by a handler with
      and without SA_RESTART; 34 lines agree with the reference
      kernel. busybox is rebuilt with ash's job control and the kill
      and setsid applets. Since 2026-11-11: SA_NOCLDSTOP (four more
      t_job lines) and the sender in siginfo, si_code and si_pid
      for kill, tkill, tgkill and SIGPIPE (seven more), and
      orphaned process groups (their stop signals dropped, their
      background reads EIO, SIGHUP and SIGCONT to one an exit
      orphans with a stopped member; five more), and a nanosleep,
      clock_nanosleep or poll restarted after a stop waiting to
      its first deadline (four more). Owed: rem written after a
      handler (the dispatcher), the proofs over proc (backlog).
  16  Poll's wait queue. IN (2026-11-09). poll no longer re-checks
      each tick: one shared sleep-queue channel (scheduler/
      pollwait.c, poll_notify) is woken by every pollable event (a
      pipe write, read or close; terminal input), and a poll that
      finds nothing reads the channel's sequence before its scan and
      sleeps comparing it, so an event during the scan is not lost
      (the pipe's shape; scheduler/INVARIANTS.md). poll_notify holds
      only the channel's sleep-queue lock, below every object lock,
      so pipe.c and tty.c call it after releasing their own.
      user/t_poll.c polls pipes with no typed input: nothing ready,
      a byte waited for (a child writes after a pause, so the poll
      blocks and the event wakes it), a timeout that expires, a
      hang-up and an error on a closed end, POLLOUT, POLLNVAL and a
      negative fd; 10 lines agree with the reference kernel.
      select, pselect6 and ppoll are in (2026-11-12): pselect6's
      sixth argument points to {sigmask, size}, a pointer read only
      at run time, so the dispatcher reads the pair by its word
      sites, checks the address so read like any other, and reads
      the set there (syscall/dispatch.lean, "select, pselect6 and
      ppoll"; the timeouts are read the same way and the time left
      written back; the descriptor sets go through the scratch area,
      kept between the sites in the thread's chunk buffer by
      files/calls.c). user/t_poll.c has select, pselect and ppoll
      over a pipe and a wait under a signal set that lets in a
      blocked signal. A per-file
      wait list, which wakes only the interested poll rather than
      every one, is the wait queue's refinement.
  17  The keyboard and the display. IN (2026-11-09). The VGA
      text-mode console (arch/x86_64/hal/vga.c) was already a console
      sink; this adds the PS/2 keyboard on IRQ 1
      (arch/x86_64/hal/keyboard.c), the serial port's interrupt-thread
      shape: a stub hands off to a pinned thread that drains the 8042
      controller (ports 0x60 and 0x64), translates each set-1 scan
      code (keyboard_decode, a pure function of the code and the
      decoder's state) and feeds the bytes to the console terminal
      (tty_console_input), the same terminal the serial port feeds, so
      the line discipline, echo and job control are shared and a key
      appears on both the display and the serial line. The scan-code
      axiom is arch/x86_64/INVARIANTS.md ("hal/keyboard.c"). It is not
      a differential test (the reference kernel's console is the
      serial port, not the keyboard): the boot harness checks the
      decoder with a fixed scan-code sequence (selftest=kbd) and
      drives the live path with the QEMU monitor's sendkey, a typed
      "echo kbd ok" reaching the shell and its output landing on the
      serial line and the display. The extended keys (2026-11-11):
      the arrows, the navigation cluster and the numeric keypad
      (NumLock off) send the Linux console's escape sequences, checked
      by a second selftest=kbd line. Owed: a US layout only.
  18  Frames for a user-space network stack. IN PART (2026-11-16;
      doc/net-survey.md and the n1 grains): PCI configuration by ports,
      a virtio-net driver whose split virtqueue is emitted and proved
      (the transport and the device trusted), /dev/net0 carrying whole
      frames, and the calls the Go runtime makes (eventfd2, epoll,
      sched_getaffinity, getrandom, mmap's reservations, exec's zero
      pages). A gVisor stack over /dev/net0 answers a ping and carries a
      TCP line each way. Owed: the Nebula daemon (n1k), the Go probes in
      the gate (n1f), epoll's no lost wakeup (e1), the virtqueue's
      joined TSO theorem (q1), writev gathering.

Proof backlog alongside: DRF-for-TSO applied to the locked modules
(the theorem is model/DRF.lean's, 2026-11-05, lifted to a lock per
chain with a footprint per CPU; applied to the turnstile, to the
kernel virtual area and to the space program, 2026-11-06, to the
frame allocator, 2026-11-09, and to the descriptor tables and the
filesystem contexts, 2026-11-10; the thread state machine and the run
queue, whose state word a waker's compare-and-swap races, by
model/Lag.lean, 2026-11-09; the sleep queues by the same theorem,
2026-11-10, scheduler/sleepq_tso.lean. Its windows hold eight plain
loads, all of a held lock's list (the enqueue's tail; the requeue's
scan of head, channel and link with the last thread's channel stores
pending; its unlink's links). The stable set of a requeue in its
loop is the head and tail of its two locks and the list words of
every thread whose lock index names one of them, which a
non-draining step of its own cannot change, no plain store writing
an index; and `apart` is "whoever writes a thread's list word or its
index holds the lock the index names, or the index names none"
(`node_owns`), with the lock's mutual exclusion. The SC invariant
said so of every writer but one: the requeue's stores of the new
channel (pcs 268 and 269) came after the clauses about `nc` ended
(the scan's at 243, the move's at 266), so scheduler/sleepq.lean
gained a clause, `mvOn`, the thread on the new lock's list there;
the step theorem took it without a change to its windows. What the
TSO form does not cover is the block across a `switch`, which is the
loop's and in with it (2026-11-11, scheduler/loop_tso.lean,
`pending_running`, `blocked_saved`: BLOCKED is published behind the
save, for a block with a sleep-queue lock and for one without). Owed
there: the two programs composed. sleepq.lean's block is an exchange,
a release and a spin; the C's is the loop's switch, a plain store of
BLOCKED by the thread switched to, and the serve. A program with the
sleep queue's wait over the loop's schedule and finish, the serve
the lock's real release (a read-modify-write, which drains: the
loop's own program has it as a `prim` and so allows BLOCKED to be
pending after it, more behaviours than the C has), related to
sleepq.lean's by a simulation in 7b's shape, would carry
`wake_blocked` to the real block under SC and x86-TSO; until then it
is of the queues' own program, and the link is the text order
scheduler/INVARIANTS.md states. The wake list's, which was
neither theorem's case, is in (2026-11-11,
scheduler/wakelist_tso.lean, by a third theorem, model/Wait.lean:
"Memory model". `wakelist_view`: an SC-reachable state with the
drained memory and the CPUs, but that a drainer spinning on a
PENDING link is there still at its load; wakelist.lean's four
theorems read a drainer only through its chain's root, which the
spin does not move, and hold of the drained view as they stand;
`spin_waits_tso`: a link that reads PENDING in memory has one CPU
about to write it or is in one CPU's buffer). The cross-call's is
in with it (concurrency/xcall_tso.lean, below). The scheduler
loop's is in (2026-11-11, model/Switch.lean and
scheduler/loop_tso.lean: "Memory model", the kind with a switch;
scheduler/loop_tso_sim.py ran the machine on the loop's program
beside the lagging SC state first). The walker's reads of the
pte as a TSO participant are in for the kernel virtual area
(2026-11-11, vm/kva_walk_tso.lean, taken by row M1 while its own
steps wait on the run queue's change): the hardware fills from
memory with the buffers as they are, tlb.lean's machine runs beside
the lagging SC state, whose memory is the machine's own, a table
write is the machine's write at its flush, and `unmap_clean_walk` is
unmap_clean_c of that trace. It rests on three new lines about the
walker in arch/x86_64/INVARIANTS.md, "Page walks and the store
buffer", NOT YET CHECKED by the owner (a walk does not read another
CPU's buffer; nor its own; its accessed and dirty updates cannot
resurrect a cleared entry). The same for the space program is in
(2026-11-12, vm/space_walk_tso.lean: `unmap_clean_walk`,
`destroy_clean_walk`, `narrow_clean_walk`; the lag theorem applies
because the one unprotected word loaded with stores pending is the
CPU's own `current`; the static windows hold the destroy's pc 248,
which no run reaches with a store pending, `run_dyn`; the switch's
`cr3` is a ghost word stored plainly, so the machine of this trace
changes space when that store drains, which allows more than the
processor's serializing MOV does). 7e's bounds
under x86-TSO are in (2026-11-12, model/SwitchRun.lean and
scheduler/whole2_live_tso.lean; board row B3). They are not a
transfer of the state theorem: an instruction of the machine is an SC
step made later, at its flush or its CPU's next drain. What carries a
count is how the lagging state moves: along any run of the machine
the lagging states are an SC run made of steps of the CPUs whose
events they are (`lag_run`), so a ranking bounds it as it stands
(`schedule_bounded_tso`, `drain_bounded_tso`, `tenure_bounded_tso`:
SCHED_MAX, DRAIN_MAX and the tenure's bound, unchanged, of SC steps
of the lagging run); and a machine in which every CPU executes and
every buffer flushes in every Fq events reaches the goal, in the
lagging state, within 2 * Fq * m events (`lag_fair_exit`,
`schedule_fair_tso`). The drain's wait for a PENDING link, which
under SC ends at its pusher's link store (pc 62), ends on the machine
when that store leaves the pusher's buffer: in the lagging state the
pusher stands at that store, awaited, until then, and its flush is
its event; that is the 2, and no constant of 7e's changes. Fq in the
hardware's terms, that a store buffer drains within a bound, was a
question for the owner and is answered (2026-11-12): the buffer is
drained eventually. It is now a line of arch/x86_64/INVARIANTS.md,
with Fq a symbolic constant that has no number. Also: lending
once a lock needs it (designed, not decided: "Lending", among the
decisions); the adaptive lock's progress: its invariant
is in (2026-11-11, concurrency/adaptive_live.lean, `wake_coming`:
while a thread is enrolled on a lock the lock is held, or a releaser
is between its clear of the owner and its wake, or a thread is on
its way to the fast path; `release_sees_flag` and `empty_owes_none`
close the two exits a releaser has without waking; under SC and
x86-TSO). The bound is in too (2026-11-11,
concurrency/adaptive_bound.lean, in model/Progress.lean's form).
DECIDED (2026-11-11): the bound assumes the pick is good. The
abstract pop retries a `choose` until it names an enrolled thread,
which no step count bounds; the bound is stated of the runs in which
each pick names a thread enrolled on the lock, which is what
turnstile_step.lean proves of the real pop (it takes the queue's
head), and adaptive.lean's program is left as it is (the other
course, a bounded scan in the abstract body, re-proves the lock and
every client's pc map). A holder's section is the client's stated
bound. As proved: a wake of lock l is pending (`Pend`) while a thread
is enrolled on l or about to be, or popped and not yet woken, with no
bad pick in flight; the candidates are adaptive_live's pipeline by
CPU (the holder, a releaser past its clear, a thread on its way),
each with a rank, its own steps to the wake's compare-and-swap with
the waits ahead at their worst; the lock barges, so the CPU awaited
is whom a candidate of least rank waits on (itself, or the holder of
the chain lock's ticket being served while it spins), and no step
raises the least rank while an awaited step lowers it (`cand_step`).
`wake_bounded_from`: at most WAKE_MAX n S D = S + D + 38 + n * CHAIN
awaited steps, CHAIN = 19 a chain lock's tenure, S the holder's
section, a parameter (the test's is one label), and D its stretch
off its CPU, a parameter too (below); `awaited_some`:
someone is awaited (`Tickets`, every ticket has a holder);
`pend_exit`: only the compare-and-swap at pc 74 by a releaser of l
ends the wait; `owner_held`: an owner word that is not 0 names a
thread whose CPU holds the lock, the converse of adaptive.lean's
`holdS`, which is what replaces a thread that loses the fast path's
race by the holder it lost to. concurrency/adaptive_sim.py tried the
ranking on executions first. Found on the way: adaptive.lean's test
never blocked. A thread held one lock at a time and was RUNNING
while it held it, so a spinner's read of the owner's state always
said RUNNING, the spin never gave up, the flag was never set, and
every state reached from the initial one was on the fast paths (the
simulator counted no wake in two million steps before it was
steered; `never_blocks` and `test_owes_none` proved it, and are
deleted). The lock's proofs did not depend on it, their invariants
admitting every state of the slow paths, but `wake_finds_blocked`,
`wake_coming` and the bound, read of the test's reachable states,
were about no state at all. DECIDED by the owner and in (2026-11-11,
row B1b): the test's holder may be taken off its CPU inside its
section and put back (adaptive.lean, `offCpu`: a `choose`, then the
state word exchanged to RUNNABLE and back to RUNNING, the
scheduler's switch-out and its later claim, the claim collapsed into
the thread's own exchange as the block path's resume is; five
instructions, pcs 44 to 48, every later pc up by five, `acquire` and
`release` untouched and adaptive.c byte for byte the same; a first
form of the edit, B1's 2a72d17 an hour earlier, published RUNNABLE
at the label by the parity of the lock held, with no pc moved and
no return to RUNNING, and this one replaces it). The
invariant gained one clause (`off`: a holder between the two
exchanges is RUNNABLE; `away_owns`: and still the owner) and the
step theorem two lemmas; `wake_coming` went through on the new pcs
alone. The bounds gained a term: a sleeper now waits for the
holder's return as well, the model has no scheduler, and the
exchange that makes the holder RUNNING again is a step of its own
CPU, awaited like any other and charged D, a second parameter that
need only be positive. What D stands for is ASSUMED of the
scheduler: a RUNNABLE holder is picked and claimed within D. Nothing
proves it yet, and without lending it depends on every thread above
the holder's own priority; that is what lending is for, and the
calls of concurrency/lend.lean are not in this program (B1 wires
them: `lend_inherit` belongs in the block path after the enrolment,
pcs 31 to 35, `lend_waive` in the release's section by the pop, pcs
72 to 74). That the test now blocks is proved, not only counted:
`block_reached` is a schedule on two CPUs from the initial state to
a thread BLOCKED and enrolled on a lock whose holder is RUNNABLE,
`sleeper_woken` its continuation through the release, the wake and
the resume, and in the state between a wake is pending and the lock
wanted (`asleep_pend`, `asleep_want`: both bounds count something of
the test's own states). concurrency/adaptive_sim.py runs unsteered
and fails if no thread falls asleep on a held lock. Owed still: the
holder that blocks while holding (a second lock inside the first),
which this test does not have. The trace forms under x86-TSO are in
(2026-11-11, concurrency/adaptive_tso.lean): a TSO run is a list of
instructions and flushes, `AwaitedT` counts the awaited CPUs'
instructions along it, a flush never counted, and for a program free
of plain stores started with empty buffers that count is the SC
count of the run's instructions (`awaitedT_sc`); so
`wake_bounded_tso`, `acquire_bounded_tso` and
`chain_tenure_bounded_tso` hold with the same numbers of every state
x86-TSO reaches, and `block_reached_tso` is the sleeper on a held
lock reached there. It carries nothing for a program with plain
stores: no bridge theorem in model/ relates counts yet. That the thread woken is
the oldest is in (2026-11-11, concurrency/turnstile_fifo.lean), of
the turnstile's own program: a state has one FIFO per lock, and it is
followed across every instruction (`fifo_step`): the blocker's head
or link store appends at the tail (`enrol_last`), the waker's head
store takes the head (`pop_head`), nothing else changes any lock's
FIFO; so a sleeper at position p is on its FIFO for at most p + 1
pops of its lock and leaves it only by the pop that takes it
(`wake_order`, in model/Progress.lean's form with the pops as the
steps counted; `leaves_by_pop`). Owed, and the next large piece of
this row: the same of the lock. adaptive.lean's turnstile is a
membership word and a count, its pop a `choose`, and nothing relates
that abstraction to turnstile.lean's bodies but the text of two
calls. The relation is a forward simulation in model/Sim.lean's form,
7b's shape (scheduler/whole_r.lean): adaptive.lean's acquire and
release with `block` and `wakeone` in the calls, the turnstile's
invariant kept by that program's steps given callers that hold the
chain lock (as whole_j keeps the queue's), and every state related
to one of adaptive.lean's by "enrolled on l" being "on l's FIFO" and
the count its length. It turns the good pick the bound assumes into
a theorem and carries `wake_order` to the lock's steps. What each
lock promises an acquirer is in (2026-11-11,
concurrency/adaptive_progress.lean), and it is two different things.
A chain lock's ticket is served in turn (`chain_tenure_bounded`,
(n + 1) * CHAIN awaited steps: 7e's `tenure_bounded` of the sleepq
locks in the adaptive lock's program). An adaptive lock that is
wanted is taken by someone (`acquire_bounded_from`: while any thread
is in adaptive_acquire(l), a compare-and-swap takes l within
ACQ_MAX n S D = S + D + 37 + n * CHAIN awaited steps; the holder,
through its section and its stretch off its CPU, then a
thread awake in its acquire or the releaser and the thread it wakes;
`want_exit`, `acq_awaited`), and no thread is promised it
(`barging_starves`: on two CPUs, every CPU stepping in every
twenty-five steps for ever, one thread attempts the lock every
round and never holds it, the other retaking it with the first at
its compare-and-swap and the lock free). So: no deadlock and no
idling, with bounds; starvation possible, a woken thread included,
since it returns to the same compare-and-swap and, losing, enrols at
the tail. Nothing short of handing the lock to the thread woken
changes that, and concurrency/INVARIANTS.md decides against handoff;
this is the fact lending has to be designed around (it bounds how
long a holder is kept from running, not how often a waiter loses); address space invariants (vm/tlb.lean has the
TLB half;
the kernel virtual area's map and unmap are related to its steps by
vm/kva.lean's simulation, and a space's user half, its creation and
its destruction by vm/space.lean's, and permissions in the model by
its `narrow` and `widen`, and space_protect's program by
`narrow_clean_c`, the map's `prot` through the test program and
the copy-on-write code in the encoding, 2026-11-12; a frame's share
count is in, memory_management/page_alloc/share.lean, `count_refs`,
`held_live`, `freed_alone`, `sole_sound`, SC and x86-TSO; the model
of copy-on-write's steps with the count is in, vm/cow.lean,
vm/cow_step.lean and vm/cow_thm.lean, `count_mappings`,
`writable_single`, `mapped_live`, `fault_private`, SC, and
vm/cow_tso.lean, x86-TSO, and vm/cow_ref.lean, the lock's real
bodies, SC, and vm/cow_tlb.lean, its link to tlb.lean with
`share_clean`, 2026-11-12; owed: the
fork and fault steps, trusted in vm/space.c, emitted from it with
the five statements vm/cow_sim.py checks on executions and item 9
lists; the area's own paging-structure
pages as
pages of the model rather than one table made by the trusted
mmu_kpte, and the TSO forms of its two orderings, the join's and
the initiator's fence); the kernel virtual area's region allocator
is in (2026-11-11, vm/kva_region.lean -> kva_region.c, the extent
list and the record pool under the core lock, inlined by `call` as
the run queue's is: no two outstanding runs overlap, `runs_disjoint`;
with no CPU in a section the free extents are sorted runs of the
area, no two adjacent, that no outstanding run meets,
`extents_merged`; a run freed with a record to spare is inside one
free extent at its release, `free_merges`; a section is at most
KVAREGION_MAX = 30 + 7 * KVA_EXTENTS model steps, `section_bounded`;
four of the five bad paths dead, `bad_dead`; all from zeroed memory,
the boot CPU donating the records and freeing the area, for any
number of CPUs, and under x86-TSO by `drf_tso`,
vm/kva_region_tso.lean. The invariant is not written by pc inside
the sections: a CPU inside one carries its run to the release, a
function of memory and its own state that no other CPU's step
disturbs, and each section is one sequential theorem; HACKING.md,
recipe 13. vm/kva_region_sim.py tried the invariant and found the
bound's constant on executions first. The count is in (2026-11-11,
vm/kva_region_count.lean, over `Inv` as adaptive_live over its own):
on the C's runs, the model's in which no CPU returns from the
pool-empty primitive (`CReach`; the model falls through it and then
overstates the count by the pages dropped), kva_region_free_pages is
the sum of the free extents' pages whenever no CPU is inside a
section (`count_is_sum`), a CPU inside one reaches its release with
that so again (`count_in_section`), and alloc's subtraction from it
does not wrap (`count_no_wrap`); under x86-TSO too (2026-11-11,
vm/kva_region_count_tso.lean: a TSO run in which no CPU steps from
the primitive drains to an SC run of the same kind, each instruction
the view's SC step and each flush none, so the three theorems hold
of the drained memory, and `count_is_sum_mem` of memory itself with
no CPU in a section; `count_in_section` keeps its form, a run to the
release, which is what crossed for nothing). Owed: conservation, that free and
outstanding together are the whole area, which the live bad path, a
free with the pool empty, breaks in the model as the panic does in
the C, and so wants the path made dead by a bound on outstanding
runs or stating over the C's runs, as the count now is (it would
also bound the count by KVA_PAGES, so that free's addition to it
does not wrap); and the clients,
vm/kstack.c and the boot exercise, which are trusted C and of which
the theorems assume that they free exactly what they were handed);
the slab is in (2026-11-11, row K1; replaced on 2026-11-12 by the
slab with per-frame state, "The slab's redesign" below, under the
same file names, so what follows to "the callers' discipline" is of
the first slab, whose files are gone:
memory_management/slab_alloc/slab.lean -> slab.c, with slab_list,
slab_inv, slab_step and slab_thm; kmalloc and kfree are slab.h's
casts around the emitted slab_alloc and slab_free, an object being
its address). Recipe 13 again, with two things the region allocator
did not have. A section is not all sequential: the grow calls
frame_alloc in the middle of it, to this proof a `choose` and a
compare-and-swap of a frame's owner word from 0 to the slab's tag,
which other owners of frames also write; so a section is cut at the
last test before the lists are written, its head proved by pc with
`Stable` holding and the CPU's view saying what it has read or
claimed, its body a run. And a word of the lists is also a client's:
a free object's link is the object's first word, which its holder
writes at will once it is handed out (the test's holders do, with
any value, a free object's address among them); so a run carries the
set of objects in other hands and proves at each step that it
touches none (`Wp`'s first conjunct, `Others`), which is what lets a
holder's store leave the run of a CPU inside a body standing.
Proved, of the program with the adaptive lock's real bodies, 244
instructions, through its specification (91; `sim_ok` a decide), for
any number of CPUs: `objects_disjoint`, no two outstanding objects
overlap; `object_placed`, an outstanding object is at least the size
asked, of one of the eight classes, at a multiple of its class size
in a frame whose owner word is the slab's; `lists_ok` with
`free_apartA`, the free objects of a class are a chain without
repeats, each an object of the class, none in a hand, none
overlapping an outstanding object; `lock_exclusive`; `bad_dead`, no
CPU is at slab_bad_free; and of the program with the specification,
`free_returnsA`, a freed object is the head of the list of the class
it was allocated from four steps later, and `section_boundedA`, the
lock is given up within SLAB_MAX = 25 + 7 * (FRAME_SIZE / 16) of its
owner's steps. memory_management/slab_alloc/slab_sim.py checked the
invariant on executions first, the count included. What the row's
brief stated that is false of this slab, or true for nothing: "a
slab's frame goes back to the frame allocator only when every object
in it is free, exactly once" holds of no step, since the slab never
returns a frame (it keeps no count per frame and its free objects of
a class are one list, so it cannot tell when a frame is whole); and
"a double free or a free of a foreign pointer is a dead path or a
stated bad path that stops" is true of a pointer into a frame the
slab does not own (the bad path, dead for the test's callers) and
false of the rest: a second free of an object, or a pointer into the
middle of one, is not detected by this slab, pushes the object
twice or a non-object once, and hands it out twice. The theorems
are therefore of callers that free what they were handed, once,
which is assumed of every caller (memory_management/INVARIANTS.md,
"Relies"), as the frame allocator's theorems assume of its callers
that they free what they own, though frame_free does check. Both
want a slab that keeps per-frame state (a count of objects out and a
free list or a bitmap per frame, where struct frame has one word,
`aux`): OPEN, the owner's, since it changes what the kernel
guarantees and what a frame's entry holds, a struct row V1 is
editing this wave. Under x86-TSO too (slab_tso.lean, the footprint
form of model/DRF.lean, `slab_tso`): the lists' words are the
lock's, and the one store outside the section is a holder's to its
own object, pending at most until the lock's compare-and-swap in
kfree; a CPU's footprint is every protected word but the first words
of objects in other hands inside the section, and its own object's
first word after its store, and what keeps a section's accesses out
of a holder's footprint is the same `Others` (`body_safe`). The count is in too (`count_ok`: frames_taken[c] times
FRAME_SIZE is the class's size times its free and held objects when
no CPU is writing the lists; inside a section the frame being carved
is counted up to its mark, a sum over the CPUs' views). Owed: the
simulation from the slab's
one-step frame_alloc to frame.lean's program, without which "the
frame the slab was handed is no one else's" is frame.lean's
`one_owner` read as a specification, not a theorem of one program;
that every other owner of frames leaves the slab's alone, likewise;
the callers' discipline, per caller, where callers are emitted. The
thread cache above it is in (2026-11-12, row K1:
threads/thread_alloc.lean -> thread_alloc.c, with thread_alloc_list,
_inv and _step; thread_cache_push, thread_cache_pop, thread_alloc and
thread_free emitted, the core lock tcache inlined by `call`; making
and resetting a unit, the storage, the boot fill and the reaper's
loop stay trusted in thread_alloc_unit.c). The slab's shape again,
the record's link being the zombie list's while the record is out of
the cache as an object's first word is its holder's, and one thing
more: a record comes into a hand outside the lock (thread_unit_new,
to this proof a compare-and-swap of a ghost `born` word from 0), so
a run also proves that it touches only records that were made, and
the claim leaves it standing (`Wp.claim`). Proved for any number of
CPUs: `handed_once`, a record is in at most one hand; `cache_ok`,
the cached units are a chain without repeats, no record in a hand
among them, and thread_cache_free its length; `lock_exclusive`;
`section_bounded`, TCACHE_MAX = 8; `refill_may_block`, thread_alloc
is at thread_unit_new only with thread_may_block() true, which is
"Creation never blocks" of the emitted code, what thread_may_block
answers being trusted. threads/thread_alloc_sim.py checked the
invariant on executions first. The interface with the lifetime
theorem: thread_life.lean assumes an exiting thread's record "is not
in the cache before thread_free", and proves that thread_free is
called with a record on neither of its lists by one CPU
(`recycle_unlisted`); this module proves the first of callers that do
the second, and of a run as well as a state: `hand_kept`, a record in
a hand stays there through every step until its holder's own push
enters its section, and `hand_new`, a record that comes into a hand
is in no other, so no thread_alloc returns a record between its
hand-out and its holder's thread_free. No program has both, and the token of thread_wakers.lean
"returned to the cache by thread_free" is not this module's `Handed`
by any theorem. Under x86-TSO too (thread_alloc_tso.lean, the
footprint form again: the link's store by a holder outside the lock
is drained by the ticket's fetch-and-add, and a record that comes
into a hand outside the lock was not made before, `view_step`, so no
section has a store pending to it). Of a run as of a state:
`hand_kept` and `hand_new` (above, "In flight"). The boot allocator
is in beside them (2026-11-12, the coordinator's addition to row K1:
memory_management/boot_alloc.lean -> boot_alloc.c, with
boot_alloc_inv.lean; one CPU, an assertion at each pc, HACKING.md
recipe 15's last paragraph). Proved for any module range and any
map entries: `regions_ok`, `bump_inside`, `bump_grant`, `late_empty`,
`freed_once`, `freed_usable`, `release_complete`
(memory_management/INVARIANTS.md, "Boot population").
memory_management/boot_alloc_sim.py checked the invariant on
executions first, and three mutants (the overlap test dropped, the
release's test of the bump dropped, the bump left open) fail it.
What the proof found in the trusted C. It recorded whatever the map
said: two overlapping type-1 entries would have put frames on the
free list twice, unseen by frame_free, the frame being marked owned
by boot before each free; the emitted put refuses the overlap and
the kernel stops. Its release had a clause that was never true
(`p >= module_end && ... && p < module_end`), so the pages between
the image's end and a module that does not start there are skipped
with the image: neither allocated nor freed, a loss of memory and
not of safety; the emitted release says what the C did, and whether
to free those pages is a change for whoever owns the boot path.
The slab's redesign (the coordinating session's ruling of
2026-11-12 above, CONFIRMED by the owner the same day) is the
kernel's slab since 2026-11-12
(memory_management/slab_alloc/slab.lean -> slab.c, with slab_list,
slab_inv, slab_step, slab_thm and slab_tso; slab_sim.py checked the
invariant on executions first; the first slab's files are deleted). Four words per frame in a side table of the slab's own, 32
bytes for every frame of memory, under one percent: a frame's free
objects, its count of objects out, and its links on its class's
list of frames with a free object. kfree walks the frame's free list
(at most the frame's objects) and takes the bad path, writing
nothing, for a second free, an interior pointer and a frame that is
not the slab's; a frame whose last object comes back goes to the
frame allocator unless it is the only frame on its class's list.
The simulator holds the invariant on executions with every such
free tried, under one discipline: no CPU enters kfree's section with
an object in another CPU's hand, which no allocator can see. Four
mutants fail it (the walk dropped, the alignment test dropped, the
count not lowered, a head not moved on unlink). In: the lists
(slab_list.lean: a frame's free objects as a chain of its slots
with the count, a class's frames doubly linked, `Stable`, and one
lemma for each thing a section does: the pop that keeps the frame
listed and the one that takes its last free object, the carved
frame's joining, the push, the full frame's joining, and the frame's
return, where a count shows no hand holds an object of it), and the
sections' bodies as runs (slab_inv.lean: the pop in its three
endings, the carve and the grow, slab_free's scan with the walk,
its bad paths for any number at all that is in no other hand, and
the caller's own object pushed in seven endings, the frame's return
among them; a body is at most BODY_MAX = 23 + 7 * 256 steps), and
the step theorem (slab_step.lean, `inv_step`, `inv_reach`): the
invariant holds at every state reached by allowed steps, for any
number of CPUs, a step being allowed unless it enters slab_free's
body with a pointer that is not the caller's own and is in another
CPU's hand (`Allowed`, `DReach`), and the theorems of the program
with the lock's specification (slab_thm.lean): `objects_disjointA`,
`object_placedA`, `object_fitsA`, `lists_okA`, `lock_exclusiveA`,
`body_boundedA`, and the three the old slab could not state:
`own_never_badA` (a bad path only with a pointer not the caller's
own), `wild_never_pushesA` (the push only with the caller's own
object, so a second free, an interior pointer and a foreign frame's
address write no word) and `frame_return_emptyA` (at the step that
gives a frame back no hand holds an object of it). The same are read
off the program with the lock's real bodies (slab_thm.lean, `progC`,
308 instructions, `sim_ok`, `DReach_refines`: the discipline is read
through the pc map, `AllowedC`, `DReachC`): `objects_disjoint`,
`object_placed`, `lists_ok`, `lock_exclusive`, `own_never_bad`,
`wild_never_pushes`, `frame_return_empty`. The whole section with
its head is bounded (`section_boundedA`, SLAB_MAX = 36 + 7 *
(FRAME_SIZE / 16) of the owner's allowed steps, eleven more than the
old slab's). Under x86-TSO (slab_tso.lean, `slab_tso` and the
theorems' `_tso` forms): every state reached by allowed steps has,
drained, a state reached under SC by allowed steps; the theorem is
model/DRFStep.lean's, DRF.lean's footprint form for runs under a
discipline, new with this. The frame's return became an exchange in
the model for it (frame_free takes a lock; a plain store of the
owner word would have raced the test's other users of frames).
The emission: slab_gen.lean prints slab.c from it; the four words
are `struct slab_meta` (slab_prims.h), an entry per frame in a table
allocated by slab_table_init from the boot allocator (one call in
start_kernel, after frame_init); slab_frame_of answers for every
address, slab_no_frame for one outside the frame table, so a wild
kfree reaches the bad path and not a stray table entry. What it
changes for callers: a second kfree, a kfree of an interior pointer
and of a pointer outside the slab's frames now stop the kernel
instead of corrupting the lists, and memory comes back to the frame
allocator. Owed: the simulation joining the slab's one-step
frame_alloc and frame_free to frame.lean's program; the callers'
discipline per caller, where callers are emitted (what is left of
it: no free of a pointer that is not the caller's own into an object
another thread holds).
K1's row, Owed, in order (grains, written 2026-11-12 at the
wind-down, the row stopped at b7e23f1; each is one session's. g1,
g2 and g3 can run side by side; g4 follows nothing but is larger;
g5 follows g4. Lean discipline as HACKING.md: LEAN_NUM_THREADS=2,
one heavy job at a time).
g1 (smaller model, by imitation; done, 5e3e9b7). A mutant check of slab_sim.py in
the tree. File: memory_management/slab_alloc/slab_sim.py. Change:
add a `--mutants` mode that reruns the invariant with each of four
edits of the parsed program (the walk at abstract pc 117 to 119
skipped; the remainder test at 113 skipped; the owner test at 102
skipped; the frame's return at 149 made unconditional) and exits
nonzero unless every mutant fails; the four were run by hand on
2026-11-12 and are not kept. Imitate
memory_management/boot_alloc_sim.py's mutants. Check: the script
passes plain and `--mutants` reports four failures; no Lean.
Done (5e3e9b7): `--mutants` reruns the plain runs (seed 7, 60 of
40000 steps) on each edit, found by its instruction, and the four
fail: the walk skipped (117 a jump to 120, so x is the chain's head)
by "a holder's own free took the bad path"; the remainder test (113)
and the owner test (102) by "a free of any number at all pushed";
the return unconditional by "a frame returned with its count not
zero". The last is read as both tests between a free and the return
made jumps (138, the count is zero, and 141, the class's one frame is
kept): with 138 alone the mutant survives, at four times the budget
on four other seeds too, and that is a finding of reach, not of a
clause. Its return, of a frame with an object out, needs a free that
leaves a frame with an object out while another frame of the class
has a free object, so three objects of one frame out at once with a
second frame grown; each CPU here holds one object, and with ten
CPUs it still was not reached. The check is there (the count's
assertion at the return); what is missing is a workload in which a
CPU holds several objects (hands as lists, the discipline per
object), an invention beyond imitation, not made. Imitation note:
boot_alloc_sim.py's mutants are other copies of the text by
BOOT_ALLOC_SRC; the edits here are of the parsed program, and
SLAB2_SRC still serves the other way. By hand, the walk's verdict
lost instead (116 x := 0, every free not refused earlier goes on)
fails by "a free of any number at all pushed".
g2 (smaller model; done, 9bbe31c). The section's bound of the program with the real
lock's steps counted through the pc map. File:
memory_management/slab_alloc/slab_thm.lean. Statement:
`section_bounded`, the concrete form of `section_boundedA`: a run
of one CPU of `progC` by `AllowedC` steps through which
`holdsL (absCpu ..)` holds has at most SLAB_MAX steps whose image
under `rmap.φ` moves (the stutter steps are the lock's own, bounded
by concurrency/adaptive_spec.lean). Imitate the way
threads/thread_alloc_step.lean states `section_bounded` over its
concrete program, and `DReach_refines` here for carrying
`Allowed`. Check: `lake build
memory_management.slab_alloc.slab_tso` with no sorry, the axiom
guard added.
Done (9bbe31c): slab_thm.lean, `section_bounded`: from a `DReachC`
state, a run of one CPU of `progC` (`runKC`) by `AllowedC` steps
through which `holdsL (absCpu ..)` holds (`allInC`) has at most
SLAB_MAX steps whose image under `rmap.φ` moves (`movesC`).
`run_refines` matches the run by one of `progA` from the state
`DReach_refines` gives, the steps that leave the abstract state
alone dropped, so `section_boundedA` applies. The stutters, the real
acquire's own steps inside one abstract instruction, are not counted
or bounded here; the axiom guard is added.
g3 (smaller model; done, d64242a). A boot exercise of what kfree now catches and
of a frame's return. File: arch/x86_64/boot/start.c, mem_selftest
only (trusted C). Change: allocate FRAME_SIZE / 16 + 1 objects of
16 bytes (two frames), free all, and assert frame_nfree rose by one
(one frame kept, one returned); no deliberate bad free, which
panics by design. Check: `make NOCHECK=1`, test/boot/run.sh PASS,
test/diff/run.sh PASS.
Done (d64242a): mem_selftest allocates FRAME_SIZE / 16 + 1 objects
of 16 bytes (each 16-aligned, no two the same), frees them all, and
panics unless frame_nfree after the frees is its value before them
plus one; at boot it is, so the slab did what `frame_return_empty`
and "A frame goes back" say (one frame kept, the other returned), and
the selftest line still prints. No bad free is made. With it,
g1's want: slab_sim.py gains a crowd, one run in ten (eight CPUs,
1024-byte objects, four to a frame, each holder parked with its
object for 200 to 3000 of its turns), and counts the free into a
frame that keeps objects out while another frame of the class is
listed (it never happened before; now about a hundred times). The
program still holds one object per CPU (the free follows the alloc
in progA); the crowd gets several objects of a frame out by several
CPUs, which is all the mutant needed. The mutant g1 left alive, the
count test (138) alone made a jump to the return, now fails ("a
frame returned with its count not zero") and is the fifth of
`--mutants`, "5 of 5 failed". Gate: `make` (no warning, every
matches line), test/boot/run.sh PASS, test/diff/run.sh PASS; after
the rebase over S4's C, `make NOCHECK=1` and both tests again.
g4 (larger model: a new simulation between two programs with
different step grain, no module to imitate closely). The join of
the slab's one-step frame_alloc and frame_free to frame.lean's
program. Do not edit page_alloc/frame*.lean (V1's). New file:
memory_management/slab_alloc/slab_frame.lean. Statement: for the
program that is slab.lean's `alloc`/`free` with `frameAlloc` and
`frameFree` replaced by frame.lean's bodies under frame_lock, every
reachable state projects (model/Refine.lean, an `RMap` whose φ
sends frame.lean's section to the one abstract pc 31 or 149) to a
`DReach` state of `progA`; consequences to state: a frame the slab
is handed has no other owner (frame.lean `one_owner`), and a
returned frame is not returned again (`freed_once`). The obstacle:
frame.lean's owner word is its `owner`, written inside frame_lock,
while slab.lean's test has other owners compare-and-swap `fown`
with no lock; the composed test must make those other owners
frame.lean's callers too. First step, small: write the composed
program and a simulator for it (imitate slab_sim.py) before any
proof.
g5 (after g4; smaller model once g4's map exists). Delete from
arch/x86_64/INVARIANTS.md's slab_prims.h line the sentence that
reads frame.lean's theorems "as a specification", and from
memory_management/INVARIANTS.md "Not proved: the simulation", citing
slab_frame.lean. Check: the cited theorems exist with axiom guards.
Not a grain of this row: thread_unit_new and thread_unit_reset
(threads/thread_alloc_unit.c, trusted) against
concurrency/turnstile_step.lean's `ownership`; the stale sentence
in threads/thread_life.lean's docstring about the cache (P1's
file); the reference side's flake in test/diff's t_abi.
Trusted still: boot_map.c (the multiboot structures, the storage,
the order of the calls, the zeroing) and boot_alloc_prims.h. Not
proved: wrap (the map's sums are taken below 2^64), and that
frame_free's list is empty of these frames before the release, which
is frame.lean's with the boot's owner mark. Owed: the three trusted wakers'
creation with the cache; a unit's turnstile and stack against turnstile_step.lean's
`ownership`;
the cross-call
protocol is in (2026-11-10, concurrency/xcall.lean -> xcall.c: every
counted mailbox runs the handler exactly once per request, the wait
returns after the last run, a request is not read after its frame,
for any number of agents with any agent draining any mailbox, which
covers a stub on a CPU that is itself pushing or draining;
xcall_irq.lean, the same program under an interrupt discipline:
with the push window masked no drain waits on a CPU that cannot
move, and with it open, as the trusted C had it, two CPUs calling
each other deadlock. Its TSO form is in (2026-11-11,
concurrency/xcall_tso.lean, by model/Wait.lean as the wake list's:
`xcall_view`, xcall.lean's six theorems of the drained view up to a
drain's spin, and `return_drained`, an initiator that counted a
mailbox returns with an empty store buffer, the acknowledgement that
ends its wait being made by a drain that has read the link in
memory; one clause was needed beside the SC invariant, `owe23`, the
mailbox owes the run at the link's store, and is proved over it in
the new module). The TSO form over xcall_irq.lean's discipline, a
stub on its CPU's own store buffer, is in too (2026-11-11,
concurrency/xcall_tso_irq.lean, by model/TSOIrq.lean: the six
theorems, `return_drained_irq` and `spin_runnable_irq`, a drain that
reads pending in memory waiting on a flush or on a thread level whose
stub is idle; the hardware line it had rested on is retired, "Memory
model"), and the wake list's likewise
(scheduler/wakelist_tso_irq.lean: the four theorems,
`drainer_alone` and `spin_awaits_irq`). Owed there: the deadlock
with the window open restated on that machine (an SC run is a run of
it with every store flushed at once; not proved); a bound on the
whole call, which needs
the interrupt's
arrival in the model, and an assertion that an initiator holds no
core lock, which needs a per-CPU count of core locks held, apart
from the preemption depth that the per-CPU disciplines share); the
wake list under the same discipline (2026-11-11,
scheduler/wakelist_irq.lean: with the drain masked a stub never
drains, and a drainer spinning on a PENDING link waits on a linker
that can step or on one stub's straight-line wake, at most
STUB_WAKE_MAX = 14 of its steps); the
thread lifetime theorem is in (2026-11-11, 8b:
threads/thread_life.lean -> thread_life.c, thread_exit and the
reaper's pass, thread_reap, emitted; thread_alloc.c keeps the cache,
thread_free and the reaper's loop). The program is
scheduler/loop.lean's test with the two functions added,
thread_exit's schedule(SCHED_BLOCK) a second inlined copy of
`schedule`, and the scheduler's side is imported, not proved again:
`sim` (model/Sim.lean's forward simulation, all but six of the 271
instructions matched or stuttered by a table) makes every state,
its own words dropped, a state of loop.lean's program, so
loop_step.lean's `inv_reach` holds of it. Proved
(thread_life_thm.lean): at thread_free the zombie's state is BLOCKED
(its final switch-out is published), it is on no run queue, no CPU
runs it, has claimed it or has switched from it unpublished, no wake
of it is in flight, one CPU is there (`recycle_published`), and it is
on neither list (`recycle_unlisted`: freed once); an exited thread is
RUNNING and owned or BLOCKED until then, never RUNNABLE or WAKING
(`zombie_states`). BLOCKED is "on no wake list" by whole_thm.lean's
`listed_waking`. Assumed, as a restriction of the schedules in
xcall_irq.lean's manner (`Allowed`): the thread an arrival names has
not exited unrecycled, and a thread an arrival is aimed at does not
begin its exit before that arrival's compare-and-swap. loop.lean's
arrival is every wake and every creation, so this is "no waker holds
an exited thread", true of each waker by its own module (a sleep
queue, a turnstile, a callout wake only what enrolled; thread_exit's
callers are enrolled nowhere) and a theorem of none of them joined
to this program; "on no turnstile chain" is therefore read, not
proved. threads/thread_life_sim.py checked the invariant on
executions first, and without the discipline recycles a RUNNABLE
thread. What changed in the C: the reaper no longer waits inside its
pass (thread_reap returns when the head is unpublished and its loop
yields and calls again, the list kept in `thread_reaping` under a
flag, so any number of callers are safe), and thread_exit stores "no
lock" in ccb.block_lock before it blocks. The discipline is a
theorem since (2026-11-11, threads/thread_wakers.lean with _step and
_thm), of the same program with a ghost beside it, the wake token: a
thread's one wakeable reference is its own (awake, or exited),
enrolled (on a queue, or a record in the cache) or in one CPU's hand
(taken, the compare-and-swap not yet made). It is enrolled by the
switch that takes a SCHED_BLOCK thread off its CPU in a wait's
`schedule` (thread_exit's own switch enrols nothing), taken by an
arrival's choice, given to the thread or put back by the arrival's
compare-and-swap, and returned to the cache by thread_free. The
wakers' discipline, `WAllowed`, is that an arrival names an enrolled
thread, or one of a set that never calls thread_exit (the stub's
wake of its interrupt thread, which may be doing anything); it says
nothing of exits. `wakers_allowed`: a step it permits is a step
`Allowed` permits, so the lifetime theorems hold of its runs
(`WReach.dreach`, `wakers_recycle_published`). The invariant `W` is
four clauses over thread_life_inv.lean's abstraction (a token is in
c's hand exactly while c's arrival is aimed at the thread; a worker
whose token is not its own has not exited and is BLOCKED or being
published BLOCKED; a thread of the set has not exited; the exit's
mark is a flag), kept by the 193 neutral instructions for nothing
and by the other 78 through four lemmas (`WW.keep`, `take`,
`settle`, `imm_step`); the scheduler's facts
and the lifetime invariant are hypotheses of its step, so the two
invariants are proved in one induction (`WReach.both`). A running
thread holds its own token (`tok_running`), which is both halves of
`Allowed`: the thread at thread_exit's mark is in no hand, and what
is enrolled has not exited. threads/thread_wakers_sim.py checked it
on executions first, and breaks the lifetime discipline in each of
three lax modes (a reference left on its queue, a reference kept
past the wake, a stub's thread that exits). Each waker's own
statement, in the discipline's shape: scheduler/sleepq_wakers.lean
and concurrency/turnstile_wakers.lean (`wake_takes_one`: the thread
in hand at the compare-and-swap is asleep in its wait, BLOCKED, on
no list, in no other hand; a thread on a list is in its own wait),
read off the two modules' invariants with nothing proved again.
threads/INVARIANTS.md lists the eight places a state word is woken;
five are emitted, and three are trusted C (a creation here, a
creation onto another CPU, sleep_ticks' callout), with the glue
sched_wake and sched_stub_wake every wake passes through
(arch/x86_64/INVARIANTS.md, "The wakers"). Found by the enumeration,
NOT MENDED (proc/ and scheduler/sched.c are other rows'): do_clone
makes the child runnable (thread_create_user_frame) and only then
lists it on its group (thread_join_group, under proc_lock taken
after), and thread_leave_group returns silently when the thread is
not listed; a child that exits first is listed after it is a zombie,
or after its record is recycled, and the group's list then names a
record that is not its thread: a later kick_threads or tgkill
writes that record's sq_mark and sigpending and can end another
group's thread's wait with EINTR. No wake of an exited thread comes
of it (the kick wakes only what it finds on a list), so the lifetime
theorem stands; what breaks is "a signal reaches its group's
threads" and thread_alloc's zeroed record. The mend is to list the
thread under proc_lock before it is made runnable (thread_new, the
join, then make_runnable_here) and to panic in thread_leave_group
on a thread not found; proc_start_init has the same order. Owed:
the token against the queues in one program (the sleep queue's
lists and the turnstile's FIFO with thread_exit: today the join is
that each module's theorem has the discipline's shape at its call of
sched_wake); the three trusted wakers emitted (creation with the
cache, sleep_ticks with the callouts); that a thread enrols only at
its switch, per waker ("Blocking across CPUs": the sleep queue's
phase 3 before 4 is in `listed_in_wait`'s clause, the callout's is
prose);
that thread_exit does not return (`keep` and `dosw` through the
exit's copy of schedule; the model halts a thread that returns, so
nothing above rests on it); a `lax` run as a theorem, not only the
simulator's; the x86-TSO form, with the loop's; the cache and
thread_free are emitted since 2026-11-12 (row K1, below; the unit's
turnstile and stack against turnstile_step.lean's `ownership` still
owed);
the rest of the vnode count (files/fscontext_inv.lean, 2026-11-10,
has the contexts' share of it: a vnode's count against the contexts'
words and the references callers hold; that a context's root and
current directory are never NULL is proved there too, never_null and
locked_set, from the callers handing in a vnode. The files' and the
mounts' share is in, 2026-11-11, files/vnode.lean with
vnode_inv.lean, emitted as files/vnode.c in place of vfs.c's
vnode_get, vnode_put, file_get, file_put, file_open_vnode and the
reference moves of vfs_mount, for any number of CPUs with no lock:
vnode_count, a vnode's count is the references kept elsewhere, the
open files' words, the mounts' words and what the CPUs hold;
freed_unnamed, named_live, mount_live; get_live and put_live, every
get is of a live vnode and no count is decremented from zero;
fv_by_stake and teardown_alone, a file's vnode word changes only
under its opener or its closer, alone; mroot_for_good, a mount's word
once set never changes; and all of it under x86-TSO for nothing,
every write being a read-modify-write. The two shares are one theorem
of one program (2026-11-11, files/vcount.lean, vcount_step.lean,
vcount_inv.lean, vcount_c.lean): every CPU runs a round of
vnode.lean's test or of fscontext.lean's, taken from those modules'
own statements, the vnode in its hand passing between them;
`vnode_count_c`, a vnode's count is the filesystems' own references,
the contexts' words, the files' words, the mounts' words and what the
CPUs hold, with no assumption left about the other module;
`freed_unnamed_c`, at zero nothing names it; of the program with the
adaptive lock's real bodies and vnode.c's own vnode_put inlined at
fscontext's calls. It is a composition, not a third step theorem:
each module's invariant is stated of its view of a joined state (a
CPU in the other's round parked at the loop's top; the other's
references added to vnode's `ext`, taken out of the count for
fscontext), a joined step is the module's own step on its view, and
the 608 pcs are covered by four generic cases and eight instruction
shapes (HACKING.md, recipe 14; files/vcount_sim.py checked the views
on a million steps first). What it needed of the two modules is that
their invariants read the count in one equation and nowhere else,
which both did. Found on the way: adaptive_release has locals named
`w` and `m`, as vnode.lean's walk and mounts do, so the lock's real
body cannot be inlined beside vnode.lean's code in the model's one
namespace; the joined program inlines it with the two renamed, and
says so. Owed there: the joined count under x86-TSO (each half has
its own; fscontext.lean's plain stores make the join a port of
fscontext_tso.lean's footprint to the joined program), and the same
join for an open file's count (files/fd.lean's descriptors against
vnode.lean's `fext`), which has the same shape. The path walk is in
the same program, 2026-11-11: vfs.c's step
and walk emitted as vfs_step and vfs_walk, with vfs.c left to read
the path's text and the mount table for them; its references are
among what the CPUs hold in vnode_count, lookup_holds has the
vnode_ops contract's side that is the core's (a lookup is called
holding the directory), walk_result that the walk ends holding
exactly its result or, on an error, nothing. Owed: where the walk
arrives, which needs the path's text and the mount table in the
model. Begun (2026-11-11) from the oracle's side: user/t_file.c asks
both kernels what forty-one forms of path name (which of seven
objects, or which error) and they agree; a name too long under a file
was ENAMETOOLONG in vfs.c's path_component where Linux says ENOTDIR,
mended, though no system call can reach it while a path is at most
255 bytes. What the proof needs, in order: path_begin,
path_component, path_wants_dir and step_kind emitted, with the
path's bytes and the cursor as memory (in, 2026-11-12:
files/path.lean -> path.c; path_run.lean has each one's theorem as
a function run alone: stepKind_run, begin_run, component_run,
wantsDir_run, the answer a pure function of the text, the cursor,
the bytes read inside the string, no caller's local changed; not
yet put in place of the any-answer the walk's model takes); the
directory tree and the mount table as functions of the model (the
tree never changes; a mount's words are written once, and the theorem
is of a walk during which no mount is made, since Linux's own answer
moves with a concurrent mount); naming as a relation over components
with Linux's rules; and the walk's result in that relation. Two
places where the emitted walk is not Linux's on tables this kernel
cannot yet build are to be hypotheses of the theorem, by name, not
changes to the walk (decided 2026-11-12): it crosses into a mount
once where Linux follows a stack of mounts to the top, so the table
is the one built at boot with no mount on another; and its climb out
of a mount does not stop at the caller's root, so the caller's root
is under no mount (there is no chroot). A mount system call or a
chroot would have to re-establish them. In, 2026-11-12:
files/naming.lean has the relation (Names: components, ".", "..",
mounts followed up and down through stacks, the three errors, the
trailing slash), the walk as a function of the text (walkP), the
hypothesis (Boot) and walk_names. The program's side is in too
(2026-11-12, files/walk.lean, walk_j.lean, walk_own.lean,
walk_inv.lean): vfs_walk and vfs_step with the readers' bodies
compute walkP, as an invariant of the walking CPU's own locals over
memory no CPU writes, so it holds among other CPUs as it stands
(walk_arrives; files/alone.lean is the lemma that carries a reader
proved alone into the concurrent program, and is not about files).
Its hypotheses, by name: Boot (a theorem for the table of one root
mount, files/mtab_boot.lean); the mount table a list and each
directory's children a list, which nobody writes (the lookup is the
initramfs's, emitted as files/ifs.lean -> ifs.c and in the walk's
program since 2026-11-12, so the theorem is of Reach with no choice
left and the tree is the inodes in memory); the text a string nobody
writes; each
CPU's walk state its own; want_last not zero. Owed: the walk to the
parent (vfs_lookup_parent, which nothing calls today); the arrival
under x86-TSO; the counts and the arrival of one program; vfs.c's
callers of the walk and vfs_path_in, which are where the text's and
the walk state's hypotheses are discharged. What is left trusted in
files/vfs.c and files/calls.c, in the order a wrong line costs
(F1b's third step, begun as this list, 2026-11-12): first the two
that write kernel memory at a computed offset, vfs_path_of (a path
built from the end of a buffer on the stack) and dir_readdir (records
packed into the caller's chunk), a wrong bound in either being an
overwrite, both sequential and so model/Seq.lean's kind of proof
(in, 2026-11-12: files/pack.lean -> pack.c, dirent_pack and
path_prepend, path_root, path_out, each proved to end with every
index inside its array; the two callers keep the loop over entries
and over parents, with the references);
then mount_covering and mount_rooted_at, which are the walk
theorem's two choices `cv` and `ra` (in, 2026-11-12: files/mtab.lean
-> mtab.c, each answers a function of the table, and
files/mtab_boot.lean's boot_one, the table of one root mount is one
of Boot; their bodies are in the walk's program in place of its two
choices, so the walk's theorem assumes nothing of what they answer,
and walk_arrives_boot is that theorem for this kernel's table; owed:
the table as vfs_mount builds it); then vfs_lookup and vfs_lookup_root, the references
around the walk and its hypotheses; then the two lseeks' arithmetic
(in, 2026-11-12, for a regular file: files/pack.lean's seek_pos,
written without a wrapping sum; a directory's SEEK_CUR through it
too, 2026-11-13);
then calls.c, the calls that hand a kernel buffer's length to a copy
first (getcwd, getdents64, readlink), the descriptor calls after.
Out of the list's order, because the walk's theorem asked for it
(2026-11-12): files/initramfs.c's lookup of a name, emitted
(files/ifs.lean -> ifs.c, ifs_find) and put in the walk's program.
files/initramfs.c's read takes its length from files/pack.lean's
span_len (proved within the file's size); it keeps the archive's
parse at mount and readdir, trusted. files/pipe.c is M2b's; the sleep queues'
theorems for TSO are in, above: the kick's unlocked read of sq_idx
against the waiter's exchange-then-load is two read-modify-writes,
which drain);
the dispatcher's proof extended over the copy primitives' bodies and
the fix-up table (items 10 and 11 prove the checks before the opaque
calls. In, 2026-11-11, the user-access site as a machine,
arch/x86_64/hal/uaccess.lean: the two raw copies instruction for
instruction, REP MOVSB an iteration a step
with a user-half access free to fault at every byte, the trap and
uaccess_fixup's table. For a call with one side inside the user half
and the other a mapped kernel buffer: no panic, every read inside
the source range and every write inside the destination range, no
other byte changed (`copy_safe`); on return rax the count not
copied, the bytes before it moved, AC clear, and 0 with no fault or
not 0 with exactly one landed on a user address at the first byte
not copied (`copy_returns`); within n + COPY_STEPS steps, the fault
never retried (`copy_bounded`). Without the check the same routine
delivers a mapped kernel byte as user data or panics on an address
between the halves (`unchecked_reads_kernel`, `unchecked_panics`).
The table is complete over the list of sites (2026-11-11,
hal/uaccess_table.lean, `image_complete`: its first column is the
pcs of the instructions that address memory through a pointer, entry
for entry, and each landing is the instruction after its site), from
which, of any such image: a step that touches memory through a
pointer is at a listed site (`touch_is_site`), a user-address page
fault at a site continues at its own landing (`Complete.lands`,
the premise of the copy theorems by `Complete.routine`), and nothing
else is ever landed (`Complete.only`, `trap_fatal`, `fault_at_site`).
The sixteen instructions and the two entries are the assembly's by
construction (2026-11-11): hal/uaccess_site.S is printed from the
model's `image` by uaccess_gen.lean, which imports both proofs, and
checked against it on every build as the C is; the routines left
user_entry.S, and the bytes assembled are the ones the hand-written
text gave. Read, not proved: the printer's seven mnemonics, that the
trap is entry.S's and trap.c's, that the linker script gathers the
section whole, and the wrappers' space install. The dispatcher's site theorems are carried through
(2026-11-11, syscall/dispatch_copy.lean, proof-only, importing
dispatch.lean): `sites` is a row for each of its sites (fifty-eight
then, seventy-six now)
with the way its primitive copies and its range from the locals at
the call; `copies_stay` (and `copies_stay_tso`): a CPU at a site
holds that any copy inside the site's range, on the machine above,
never panics, touches user memory only inside the range and below
USER_TOP and the kernel only inside the caller's buffer, ends within
len + COPY_STEPS steps and returns the residue; `read_chunks_stay`
and `write_chunks_stay`: the chunks files/rw.lean's loops copy are
inside the range of read's, readv's, getdents64's, write's and
writev's sites, so those calls are proved from the check to the REP
MOVSB but for the two calls' text. Found on the way: one site,
clock_nanosleep's timespec (pc 457), had its check in the program
and its line in `sites_are_calls'` but no clause in the invariant,
so `sites_checked` said nothing of it; dispatch.lean gained the
clause, its pcs unchanged, and the table's `range_checked` now fails
at any site the invariant is silent on. The bodies above the raw
copies are in (2026-11-11, row S1b). syscall/ucopy.lean emits the
ten that call a copy (copy_in_scratch and copy_out_scratch, the
file layer's two chunk copies, getrandom's chunk, copy_in_word,
copy_out_word, copy_in_str and exec_path, and rt_sigreturn's image),
each asking in one shape, `u` and `len` assigned and then the call
with them, and proves `copies_within`: at each call `[u, u + len)`
is inside the range the body's arguments name and `len` is at most
the kernel buffer the call names, over natural numbers, so a caller
whose range ends at or below USER_TOP has no sum that wraps (the
string copies are the one loop: `src + i` with `i < max`, a byte a
copy, ending at the NUL). syscall/ucopy_sites.lean joins it to the
dispatcher and to the machine: `prim_copy_in` and `prim_copy_out`
(a site, its body at its copy with the site's arguments, the copy's
run), `chunk_copy_in` and `chunk_copy_out` (through files/rw.lean's
loop), and `rows_cover`, which accounts for each of the
sites once. arch/x86_64/hal/sigframe.lean emits the signal frame's
placement and copy (signal_frame_put), the one user address no
system call names: for any 64-bit stack pointer no subtraction
wraps and the range copied is below the pointer, at or below
USER_TOP and inside the buffer (`frame_within`, `frame_layout`;
`frame_copy_out` carries it through the machine); the refusals are
those the trusted comparisons made, so nothing a program can see
changed. The count, of the calls of uaccess_copy_in and
uaccess_copy_out in the kernel (the boot exercise's six probes
aside): twelve, none in trusted C; eleven emitted with a theorem
on the range asked for (ucopy.c's ten, sigframe.c's one) and one
emitted whose range is its caller's by its text (the sleep queue's
read of a futex word). Of the dispatcher's seventy-six sites
(fifty-eight until select, pselect6 and ppoll added eighteen,
2026-11-12, each the dispatcher's own call of an emitted body):
seventy-three are carried from the check to the copy through an
emitted body, fifty-four of them called by the dispatcher's own
text, five through the file layer's emitted loop, and fourteen
behind one trusted line that hands the pointer on unchanged with a
constant bound (vfs_path_in for ten, pack_str for two,
clone_settid, copy_in_fpu, in hal/fpu_image.c); three have their
pointer carried by
trusted C to an emitted copy (sys_futex's word to the sleep queue,
and the two kept pointers, stored in the thread and written at its
exit). user/t_fault.c is the differential test: an unmapped
address, a kernel address and a range across a page with no access
at each kind of body, the futex word, and a handler whose frame
cannot be written. Two cases it found: writev with its vector in
the kernel half was EINVAL here and EFAULT on the reference kernel
(mended 2026-11-12 in the dispatcher: the count's error and the
vector's are told apart, in one instruction so no pc moved, and the
line is compared again); and an execve argument with no NUL before a
page with no access, which looked EFAULT here and accepted there:
the test's, mended 2026-11-12 (S1b's grain 1; a NULL argv or envp,
empty on the reference kernel and EFAULT here, is what it found and
is owed). Still read, not proved: those hand-ons
(syscall/INVARIANTS.md lists each), that a call's text passes `u`
and `len`, the kernel buffers (syscall/ucopy_prims.h), and the
stack pointer the frame is placed below. uaccess_fixup is emitted
(2026-11-12, hal/uaccess_fixup.lean -> uaccess_fixup.c): the walk's
answer is hal/uaccess.lean's `fixup` over the table, for any table
(`walk_is_fixup`), so the model's trap is the C's. The two wrappers
are emitted (2026-11-12, hal/uaccess_wrap.lean -> uaccess_wrap.c):
every raw copy is of the range the wrapper was given, a copy out
makes at most UACCESS_COW_TRIES + 1 of them and asks vm to break the
range's shares only after a residue (`args_kept`,
`raw_calls_bounded`, `fault_in_asked`); the enter, the two leaves
and the fault-in are four short trusted functions of hal/user.c.
The retry is joined to both models (2026-11-12,
hal/uaccess_retry.lean, proof-only, over vm/cow_thm.lean's
`writable_kept`): the copy made after a fault-in is one raw copy of
hal/uaccess.lean's machine and is whole (`retry_whole`), under three
hypotheses read and not proved: the fault-in's 1 means every entry
of the range mapped writable (the model has no return value), the
processor faults a write only where an entry was not writable at
some moment of the copy (the model has no TLB and no bytes, the lock
a specification), and the space's own operations leave the range
alone meanwhile. The trap's path is a model too (2026-11-12,
hal/entry.lean -> entry.S, emitted, the bytes assembled the ones the
hand-written text gave): a page fault in ring 0 whose dispatch writes
a landing to the frame's rip resumes at the landing with every
register, rflags and rsp as at the fault (`fault_lands`), which is
hal/uaccess.lean's `trap`; and an interrupt whose handler leaves the
frame alone resumes the interrupted context exactly (`entry_exit`).
Read there: the processor's delivery, the three callees' contract
(they write the frame or below it and return with rsp where it was),
and that trap.c's intr_dispatch hands a ring-0 page fault to
uaccess_fixup and nothing else writes the frame. Owed here: trap.c's
dispatch emitted, and the hand-ons as call texts of
emitted callers, which is proc's and the file calls' bookkeeping
emitted (rows P2 and F1b); the
process invariants over proc/ (row P2, in flight since 2026-11-11).
proc's bookkeeping is the sections of proc_lock, sequential code
under one lock (HACKING.md, recipe 13), and is modelled function by
function: each body is what a trusted caller in proc.c calls with
proc_lock held, the test takes the lock around it by the adaptive
lock's specification, and that callers hold the lock is assumed, not
proved. In (2026-11-11), proved and emitted: proc/proc_table.lean ->
proc_table.c, the list of every live and zombie group
(proc_table_enter, proc_table_remove, proc_table_find,
proc_table_next_id, which replace proc.c's find_pid, unlink_all, the
pid's assignment and the table's link; 96 instructions, four
sections, each one sequential theorem in proc_table_inv.lean, the
step theorem and the theorems in proc_table_step.lean, for any
number of CPUs from zeroed memory under SC: `table_ok`, with no CPU
inside a section the list has no record twice, its pids are distinct
and between 1 and the counter, its records are exactly the ones
entered and not removed, and no CPU's thread id is a pid of it or
another CPU's; `find_correct`, the lookup returns the record with
the pid or NULL when none has it; `id_fresh`; `remove_dead`, the bad
path is dead; `free_owned` and `free_off_table`, a record is freed
once, allocated and off the table; `run_bounded`, a section is at
most BODY_MAX = 9 + 5 * NPROC of its CPU's steps, five a record a
walk passes; proc_table_sim.py tried the invariant on executions
first. Its test's CPUs remove only the record they entered, which
stands for the tree's discipline until the tree is proved over these
bodies; the allocator is a word per record, taken by a
compare-and-swap outside the lock; under x86-TSO by `drf_tso`,
proc/proc_table_tso.lean, the four words plain stores under the lock
and every other write of the program a locked instruction). In, as a
program with a
simulator and no theorem yet: proc/proc_tree.lean with those bodies in
its calls (proc_tree_enter, proc_tree_thread_in and _out,
proc_tree_exit with the reparenting loop, proc_tree_reap;
proc_tree_sim.py: a group's children list is exactly the groups whose
parent word names it; a parent is on the table, live, and has the
lower pid, so the parent words are a forest; a zombie has no children
and always a parent; while init lives every other group has a
parent; a group's thread count is its threads to come plus its
running threads, and it is live exactly while that is not 0; a
record is freed once, off the table, nobody's parent, child or
group). What executions refuted of the theorems the row was given:
"every live process but init has a parent that is live" is false
once init has exited, when an exiting group's children lose their
parent and the zombies among them are freed at once
(proc/INVARIANTS.md says so in a parenthesis); it is kept in the
form that is true, while init lives. Owed, each a whole piece in this
order: the tree's proof and proc/proc_tree.c, replacing the exit's
loop, unlink_child and the counts (the tree's invariant then gives
the table's test discipline, a group removed by one context only, as
a theorem). Found by row P1 reading proc.c, and MENDED (2026-11-11):
do_clone made its thread runnable (thread_create_user_frame) and only
then took proc_lock to list it in its group, and thread_leave_group
returned silently on a thread not listed; a child that ran to its
exit in between (the parent preempted there, or the child stolen by
another CPU) left the group unlisted and was listed after it, so
kick_threads and tgkill followed the list into a record the reaper
recycles, and for a fork the group itself could be reaped and freed
before the listing wrote it. A user program reaches it with a child
that exits at once, by losing a race no test can force. Now the
thread is made and listed in one section of proc_lock (its exit waits
at the lock), init's likewise, and an unlisted leaver panics. The
group's list of threads is in the tree's model since 2026-11-12
(proc_tree_thread_join and _leave; thread records from a cache, made
runnable and listed in one section, taken up by a CPU by a
compare-and-swap), and "a thread is on its group's list from before
it can first run until its own exit takes it off, once" is a clause
of the invariant its simulator checks: a group's count is the length
of its list plus the creators between their count and their listing.
With proc.c's old order (OLD_ORDER=1) the simulator fails in a few
runs: a thread runnable and on no list. The clause is proved when the
tree is. Two things stand before that. The table's four sequential
theorems are of the table's program by pc, and the tree's program
has proc_table_remove inlined three times at other pcs: proved by pc
again that is three more walks. What is wanted is a section's body
run as a statement, once, wherever it is inlined: a big-step
semantics of the choice-free statements of model/Lang.lean and one
theorem that the compiled instructions at a body's base run to its
result (a new module beside model/Sem.lean, editing neither it nor
Lang.lean), with recipe 13's `Wp` got from it. In (2026-11-12):
model/Run.lean, `evalS` and `evalS_run`, for every statement without
a `choose`, a `fence` or a switch, early returns and
read-modify-writes included, with `Ev`, the result without the fuel,
composed along the statement. Its first use: proc/proc_table_run.lean,
the table's four bodies as statements (`enter_eval`, `nextId_eval`,
`remove_ev`, `find_ev`: the same memory and results as
proc_table_inv.lean's runs by pc, in a fifth of the text, and
straight-line bodies by `rfl`), each shown to sit in the table's
program (`Emb`, by `decide`). The tree's bodies follow
(proc/proc_tree_run.lean, begun: `unlink_ev`, one unlink for any head
word, link word and locals, of which the table's removal, a child's
unlinking and a thread's leaving are instances; join and the counts;
`enter_ev`, `scan_ev` and `reap_ev`, 2026-11-12. Owed there: the
exit's loop, which is stated against the invariant and so comes with
it). The invariant's shape, settled before it is written: `Stable`
reads the words under the lock and three of the test's own, and of a
CPU only a view that its steps outside a section change in two
places. A group's list is exactly the threads `m` with `tgrp[m]` the
group and `trun[m]` not 0 that are in no CPU's hand (a leaver holds
its own record from its unlink to the free; the simulator refuted
"that no leaver has taken off", the record being free and another
thread before the leaver forgets it), so the list clause says nothing
of which CPU a thread is on;
`trun` is written outside the lock by the take-up (1 to 2, which the
clause cannot see) and by the leaver after its release (to 0, of the
thread in its own hand), and inside it by the creator
(the blind write). So a section's `Post` must survive, besides
another CPU's writes to words it does not read, those two changes of
another CPU's view and word: the frame is `Post g V c -> Post g' V' c`
for `(g', V')` reached by such steps, proved once, where the table's
frame had `V` fixed. Written, 2026-11-12: proc/proc_tree_inv.lean,
`Stable` as five parts by the words each reads (`TabOK`, `FamOK`,
`ThrOK`, `RecOK`, `ThandOK`) over a view of seven words (what a CPU
holds that memory does not say: the group it has counted a thread
for, the group record and the thread record in its hand, the thread
it has taken off its list and not yet unmarked, the thread it runs
and that thread's group once read), and `Env`, the eight ways a CPU
outside the sections changes memory and its view together, with
`TreeOK.env`: each keeps the invariant with the same table.
proc/proc_tree_ops.lean, the same day: what each body's memory does
to the invariant (`TreeOK.threadIn`, `.join`, `.leave`, `.enter`,
`.reap`), and the exit's loop as `ExitOK`, what holds between the
exit's first store and its last, kept by each child's visit
(`reparent`, `orphan_live`, `orphan_zombie`) and ended by
`finish_stay` and `finish_go`. Three words a section writes are also
written outside the lock (`used` by the allocator, `trun` and `tgrp`
of a thread record), so a section's run is a function of memory only
while no other CPU writes the cells it will write: model/Run.lean's
`Wp` is a run in which each instruction is allowed by a guard in the
memory it executes in, and `Wp.sim` its frame.
proc/proc_tree_frame.lean is the guard for this program (`GU`: a
group record a section frees is allocated and in no other CPU's hand;
`GT`: a thread record it makes runnable is allocated, unmarked and no
other CPU's in any way) and `frame`: a step of another CPU never
writes a cell whose guard holds and keeps the guard, so a section's
run from one memory is its run from the other, to memories the same
step apart. `BootOK` beside `TreeOK`: one CPU at most is the one the
kernel starts init on, and until it has entered init the id counter
is 0, which is what makes init's entry an entry onto an empty table.
proc/proc_tree_step.lean, begun 2026-11-12: `view`, a CPU's view by
its pc and locals outside the sections; `CpuOK`, its facts about its
own locals there; `Inv` (ids, the lock, `CpuOK`, a CPU inside a
section reaches its release within `BODY_MAX` of its own steps with
`Post` there, and with no CPU inside one `Stable`); and the three
kinds of step that are the same at every pc: `Inv.secStep` (inside a
section, the next instruction of the run or the release at its end:
199 of the program's 376 pcs, by a check of the program's text),
`Inv.out` (outside and staying outside, by one of `Env`'s nine ways,
a section another CPU is in carried across by `frame`) and
`Inv.into` (the jump into a body, with the section's run from
`Stable`). proc/proc_tree_sec.lean, the sections' runs from
`Stable`, each `Wp` from the `_ev` theorem and the op lemma, stated
for any pc the body is inlined at: `join_run` (thread creation, its
two blind writes under `GT`), `threadIn_run`, `enter_run` (by a
thread of the parent, or by the booting CPU with none), `find_run`,
`wait_run` (the scan, and the reap of what it found).
proc/proc_tree_exit.lean: `leave_run`, the leave's section at its
pcs, 212 to 287: the count and the list as one big step, then, for
the last thread, the exit, whose loop (`exit_loop`) is composed one
instruction at a time with `ExitOK` kept by each child's visit, the
table's removal a big step where it is inlined and the free of an
orphaned zombie under `GU`. So every section's run is proved. `Inv`
no longer bounds a run: the leave walks its group's thread list,
whose length the invariant does not bound (thread ids in range is a
clause it lacks; `run_bounded` for the tree waits on it). Owed, in
this order: its x86-TSO form; proc_tree_gen.lean and proc_tree.c).
proc/proc_tree_thm.lean, 2026-11-12: the step theorem. The 177 pcs
outside the sections in eleven windows, a pc at a time, each an
`Inv.out` with its `Env` case; the nine jumps into a body are
`Inv.into` with the section's run; `inv_init`, `inv_reach`. The
theorems, of every state reached from zeroed memory by any number of
CPUs: `tree_ok` (with no CPU inside a section, `Stable`),
`pids_unique`, `parentage` (a parent on the table, live, of the lower
pid; a zombie with a parent; a children's list exactly the records
naming the parent), `group_threads` (the list, the count, live while
the count is not 0), `hand_exclusive` (a record in hand allocated,
off the table and no other CPU's: reaped once, freed once),
`lock_exclusive`, `run_ends` (a CPU inside a section reaches its
release alone), `run_bounded` (in at most `BODY_MAX` of its own
steps; grain p2). proc/proc_tree_tso.lean, the same day: `drf_tso` on
the program, the nine sections as the pc set and the twelve words
under the lock as the protected ones, the discipline checked on the
program's text (every other shared write is a locked instruction), so
each theorem holds of every x86-TSO-reachable state's drained view
and a CPU outside every section has nothing buffered. Assumed: the
callers hold
proc_lock around each function; the kernel starts init once, on CPU
0, before any thread exists; a thread leaves only its own group.
The tree's
functions emitted (grain p5, 2026-11-12): proc/proc_tree_gen.lean
prints six of them (`proc_tree_enter`, `proc_tree_thread_in`,
`_join`, `_leave`, `_out`, `proc_tree_reap`) into proc/proc_tree.c,
which proc.c calls; the exit, its orphaned-group call a primitive,
the seventh (grain p6).
P2's row (the process invariants), Owed, in order (grains; each is
one session's; p1, p2, p3 and p4 can run side by side; p5 follows
p2; p6 follows p5; p7 and p8 are each alone and the larger model's):
(p1, smaller model, by imitation; alone; done, 2026-11-12, 88fb5b5) A recipe paragraph and a
recount. HACKING.md, after recipe 13: one paragraph, "a section that
writes a word another CPU writes outside the lock", naming
model/Run.lean's `Wp`, `Wp.sim` and `Ev.wp`, and
proc/proc_tree_frame.lean (`GU`, `GT`, `Env.gu`, `Env.gt`, `frame`)
as the worked example, with the two traps met: a structure instance
continued on a second line must start its fields at or right of the
first field's column, and a `by simp` argument given to an `Ev.ite_*`
before its implicit condition is known leaves metavariables (state
the condition as a `have` first). Then count the trusted lines left
in proc/ (`wc -l` of proc.c, sys.c, signal*.c, exec.c less the
generated files) and put the number in proc/INVARIANTS.md's opening
paragraph. No Lean changes. Check: `make -C proc check`.
(p2, smaller model, by imitation; alone; done, 2026-11-12, 5e91efd) Thread ids in range, so a
section's run is bounded again. proc/proc_tree_inv.lean: `ThandOK`
gains `rng : ∀ m, g "trun" m ≠ 0 → m ≤ NTHR` (move `NTHR`'s use, it
is proc_tree.lean's); every construction of `ThandOK` gains the
component (`TreeOK.init`, `ThandOK.congr`, the five direct cases of
`TreeOK.env`, `TreeOK.regrp`, and in proc_tree_ops.lean
`TreeOK.join`, which needs a new hypothesis `tj ≤ NTHR`, and
`TreeOK.leave`); `take` keeps it because the mark was not 0.
proc/proc_tree_step.lean: `CpuOK` gains `l "nth" ≤ NTHR` over the
ranges where it has `l "nth" ≠ 0` (the `choose` is below 4 and one is
added, as `np`'s clause is), and `join_run` passes it. Then
`TreeOK.leave` can give `A.length ≤ NTHR` (the list has no thread
twice and each is between 1 and NTHR:
`VM.KvaRegion.nodup_length_le`, as `table_len` in proc_tree_sec.lean
uses it), `exit_loop` and `leave_run` in proc_tree_exit.lean return
`m ≤ BODY_MAX` (count the instructions as `wait_run` does; raise
`BODY_MAX`'s formula if the count asks), `Inv.run` gets its
`m ≤ BODY_MAX ∧` back (proc_tree_step.lean; the three generic steps
and proc_tree_thm.lean's `Exists.imp (fun m hm => hm.2)` lines
follow), and proc_tree_thm.lean gains `run_bounded` as
proc_table_step.lean has it. Check: `lake build proc.proc_tree_tso`
with no sorry and the `#guard_msgs` axiom lines unchanged; strike
"Not yet: a bound" here.
(p3, smaller model, by imitation; alone; done, 2026-11-12, 407aeb0) The tree's simulator checks
the proof's own views. proc/proc_tree_sim.py keeps a shadow
(`sh`: left, owes, hand, thand, adopt); proc_tree_step.lean's `view`
is the same thing by pc and locals. Add a function that computes
`view` from a CPU's pc and locals exactly as the Lean definition
does (seven numeric fields and `boot`), and at each stable state
assert it against the shadow where both speak (owes, hand, and thand
with the leaver's own thread counted as `tdead` while its mark is 2).
Check: the script ends `ok` on the default 200 runs; if a clause
fails, the Lean `view` is the suspect and the grain stops with the
trace here.
(p4, smaller model, by reading; alone; done, 2026-11-12, beb67b9) What of sys.c and signal*.c is
still P2's. Since this row was written S1b emitted the signal frame's
placement and copy (arch/x86_64/hal/sigframe.lean) and P1 has signal
delivery (proc/signal*, sigmask, sigtake). Read sys.c and signal.c
against proc/INVARIANTS.md and list here, as further grains in this
form, each function that still writes a word under proc_lock and is
not emitted, with the module to imitate (proc/sigmask.lean for a
word read and written whole; proc/proc_table.lean for a list). No
code changes. Check: every function named exists (`grep -n`).
Read (2026-11-12): two, both in signal.c, grains p9 and p10 below.
sys.c holds proc_lock twice and writes nothing under it itself:
sys_rt_sigaction's one write is the emitted sig_action_swap
(proc/sigtake.c), and sys_getppid only reads p->parent. In signal.c,
take_one's one write under the lock is the emitted sig_take, and
proc_signal_ignored (its caller holds the lock) only reads. What is
left: make_fatal (signal.c:110) and proc_fault_signal (signal.c:235).
Its other functions take no proc_lock; the proc.c functions they call
(proc_stop_group, proc_park_stopped, proc_wake) are proc.c's and
outside this list.
(p5, smaller model, by imitation; done, 2026-11-12, 42ead90; follows p2 only to avoid two
sessions in proc_tree_step.lean) The emitted functions landed, if
the commit that added proc/proc_tree_gen.lean did not also land
proc/proc_tree.c. `lake build proc_tree_gen` and
`.lake/build/bin/proc_tree_gen > proc/proc_tree.c`. Write
proc/proc_tree.h (the six prototypes the generated file declares,
each with a comment as proc/proc_table.h has) and
proc/proc_tree_prims.h (imitate proc_table_prims.h: `extern struct
proc *init_proc;` and two noreturn inline panics,
`proc_tree_bad_child(p, z)` and `proc_tree_bad_thread(p, tj)`, with
proc.c's old messages). proc/Makefile and Makefile: a `proc_tree.o`
beside every `proc_table.o`, a generate rule and a `check` line as
the table's. proc/proc.c: `init_proc` loses `static`; delete
`thread_join_group`, `thread_leave_group` and `unlink_child`;
proc_new drops its `p->state = PROC_LIVE; p->nthreads = 1;` and
replaces `proc_table_enter(p)` through `init_proc = p` by
`proc_tree_enter(p, parent)`, keeping the three pgid, sid, ctty
lines under `if (parent != NULL)`; do_clone's `p->nthreads++; id =
proc_table_next_id();` becomes `id = proc_tree_thread_in(p);`; the
two `thread_join_group` calls become `proc_tree_thread_join`; the
exit's `bool last = --p->nthreads == 0; thread_leave_group(p, t);`
becomes `bool last = proc_tree_thread_out(p) == 0;
proc_tree_thread_leave(p, t);`; wait4's `unlink_child(p, z);
proc_table_remove(z);` becomes `proc_tree_reap(p, z);`. Add the
trusted entry to arch/x86_64/INVARIANTS.md after
proc/proc_table_prims.h's (what proc.c is taken to do: the lock
held; the entered group fresh and zeroed, its parent the caller's
live group or NULL for the one the kernel starts; a thread listed by
its creator in the section that makes it runnable and unlisted by
itself once; the reaped group a zombie child the same section's scan
found). Check: `make` with no warning and every "matches" line, the
boot test, the differential test.
Landed (2026-11-12): the whole gate and the differential test pass
(every program's lines agree). Two notes. proc_tree_prims.h also
holds INIT_PID (the generated code names it; proc.c's #define went
there). The bad paths are not proved dead of the tree's model, which
has them as no-ops, so the prims' comment says that rather than
"dead". Owed: proc/INVARIANTS.md's sentence "No C is emitted from the
tree's model yet" is now stale (outside this grain's files).
(p6, smaller model with care, or the larger; follows p5; done, 2026-11-12, 3a05dc6) The exit's
loop emitted. proc.c calls `kill_orphaned_locked(c, p, NULL)` for
each child inside the loop, which proc_tree.lean's `exitS` does not
have. Add `.prim "proc_tree_orphaned"` after the store of
`kids[ip]` in `exitS`'s reparenting branch; regenerate `prog_eq` and
proc_tree_at.lean; every pc after 241 moves by one, so shift the
ranges in proc_tree_step.lean (`secPc`, `relPc`, `holds`, `lOn`,
`meOn`, `selfOn`, `view`, `CpuOK`), the pcs in proc_tree_exit.lean
(a `wp_prim` step after `at_241`, as `wp_jmp`) and the windows and
`Emb` lines of proc_tree_thm.lean; the simulator finds its pcs from
the text and needs no change. Then `proc_tree_exit(p)` (body
`exitS`, returns `parent`) joins proc_tree_gen.lean, with
`proc_tree_free(c)` a prim for `proc_free(c)` and the new prim for
the orphaned-group call, and proc.c's loop goes. The larger model's
if the shift does not go through mechanically. Check: the whole
gate, and proc/proc_tree_sim.py `ok`.
Landed (2026-11-12): the shift went through by script and the whole
gate and the differential test pass (every program's lines agree);
the simulator ends `ok`. Three notes. The simulator did need a
change: p3's `view` names six pcs (shifted), and it took every prim
for a bad path (now the `_bad_` ones only). proc.c's exit now clears
init_proc and takes a parentless group off the table before its own
orphaned-group check, SIGCHLD and hangup rather than after; none of
the three reads either (the check and SIGCHLD return at once with no
parent, the hangup's signals skip a zombie). proc_tree_orphaned and
proc_tree_free are proc.c's, declared in proc/proc_tree_prims.h, in
arch/x86_64/INVARIANTS.md's entry.
(p7, the larger model's: an invariant to design) The address space's
reference: one per group, released once, by the last thread's exit
after the section (`space_put(S)` with `p->space` cleared under the
lock). Model and simulator first (the words `space`, a count per
space; the program: fork with and without CLONE_VM, exec's switch,
the exit), then the proof by the tree's method. vm/space.lean is not
to be edited; say what is assumed of it.
(p8, the larger model's: an invariant to design) No lost wakeup on
the wait channel: a waiter reads `wake_seq` under proc_lock when it
tests and blocks only if the word is unchanged
(proc.c, chan_block and chan_wake). threads/thread_wakers* and the
sleep queue's proofs are the modules to build on; the model and its
simulator come first. After it: the process groups' words (pgid,
sid, ctty), which p6's prim then reads.
(p9, smaller model, by imitation; alone; from p4; done, 2026-11-12, dc0c83e) The group's fatal
signal, emitted. signal.c's make_fatal writes `p->pending` under
proc_lock, the first fatal signal kept (`if (p->pending == 0)
p->pending = sig;`), and leaving() reads it outside the lock with an
acquire load. It is one word read and written whole: imitate
proc/sigmask.lean in a new proc/sigfatal.lean (with _gen and _sim.py)
emitting `sig_fatal_set(p, sig)`. Prove that a word that is not 0
never changes again, and that the value it gets is the sig of the
call that found it 0, which is 1 to NSIG. make_fatal then keeps
the lock, calls sig_fatal_set and keeps the proc_wake after the
release. proc.c makes the same write in proc_fault_exit and in
post_signal (`target->pending`); those are proc.c's and called there
only if P2's tree row agrees. Say in the module's docstring that
the read outside the lock is model/DRF.lean's open case, as for
sigmask. Check: the whole gate with the differential test.
Landed (2026-11-12): the whole gate and the differential test pass
(every program's lines agree), and again after the rebase over G3
(make NOCHECK=1, boot, differential). What G1 and G2 had done of it:
nothing; they emitted the pending bits and the senders' slots
(`sigpending`, `sigfrom`), not this word. Three notes. The emitted
function also tests that sig is 1 to NSIG, so the proof asks nothing
of the caller, as sigmask_clean asks nothing of a set. sig_fatal_put
is a release store, which leaving()'s acquire load pairs with (the
old line was a plain store). The model's frame fact is the module's
own (`step_noPf`) rather than model/SeqRegion.lean's `step_writesD`,
to keep the import set sigtake's. Owed: proc.c's three writes
(proc_fault_exit, post_signal, kill_thread) as calls of it, which
proc/INVARIANTS.md now lists as read, not proved.
(p10, smaller model with care, or the larger; alone; from p4; done as P1's G3, c4e7c47) A
fault's action, inside sigtake's proof. proc_fault_signal
(signal.c:235) reads `p->sig[sig - 1]` under proc_lock and, when the
handler is an address, the signal is not blocked and SA_RESETHAND is
set, stores SIG_DFL in the handler: a handler write that sigtake's
program does not have. So `writes_locked` and `action_put`
(proc/sigtake_step.lean) do not cover it, and proc/INVARIANTS.md's
"Read, not proved" list for sigtake does not name it either. Imitate
sig_take's tail in proc/sigtake.lean (`sig_handler`,
`sig_resethand`, `sig_handler_reset`, the prims proc/sigtake_prims.h
already has): a function `sig_fault_action(t, p, sig, out)` that
returns whether the handler is entered. In the test it is a seventh
`op` under the lock (the choose of `op` goes from 6 to 7), for any
signal but SIGKILL and SIGSTOP. The faults are SIGSEGV, SIGBUS,
SIGFPE and SIGILL (arch/x86_64/hal/user.c). Each pc after the new
branch moves, so shift sigtake_step.lean's ranges as p6 shifts the
tree's, and add the choice to proc/sigtake_sim.py. proc_fault_signal
then calls it between its acquire and its release. Check: the whole
gate with the differential test, and the simulator `ok`.
model/Seq.lean and model/Run.lean stay side by side; their
unification is a grain of its own, the coordinator's to place. The terminal's row
landed model/Seq.lean the same day, the same idea as a logic of
triples for statements with neither; the two want to be one module.
Side by side for now (the coordinating session, 2026-11-12): neither
row stops to unify while its proofs are in flight; the unification
(`ret` and the read-modify-writes entering Seq.lean's `Exec`, Run.lean's
evaluator an instance of it or the other way round) is a grain of its
own once each row has landed a proof over its module, and a lemma both
need goes in a third small module both import. And the exit frees an
orphaned zombie inside the section (proc.c's proc_free under
proc_lock, the model's exchange of `used`), a write under the lock to
a word other CPUs write outside it, which recipe 13's frame does not
allow as it stands: either the freed records are handed back to the
caller and freed after the release, which is a change to proc.c's
order worth making for the slab's sake too, or the frame is widened
to a blind write of a word no section reads. Decided for the second
(2026-11-12): thread creation under proc_lock is such a write too
(the model's `trun`, the scheduler's words in the C), so the frame
has to carry blind writes anyway, and proc.c keeps its order; the group's one reference to its space (taken for
proc_new, dropped by the last thread out and by exec; clone reads
p->space with no lock, as a thread of the group); the wait channel's
no lost wakeup (wake_seq counted under the sleep-queue lock, on
scheduler/sleepq_inv.lean's theorems: a permit protocol like the
handoff's); the process-group, session and terminal words; proc/sys.c's
and proc/signal.c's bookkeeping, the signal frame's placement check
among it; and the x86-TSO forms of each (plain stores under a lock:
model/DRF.lean, as the table's); progress properties
for the locks (in for the chain locks and the adaptive lock, above;
the run queue locks' is 7e's; the other core lock classes' sections
are trusted C); what brings a CPU to schedule, and the root liveness
guarantee (row B2). Step 1 is in (2026-11-11, scheduler/loop_irq.lean
over model/Pace.lean). DECIDED there: the tick is not a second agent
per CPU, as recipe 12 has the cross-call's stub, but a discipline on a
choice. The stub's work on the modelled state is already the thread
level's (a stub's wake is one of whole.lean's arrivals), and what the
tick writes, need-resched and the slice, no proof reads; what it does
to the program is end the CPU's stay in its thread's work, the choice
`more` at pcs 21 and 64. So `tick TS` is a clock per CPU and that
choice forced to 0 once the clock has reached TS. DECIDED too: the
clock counts the steps of the CPU waited on (`Aw`), as the bounds do,
and may run faster. A clock in the CPU's own steps is the first thing
to write and is wrong for an additive bound: it does not advance
while the CPU spins behind a lock's holder, so each of the arrivals a
slice holds would add its lock's wait and the bound would be the slice
times the wait; counted in awaited steps a period is still at most a
fixed number of them, since at any instant a CPU waits on one CPU.
Proved on the schedules the discipline allows: `enter_bounded` (from
any state CPU d is at its drain's exchange within ENTER_MAX n TS =
SCHED_MAX n + TS + WORK n + 1 awaited steps), `work_bounded` (TS +
WORK n + 1 from outside schedule; WORK n = 43 + 49 * n, one arrival
with its lock), `enter_fair` (F times that in all steps), and
`lax_runs_on` (on one CPU the schedule that always chooses 1 is never
at the drain, every step awaited). The ranking outside schedule is
what the clock has left plus a whole arrival, then, the clock run
out, the steps left with no new arrival begun and whole_live's
`lockPart` for the lock; in schedule, whole_live's `mu` plus the
slice and the work to come, which needed `mu` bounded by its entry
value in every reachable state (`mu_le`) and whole_live's `Waits`
stated of any goal (`waits_of`, the one edit outside the row's
files). Found on the way: scheduler/INVARIANTS.md wrote T, the tick's
period, for the timeslice, and sched_tick sets need-resched at the
SLICE_TICKS-th tick, so every bound there with T in it was short by
that factor; the timeslice is now TS = SLICE_TICKS * T. And found by
the simulator, for step 2: an idle CPU whose smp_online() reads 0
makes one round of its pick, the pinned queue's, and never looks at
its own stealable queue (`choose "nc" 5` allows it; the C's count is
at least 1), so the root guarantee needs that as a second clause of
its discipline. Read, not proved: that the kernel's schedules are the
discipline's (scheduler/INVARIANTS.md, "The tick brings a CPU to the
scheduler"). Step 2 is in (2026-11-11, scheduler/root_live.lean), and
its statement is not INVARIANTS.md's as it stood. DECIDED there: the
guarantee is of a queue and its own CPU. "Some CPU is running a
thread that was runnable" names neither a CPU nor an instant, and
read loosely is true of any CPU running any thread; what a bound can
be proved of is `Starved d q`, queue q of CPU d has a head that is not
0 and d is not past its pick's compare-and-swap with a thread in
hand. `claim_bounded`: while that holds the CPUs d waits on take at
most LIVE_MAX n TS = 2 * SCHED_MAX n + TS + WORK n + 1 steps;
`claim_from_work`: TS + WORK n + 1 + SCHED_MAX n from outside
schedule, which is the old text's bound with the model's values;
`claim_in_pass`, `claim_fair`; `claimed_running`: the thread claimed
is RUNNING; `pick_best`: at its pop the pick holds the head of a FIFO
of its queue with every better level empty (runqueue.lean's
take_is_best, of this program at last). The second SCHED_MAX is the
pass a CPU may be finishing, having claimed one thread with another
still queued; it is budgeted whole where a pass past its claim has at
most B146 n left, and the tighter constant is owed. Three invariants
were needed beside 7b's: the rounds' locals (`MeOK`, `PickOK`: two
rounds at least, the pinned queue's index then the CPU's own), and
`ScanOK`, the levels a scan has read as empty are empty while it holds
the lock, which is the queue invariant's mutual exclusion and a table
of who writes a head (`qhead_frame`); 7b's `QC` said what the scan
found and not what it passed over. With them a pass with the queue's
round ahead keeps it ahead until it claims (`will_step`), and the
ranking is whole_live's in such a pass and loop_irq's way round to the
next one elsewhere. The discipline gained its second clause, an online
count of at least 1. Step 3, in part (2026-11-11,
scheduler/root_fair.lean): starvation freedom among peers. The queue
invariant kept a witness and said what a step does to membership
(`Qrel`); the order was nowhere. `fifo_step` has it: the pick's pop of
FIFO i takes its head, every other step leaves i or adds at its tail,
read off the next state's chains (`JQ.unique`) against the lists
fifo.lean's store lemmas build, with no change to 7b's step theorem;
`leaves_by_pop`, a thread leaves a FIFO only by the pop that takes it.
`peers_bounded`: a thread on FIFO lvl of one of CPU d's queues with p
threads ahead, while `Peers` holds (the queue's better levels empty
and, for the stealable queue, the pinned queue empty), is there for at
most (p + 2) * (LIVE_MAX n TS + 1) awaited steps; `peers_fair`. Among
peers the queue's round pops the thread's own FIFO (`peers_pop`, from
`ScanOK`), and the ranking is a product, the threads ahead times a
round plus the root guarantee's ranking, the pop counted at the claim
where that ranking starts over (`popFlag`). scheduler/INVARIANTS.md's
text is reworded: it had N * T + INTR_OFF_MAX + CORE_MAX + S, the
windows and the pass once where they recur at every slice. OPEN, for
the owner: "Fairness", no thread's lag exceeds TS. As written it is
false of round-robin with voluntary yields (a peer that yields at once
every time gets almost nothing while it stays runnable, and its lag
grows without bound), and it does not follow from `tick TS`, which
bounds a slice from above only (the clock may run fast). A proof
needs three things the model lacks: a lower bound in the discipline
(the choice not forced before the clock reaches TS less a period, T
being how far a slice's first tick can come early), a ledger of the
steps each thread is given between a switch to it and its next
schedule, and the guarantee restricted to threads that use their
slices. The options: (a) restrict the text to peers that do not
yield and prove it with that ledger and the two-sided discipline; (b)
replace it by what is proved, the bound per round above, from which
the long-run share follows for threads that use their slices; (c)
leave it as an unproved aim. Recommended: (a), as a row of its own
after lending lands, since time at a lent priority is to count as the
lender's own. Owed besides: the tighter constant;
the clause's bite as a theorem (an idle CPU reading 0 never serves
its own queue: the simulator's --nc0 has the schedule); the tick's own
machine (the latch, the slice's count, the mask) as a monitor that
refines `tick TS`, which would turn the first of the readings into a
theorem. The reschedule interrupt is in too (2026-11-11,
scheduler/loop_ipi.lean): a second discipline, `resched IPI`, a clock
per CPU that a push onto its wake list starts (the exchange at pc 61)
and its own drain's exchange stops, forcing the same choice once it
has reached IPI; `listed_sent`, a CPU whose wake list is not empty has
its clock running; `wake_enter_bounded` and `listed_enter_bounded`,
such a CPU is at its drain's exchange within SCHED_MAX n + IPI + WORK
n + 1 awaited steps; `wake_enter_fair`. For it loop_irq's ranking was
restated of any clock (`EMeas`, `emeas_step`, `emeas_any`), the tick's
theorems unchanged. With 7e's `drain_takes`, `drain_bounded` and
`drained` and step 2's `claim_in_pass` that is the wakeup latency
guarantee in three stretches; owed there: the three as one statement,
which wants the two disciplines as one (a product of monitors in
model/Pace.lean).

The requeue beside the loop (a row of its own, recorded 2026-11-12 by
row B2 at the coordinating session's word; not started). No program
has the scheduler loop and sched_requeue together: the whole2 family
proves the loop with no requeue beside it, and runqueue2's test proves
the requeue beside the queue's bodies with no loop around them. The
lending guarantee needs both at once, as a theorem and not by the
argument from the queue's lock: with a requeue running beside the
loop, the loop's theorems (whole2_thm's twelve, the bounds, the root
guarantee) stand, and the new words say what runqueue2_inv.lean says
they do. What it takes: (1) whole2_d, the new words' clauses (mirror,
memOf, ofMem, with their excuses) over whole2's pcs, using runqueue2's
store lemmas, which B1b is asked to state over a store and a witness
with the excuses as predicates, as scheduler/fifo.lean's are; (2) one
program with the loop and the requeue, the requeue an event of the
test as an arrival is, and the family's invariants and simulation over
it: a requeue moves a RUNNABLE thread between two FIFOs of one queue,
which loop.lean's abstract queue (a membership word per thread) does
not see, so it should be a stutter of the simulation; if the abstract
contract would have to change, that is an edit to scheduler/loop.lean
and the coordinating session's call; (3) the bounds again, a lock
section now also the requeue's. Owed after the walk and the lending
calls land. Of the same kind as M1's "sleep queue's wait under the
loop".

The terminal's line discipline (row F3b, 2026-11-11). In:
devices/tty/ldisc.lean is the program and `Spec`, a pure function on
lists (a terminal's input is the queued bytes, how many of the last
are the line being edited, and the completed lines' lengths);
ldisc.c is emitted from it, and tty.c, trusted, keeps the lock, the
sleep, the wake, the signals' sending, VTIME's clock, the output and
the ioctls' copies. Proved, of each emitted function run alone from
a well-formed terminal (`input_tr`, `take_tr`, `flush_tr`,
`mode_tr`, `readable_tr`; devices/INVARIANTS.md): it ends with
memory holding exactly the specification's state, well formed, and
the specification's results (the wake, the signal, the echo's
tokens in order, the bytes in the reader's buffer); every index is
inside its array and no count wraps; a byte costs at most INPUT_MAX
= 22 * TTY_INPUT + 136 instructions and a read TAKE_MAX = 5 *
TTY_INPUT + 72. The form is new: model/Seq.lean, triples on the
structured statement with the bounds check in the run, and
`Exec.flat`, that such a run is the flat program's own steps
(HACKING.md, recipe 15); no pc is named in the proofs. Before the
proofs the program ran beside the specification
(devices/tty/ldisc_sim.lean, every event counted), and the emitted C
beside the trusted C it replaces on three million random operations
on the host, state, echo and results equal at every one. What the
brief's theorems became. Safety of the buffers and the canonical
function: as asked, with echo. Raw mode: the four cases of VMIN and
VTIME are `Spec.take`'s, given `expired`; that `expired` is VTIME
having run out on the callout's clock is tty.c's `vtime_left`,
trusted, not yet a named assumption on the callout. Signals: that
the interrupt, quit and suspend characters yield SIGINT, SIGQUIT and
SIGTSTP exactly under ISIG, flushing unless NOFLSH, is proved
(`Spec.disc`, `isSig`); that the signal is then sent to the
foreground group, and the job-control checks on read and write, are
tty.c's calls into proc, trusted. The lock is in (2026-11-12,
devices/tty/ldisc_lock.lean, proof only, with model/SeqRegion.lean):
n CPUs each choosing one of the five and its arguments, taking the
terminal's lock by the adaptive lock's specification
(concurrency/adaptive_spec.lean), doing it and releasing. `mutex`:
one holder; `free_good`: the terminal is well formed whenever the
lock is free; `section_run`: a holder, alone, reaches the release
within SECT + 2 = INPUT_MAX + 10 instructions, in bounds, with the
terminal well formed, which is class tty's section bound in model
steps; `others_keep` and `holder_step`: no other CPU's step changes
a word the section reads, and the holder's step is its run's first,
so the run alone is what happens. The section is a closed region
(a check on the program's text), and only the dozen pcs outside it
are argued one by one. In since (2026-11-12, the row's second
session). Each function's own post-state through the interleaving:
`Lock.section_spec`, of a CPU that has just taken the lock in a
reachable state s: the terminal is well formed in s; the CPU's run
alone from s reaches the release within the bound leaving
`SectPost`, which is `InPost`, `TakePost` or the three `Mem`s by what
was chosen, of the terminal as it is in s; and in every state reached
from s, whatever the other CPUs did, the CPU is where some number of
that run's steps put it with the terminal's words what they made
them, or it left through the run's last state (model/SeqRegion.lean,
`follows`, generic: a run in a closed region is what happens). The
lock's real bodies: devices/tty/ldisc_real.lean, `progC`, 446
instructions, stutter-refines the program above (`sim_ok`), which
carries `mutex` and `free_good`; the run's theorems do not come
through a projection and are proved of `progC`'s own instructions,
the section being the same statement at another place and closed
against every word the real bodies write (`section_run`,
`section_spec`, as above). The copy loop's local `b` was one of the
real acquire's private names and is `ch` (ldisc.c's text changed in
five lines and nothing else did). x86-TSO: devices/tty/ldisc_tso.lean,
`ldisc_tso`, by `drf_tso` (one lock, so not the footprint form): the
drained view of every TSO-reachable state of `progC` is SC-reachable,
a CPU outside the section has nothing buffered (`buffers_tso`), and
`mutex_tso`, `free_good_tso`, `enter_good_tso`, `section_run_tso`.
Not said under TSO: `section_spec`'s second half between two TSO
states (each view is SC-reachable from the start; that a later view
is SC-reachable from an earlier one is DRF.lean's induction and not
its statement). For new settings `SectPost` says the state is
`Spec.mode`'s between the settings that were and whatever the
twenty-one words now hold, not that they hold the caller's (the
copy is tty.c's). No lost wakeup, in (2026-11-12): on the
specification first, devices/tty/ldisc_ready.lean: `Spec.ready t s
n`, a read of n is answered now; a byte that reports no wake, another
reader's read and a flush each leave a read that was not ready not
ready (`input_keeps`, `take_keeps`, `flush_keeps`), a read that was
not answered is not ready in the state it leaves (`take_unready`),
and what poll calls readable any read takes (`readable_ready`). For
new settings no such statement holds, and the attempt found a bug:
`mode_wakes`, raw with VMIN 1 and nothing queued, a read waiting,
VMIN set to 0, the read now answers 0; tty.c woke readers after
TCSETS only when the queue was not empty, so that reader slept until
the next byte. The reference kernel wakes on every change of
settings and so does tty.c now. DECISION FOR THE OWNER, not
blocking: on the reference kernel that woken reader sleeps again,
because n_tty_read takes VMIN and VTIME once, when the call begins;
here a waiting read is answered by the settings in force each time
it looks (devices/INVARIANTS.md, "Settings take effect at once",
which is `Spec.take`'s reading and predates this row), so after the
mend it returns 0 where Linux goes on waiting for a byte, and before
the mend it agreed with Linux in that one case by not being woken,
against its own guarantee. Options: keep (recommended: one rule,
already the stated guarantee, and the wake is right under either);
or a read keeps the VMIN and VTIME of its call, which is two more
arguments to tty_ldisc_take, `Spec.take` over them, and
`Spec.ready` with them, the proofs' shape unchanged. No differential
test reaches it: it takes a second thread changing the settings
under a blocked read. RULED by the coordinating session in the
owner's absence, 2026-11-12 (Status, "Two more, the same way"): the
second option, as the reference kernel. Done the same day:
tty_ldisc_take takes `vmin` and `vtime` and reads neither from the
terminal; tty_read hands it the two of its first look under the
lock, and `vtime_left` goes by them too (tty.c, trusted); `Spec.take`
is as it was, read at `Tio.read t vmin vtime`, the terminal's
settings with the call's two. devices/tty/ldisc_latch.lean,
`take_latched`: the function is that, for any two arguments, the
terminal's settings untouched; by ldisc_take.lean's theorem, which
is of arguments that are the terminal's own, and
model/SeqRegion.lean's `Exec.off`: the function names no word of
`cc`, so it runs the same in the memory that differs in VMIN and
VTIME alone. Carried through: `SectPost`'s read is `TakePostL`
(ldisc_lock.lean, the reader's two being any values), the readiness
lemmas are of a reader's own settings beside the terminal's
(ldisc_ready.lean; `mode_wakes` is now ICANON's case), and
`no_lost_wakeup` is of a reader keyed by its count and its two
(ldisc_wait.lean). syscall/ABI.md says no differential test reaches
it and why. Then the protocol,
devices/tty/ldisc_wait.lean: ldisc_lock.lean's program with what
tty.c does after the call (the read's result and the sequence word
read under the lock, the release, then the wait on the word or its
count); `no_lost_wakeup`: with no CPU inside the discipline, a reader
that was not answered, from its reading of the word to the end of its
wait, while the terminal holds what a read of its size is answered
with, finds the word moved or has a wake on its way (a CPU between
the end of a section that reported one and its count);
`no_lost_wakeup_held`, the same of the state a holder's run ends in.
The sleep queue is its specification to a client, ASSUMED and stated
there by name: the wait returns once the word differs from the value
given, or earlier for any reason; the wake is the word's count in
one step with the waking. That scheduler/sleepq.lean's program
refines that is owed in scheduler/, for the pipe and the poll queue
as much as for the terminal. The simulator is ldisc_wait_sim.lean
(sleeps and wakes counted, the statement checked). VTIME is the
wait's own timeout, the specification's "earlier for any reason":
what it rests on in time/callout_thm.lean is `fn_due` (not early) and
`cancel_sync` (none outlives its wait); that a due timer fires is
time/'s owed bound on lateness, and tty.c's `vtime_left` is trusted.
The interrupt side (the brief's step 3) is devices/INVARIANTS.md,
"The interrupt side": the serial and keyboard threads are takers of
the lock like any other and so CPUs of the programs proved; a stub
touches no word of the terminal's. FOUND there, by reading what an
interrupt may find, and MENDED 2026-11-12 by option (a) below
(time/handoff.lean re-proved with a handler that may block:
`post_spares_handler`, `post_wakes_waiter`; time/handoff_sim.py finds
the fault in the old protocol and none in the new; the mark is a
second bit of the flag word, so no caller changed), not this row's
files: a stub's
post wakes its interrupt thread whenever the thread is BLOCKED
(time/handoff.c, handoff_post -> sched_stub_wake -> thread_wake's
compare-and-swap of BLOCKED for WAKING), and the thread may be
BLOCKED not in handoff_loop's own wait but on an adaptive lock inside
its handler: tty_input takes the terminal's lock, under it the
console's for the echo, and after it proc's for a signal, and an
adaptive lock's waiter blocks when the holder is off its CPU, which
is what the interrupt thread's own preemption of a reader on the boot
CPU causes. A second byte's interrupt then wakes the thread out of
turnstile_block while it is still on the lock's FIFO
(concurrency/turnstile.c enrols and blocks; only turnstile_wakeone
takes a thread off). The thread loops in adaptive_acquire: it enrols
a second time (its tsnext cleared, the count one too many), or takes
the lock while enrolled, and a later turnstile_wakeone hands
sched_wake a thread that is not BLOCKED, which panics. The lock's
proofs do not see it because they assume it away, rightly for every
other thread: turnstile_wakers.lean's `queued_in_block`, and
thread_wakers.lean's discipline, which lets the stub's wake name a
thread "doing anything" for the lifetime's purposes only.
time/handoff.lean's theorem is of a handler that does not block. Not
reproduced on a boot: it needs a byte to arrive while the interrupt
thread sleeps on the lock. Options: (a) the stub wakes only a thread
that is in handoff_loop's wait: a word the loop sets under its mask
before schedule(SCHED_BLOCK) and clears after, tested by the stub,
which shares the CPU and so the mask (time/handoff.lean, re-proved;
a post that finds the thread elsewhere leaves the flag for the
loop's next exchange, which is the protocol already); (b) interrupt
threads take no adaptive lock: the terminal's input by a core lock
or a queue the stub-side fills and a worker drains, which moves the
echo and the signal off the interrupt thread too; (c) the turnstile
tolerates a foreign wake (un-enrol on return). Recommended: (a),
smallest, and it restores what the lock's proofs assume for every
client at once; it is the session's that has time/.
The signals (the brief's step 4), the terminal's half:
devices/tty/ldisc_sig.lean, on the specification: `sig_iff`,
`sig_isig`, `sig_which`, `sig_cases`, `sig_state` (which bytes
report a signal, which signal, and that the byte is not queued, the
input flushed unless NOFLSH, no reader woken). The sending and the
job-control checks stay tty.c's lines over proc's interface, which
proc/INVARIANTS.md states in prose and no module yet as a
specification; when row P2 has one, the program to prove is
ldisc_wait.lean's with the group's word read under the lock and the
call after the release.
tty_input emitted (2026-11-12): devices/tty/tty_io.lean -> tty_io.c,
the function as it stood in tty.c, with `mutex`, `free_good`,
`section_run`, `wake_called` and `sig_sent` of every CPU calling it
on bytes handed to it; mutual exclusion by refinement onto the lock
alone (devices/tty/tty_lockA.lean, fourteen instructions, proved
once for every function to come), the call a closed region cut at
its end. tty_wake_readers and proc_send_pgrp are its primitives
(arch/x86_64/INVARIANTS.md).
tty_read emitted (2026-11-12, the row's third session, F3d):
devices/tty/tty_rw.lean -> tty_io.c, the loop as it stood in tty.c
(the emitted text beside the old, line for line: the check, the VMIN
and VTIME of the first turn, the timer, the call, the two returns
under the lock, the sequence word, the release, the wait, the
signal's return), in one program with tty_input: every CPU, forever,
does either. Proved of it, any number of CPUs: `mutex`, `free_good`,
`held_good` (the terminal well formed at every line under the lock),
`input_run`, `take_run` (each call alone to its end within its bound,
in bounds, its results the specification's; the read's are
`Spec.take`'s at the two locals its first turn loaded), tty_io.lean's
`wake_called` and `sig_sent` again, and `read_answered`. The call's
text assigns no local of the caller (`closed2`), which is what lets
the model's one namespace stand for C's arguments by value across a
loop. Two things were made for it and serve the functions to come.
The lock alone as a flat program with one idle pc
(devices/tty/tty_lockF.lean): tty_lockA.lean's shape cannot be
refined by a function that takes the lock in a loop of its own,
since Refine.lean wants every instruction leading to an abstract pc
to come from the same one, and the read's loop head is reached both
from before its first turn and from after a release. And the
instructions outside the calls by a table instead of by name (`tbl`,
`tbl_ok`, `step_out`: what each writes, where it goes, which locals
it leaves; one `decide +kernel` over the text and one argument), so
a function added is a region and rows, not pcs: 109 instructions
here, three branches read by name. tty.c keeps, trusted, as
primitives of the emitted code (tty_io_prims.h;
arch/x86_64/INVARIANTS.md): tty_wait_readers (sleepq_wait on the
channel), tty_vtime_left and tty_now_ticks; proc_tty_check is
proc's. Not yet said of this program: `no_lost_wakeup` (proved of
ldisc_wait.lean's, whose reader's and byte's instructions are these
in this order), the lock's real bodies, x86-TSO. tty_io.lean's
program of tty_input alone stays, its theorems now also tty_rw's.
tty_poll and tty_ioctl emitted (the same day, the same session), into
the same program: tty_rw.lean's test is now a choice of four, tty_io.c
the four functions. Until the settings could change no read of that
program waited (from zeroed memory they are raw with VMIN and VTIME
0), so the settings' path came before the wakeup's theorem. The
calls are a list (`regions`, `RegOK`): six closed regions, the
byte's, the read's, the poll's `readable`, and tty_ioctl's flush
before new settings, the settings with the mode's fix-up
(ldisc_lock.lean's `setTio`, by `setTio_spec`) and TCFLSH's flush.
The same theorems hold of the 518 instructions with no new argument:
the regions' rows, the classification's rows, and the checks run
again (`sim_ok`, six `closed`, `tbl_ok`); `poll_run` and `call_run`
are new. tty_ioctl is a chain of tests where tty.c had a switch with
a fall-through, the requests' effects the same; its copies are five
trusted primitives in tty.c (tty_set_termios: to the model the
twenty-one words; arch/x86_64/INVARIANTS.md). tty.c is now the
primitives, tty_write and `out`.
No lost wakeup of the emitted program (the same day, the same
session): devices/tty/tty_rw_wait.lean, `no_lost_wakeup`, of
tty_rw.lean's four entries, with `no_lost_wakeup_held`, `seq_ahead`
and `unanswered`. ldisc_wait.lean's argument over tty_rw.lean's
invariant and its list of calls (`Cov`, `ExitQ`, `RunX`; a second
invariant `InvW` proved with `InvR`); each call's end by
ldisc_ready.lean's lemmas, new settings by their unconditional wake,
which is a wake on its way from the settings' end because the request
is a local nothing assigns; the instructions outside the calls by a
second table (`tblW`), six read by name. The statement ran first:
devices/tty/tty_rw_sim.lean, by hand, 200000 steps on three and on
four CPUs with stalls, sleeps and both kinds of wake counted (the run
fails on none), 95 and 142 checks of a read that could be answered,
no violation; with either waker's window left out of the statement
the same runs violate it. So "tty.c is the program proved" is no
longer assumed of the read, the byte, the poll or the settings: what
is assumed is the sleep queue's specification (tty_wait_readers,
tty_wake_readers) and the primitives' lines. That a reader of this
program does come to wait is a theorem since G1:
devices/tty/tty_rw_reach.lean, `reader_waits`, a schedule from `init
2` (CPU 1 TCSETS with ICANON, CPU 0 a read of one byte) to CPU 0 at
pc 362 with `cur = sq`, its read unanswerable, no wake on its way.
Owed, in order, as grains (2026-11-12, at the wind-down; each for one
small session; G1, G2, G3, G6 and G7 can run side by side, G4 follows
G1, G5 follows G4):
G1. A reader does come to wait. (done, 3b63d1a) File: a new proof-only
devices/tty/tty_rw_reach.lean (lakefile root; named in
devices/tty/Makefile's lake build line beside tty_rw_wait). Statement:
a state reached from `init 2` in `RW.progR` with CPU 0 satisfying
`RWait.waitPh` at pc 362 with `cur = sq`, by an explicit schedule
(CPU 1: an ioctl TCSETS choosing ICANON 1; CPU 0: a read of 1) whose
end state's facts are `decide +kernel`. Imitate
concurrency/adaptive_progress.lean, `block_reached`. Check: the build,
no sorry. Smaller model.
G2. tty_write emitted. (done, b8d3995) Files: devices/tty/tty_rw.lean (a fifth choice
in `clientR`, `chooseCtl`'s place taken as it is: `f` below 5),
tty_io_gen.lean, tty.c (`out` stays, becomes non-static
`tty_out(t, buf, n)`, a line in tty_io_prims.h and in
arch/x86_64/INVARIANTS.md). The statement: `ttyWrite`: load `lfl`
TOSTOP; if set, `r = proc_tty_check(t, SIGTTOU)` and return it if not
0; prim `tty_out`; `r = n`. No region, no lock: every pc is quiet, so
the change is `phi`'s last rows (all 2), the ranges 518 in tty_rw.lean
and tty_rw_wait.lean, and the checks run again; the function sits last
so no pc moves. Imitate `ttyPoll`'s addition (commit a0667b4). Checks:
`make -C devices/tty check`, test/diff (t_tty, t_job, sh). Note for
G5: this read of `c_lflag` is outside the lock, as tty.c's was and the
reference kernel's is. Smaller model.
What landed (2026-11-13): `ttyWrite` as stated, emitted last in
tty_io.c; tty.c's `out` is `tty_out(t, buf, n)` (tty_io_prims.h,
arch/x86_64/INVARIANTS.md) and its tty_write is gone. The brief was
wrong on one point: the fifth choice is a test of `f` = 3 before
tty_ioctl's text, so tty_ioctl's pcs (402 to 516) each moved up by one
and the program is 529 instructions (the write 519 to 527, the
loop's jump 528); the numbers in tty_rw.lean and tty_rw_wait.lean were
shifted by that one rule, with no proof changed otherwise; the
schedule of tty_rw_reach.lean takes the one branch more (two steps)
and the simulator tty_rw_sim.lean its pcs and the write as a choice
(2026-11-13: 181 writes reach `tty_out`, no violation, the settings'
mutant still violates). Every theorem of both modules holds of the
write with no new argument. The run-time lock order check did not
fire: tty_write takes no lock. Checks: make (no warning), boot PASS,
test/diff PASS (t_tty 22, t_job 54, sh 27, and the other nine).
G3 (done, ad6802e, 9838ca6, 37fa2f8, 644bc55). tty_rw_sim.lean under tools/sim_mutate.py: add the program to the
tool's list as the other simulators are, run `--all --write`, read the
survivors. Imitate the entry for scheduler/sleepq_sim.py. Smaller
model.
What landed (2026-11-13): the simulator is compiled (`tty_rw_sim` in
lakefile.toml) and is the harness's `tty_rw`: the executable prints
its program as `Instr.toLean` lines, the harness makes the mutants of
that and hands each back as edits, which the executable echoes and
the harness checks (ad6802e). The first run: 1405 mutants, 213
killed, 1192 survived, since no lost wakeup is of the wake and holds
whatever the calls leave in memory. Findings, each now a check or a
workload (9838ca6): a byte's call was checked against nothing, now
against `InPost` (`run_spec1`), and a read's take against `TakePostL`
(`run_spec2`); IGNCR, ICRNL, INLCR and the edit characters never
mattered, since no carriage return arrived and no control character
was a byte that arrives, and now both do. The run since, with
`--deep`: 712 killed, 693 survived, 0 crashed, in about fifteen
minutes; 412 survivors read by rule (253 not reached, 159
behaviour-preserving), the other 281 by hand in tools/sim_mutate.py.
The gap, the report's twelfth: TCSETS's stores of the new settings
(pcs 458 to 478) are deleted, reordered or given another value and
survive; no clause states that the settings after TCSETS are those
asked for, in the simulator or in the proof (ldisc_lock.lean's
`SectPost` has `∃ t1` for the request), and a check of that wants the
statement first. Likewise unstated: what a flush leaves (1149, 1336),
poll's result, ioctl's dispatch, the read's and the write's results
(902, 951, 1401), the signal after a byte. Not done: `--all --write`
itself, about four hours here; tty_rw's section, budget, row and gap
were written by the report's own writer from tty_rw's run and put
into tools/sim_mutate_report.md, the other seven sections as they
were, so the next `--all` should match its counts.
G4. tty_rw.lean's program with the lock's real bodies. File: a new
devices/tty/tty_rw_real.lean. `progC := compile (clientR
Spec.realAcquire-and-release as ldisc_real.lean names them) 0`;
`simOK` onto `RW.progR` in chunks of a hundred pcs
(files/fd_inv.lean's way; the program passes nine hundred
instructions), the runs taken again from the triples at the regions'
places in `progC` (HACKING recipe 15's last paragraph). Imitate
devices/tty/ldisc_real.lean line for line; the callee's locals that
clash are listed there (`b` became `ch`). Check: build, no sorry.
Larger model, or a careful smaller one: the pc map is long.
G5. That program under x86-TSO: devices/tty/tty_rw_tso.lean by
`drf_tso`, imitating devices/tty/ldisc_tso.lean. Two loads are outside
the discipline and need a decision or an argument first: tty_read's
`f->flags` (files/'s word, not the terminal's: outside `prot`) and,
after G2, tty_write's `c_lflag`. Larger model.
G6 (done, eaeb74a). console/printk.c emitted: read devices/console first; the lock is
the console's (class console, under tty's for the echo), the body a
loop over bytes to the drivers' putc. Its own module
devices/console/printk.lean on tty_lockF's shape with the console's
lock; imitate devices/tty/tty_io.lean (one function, one region or
none). Check: boot test (every line of it goes through printk) and
test/diff. Smaller model if the loop has no early return.
What landed (2026-11-13): the loop has no early return. What printk.c
had of a loop over bytes under the lock is `console_write(s, n)` (the
console device's write and tty.c's `tty_out`); printk itself is a walk
of a format over varargs and stays trusted. The lock is a core lock,
not the adaptive one, so the module refines onto
concurrency/corelock.lean's own program (`prog`, its critical
section pcs 8 and 9) and not onto tty_lockF: devices/console/
printk.lean, `consoleWrite` (the core lock's bodies inlined, `i` from
0 to `n`, each byte to `console_emit`), `mutex` (at most one CPU
between the acquire's return and the serve, `sim_ok` by decide),
`mutex_tso` (store-free), `emit_index` (`i < n` at the call, a fact of
each CPU's own locals); printk_gen.lean emits
devices/console/console_io.c (devices/console/Makefile; lakefile;
root Makefile). printk.c: its console_write deleted, `emit`'s loop is
the non-static `console_emit(c)`, and `console_lock` is global
(console_io_prims.h; arch/x86_64/INVARIANTS.md's trusted list), so the
link's objcopy copy of printk.o is gone (root Makefile,
LOCKORDER_GLOBAL; lockorder.c's comment, HACKING.md). No region: the
loop writes no shared word. The run-time lock order check did not
fire. Gate: make (every check matches), test/boot (84 checks)
and test/diff (12 programs) PASS.
G7 (done, 8db7648). devices/INVARIANTS.md, "The interrupt side": when time/'s mend of
handoff_post's wake lands (this entry, FOUND), say there what the
interrupt thread now relies on; a paragraph, no Lean.
What landed (2026-11-13): four reliances, each on a theorem of
time/handoff.lean or time/tick.lean (`inv_reach`,
`post_spares_handler`, the no-lost-post theorems, `write_where`);
read, not proved: that the model's block in the handler is the C's
turnstile_block, that the tick's two trusted calls touch no word of
the terminal's, and handoff.lean's own assumptions (pinned, the stub
wake as thread_wake). No reliance is left without a provider.
G8 (done, 2026-11-13, commit 1356fa7; mutation 804 killed / 601
survived, was 712 / 693; cut by the coordinating session 2026-11-13 from G3's gap, on
the owner's word; smaller model; alone). The settings after TCSETS
are those asked for. A new proof-only devices/tty/ldisc_set.lean
(lakefile root; devices/tty/Makefile's lake build line): of
ldisc_lock.lean's `setTio`, each of the twenty-one words of
`tioWords` holds after the run what its local (s0 to s20) held
before it, and so the settings are a function of those locals
(`absTio g` is that function of `l0`, to be written); then
`SectPost`'s clause for `op` = 3 with that value in place of
`∃ t1`, as a theorem beside `SectPost`, which is not edited (three
modules read it). Then the same of tty_rw.lean's tty_ioctl on a
request of TCSETS's three, if it goes by the same argument; if it
does not, say what it wants and stop there. Then the check: in
tty_rw_sim.lean a third check beside `run_spec1` and `run_spec2`,
that after a TCSETS call the settings are those the call chose,
and tools/sim_mutate.py's `tty_rw` run again with `--deep`: the
mutants of pcs 458 to 478 are to be killed; write the new counts
in tools/sim_mutate_report.md's section as G3 did. No emitted byte
changes. The other unstated results G3 lists (a flush, poll,
ioctl's dispatch, the read's and the write's results, the signal
after a byte) are not this grain's: one each, to be cut after it.
What landed (2026-11-13): devices/tty/ldisc_set.lean, proof only (the
lakefile; devices/tty/Makefile's lake build line). The statement is
true as briefed: the mode's fix-up names none of the twenty-one words
(`mode_off`, by `Exec.off`), so every word holds all of its local's
value, not only whether it is zero (`Words`), the settings are
`tioOf` of the locals (`absTio_words`), and the input is `Spec.mode`'s
between ICANON as it was and as asked, the echo unchanged
(`SetPost`). Theorems: `setTio_set` (the triple), `sect_set` and
`sect_spec_set` (`SectPost` with, for op = 3, its clause at `tioOf
l0`; `SectPost` itself not edited), `run_set` and `section_set`
(ldisc_lock.lean's `run_spec` and `section_spec` with the same run,
on n CPUs), and `run_spec5`, tty_rw.lean's tty_ioctl: the same
argument, the region at pcs 457 to 490 being `setTio` itself
(`call5_emb`), so no invention. The check: tty_rw_sim.lean's
`setPostB` at 490 of what 457 held (77 and 66 new settings checked,
none wrong). `tty_rw --deep`: 804 killed, 601 survived, 0 crashed
(was 712, 693). Of pcs 458 to 478 every deletion and changed value is
killed but VTIME's (475: mutants 1254, 1256, 1258), which the
workload always chooses 0 (pc 422); with it nonzero one time in
sixteen the check kills them, but then the eighth deeper run checks
no read that could be answered, so the workload stays and they are
read as not reached. The swaps there survive and are
behaviour-preserving (two stores of different words under the lock;
an end state differs only where a run stops between them). In the
fix-up, 1308 (the last jump moved onto the dispatch's next test) is
a gap, tty_ioctl's result (ENOTTY), with the other unstated results;
the rest behaviour-preserving. No emitted byte changed.
G9 (done, 2026-11-13, commit d9daf1b; parts (a) to (f) all landed;
mutation 936 killed / 469 survived, was 804 / 601; cut by the
coordinating session 2026-11-13, after G8, from the
same gap; smaller model, by imitation of G8; alone in devices/tty).
The calls' results. G3 listed what no clause states of
tty_rw.lean's program: what a flush leaves, poll's result, ioctl's
dispatch (its ENOTTY among it: G8's mutant 1308), the read's and the
write's results, the signal after a byte. In order, each as G8 did
TCSETS (devices/tty/ldisc_set.lean, `run_spec5`; tty_rw_sim.lean's
`setPostB`), in a new proof-only devices/tty/tty_rw_res.lean: a
theorem of the call's run, entered at its first pc and left at its
last, giving the value returned and the terminal's state after it in
`Spec`'s terms; then the matching check in tty_rw_sim.lean; then
`tty_rw --deep` again and the survivors read. (a) tty_ioctl's
dispatch: each request reaches its arm and any other returns ENOTTY.
(b) the flush (TCFLSH and TCSETSF's): the state is `Spec.flush`'s.
(c) tty_poll: the result is `Spec.readable`'s. (d) tty_write: n, or
what the job-control check returned. (e) tty_read: the count
returned is the count taken, and 0, EAGAIN and EINTR each where the
program returns them. (f) the signal after a byte: the call made is
the one `Spec.input` says. Land each as it is done; where one needs
more than G8's argument, say what it wants and go on to the next.
No existing statement is edited; no emitted byte changes.
What landed (2026-11-13): devices/tty/tty_rw_res.lean, proof only
(lakefile; devices/tty/Makefile's lake build line). No part wanted
more than G8's argument, one thing besides: a call's run through a
choose or a release, which `frun` does not take, so the module has
its own run of one CPU alone, `xrun` (`execInstr` with the
environment's `v`), tied to the system by `xrun_step` (a `Reach` to a
state with that memory and CPU) and to the regions' triples by
`frun_xrun`; no existing statement edited. (a) `dispatch` (446 to
513: every request's arm, ENOTTY for any other, EINVAL for a TCFLSH
argument not 0 to 2, the terminal as `DispPost`); `ioctl_run`,
`ioctl_sys` (the call, 426 to 518, the lock free: `ioctlRet`, proc's
answer for its five requests and for a refused change). (b)
`run_flush4`, `run_flush6`: `Spec.flush`'s input, used by
`dispatch`, so they landed with it. (c) `poll_run`, 374 to 401:
POLLIN exactly when `Spec.readable`. (d) `write_run`, 519 to 528: n,
or proc's answer when TOSTOP's word is set. (e) `read_run` from the
take (283): the count taken when answered (0 for an end of file),
EAGAIN when not and O_NONBLOCK as loaded, else past the release to
wait; `read_woken`: ERESTARTSYS after SLEEPQ_INTR, else another turn;
`read_checked`: proc's error at once. (f) `byte_run`, `byte_signal`:
`proc_send_pgrp` runs exactly when `Spec.input`'s signal and the
group's word are nonzero. No statement refuted. All six in one
commit: (b) is (a)'s, and the checks of (c) to (f) share one
workload change, below. The checks, tty_rw_sim.lean: `dispPostB` at
513, `ioctlRetB` and that the dispatch ran exactly when the call took
the lock at 518, poll's at 401, write's at 528, read's at 372 and at
371 (no return where another turn is owed), the signal's at 247.
Found by them: TOSTOP, O_NONBLOCK and the foreground group are words
the program only reads (to the model the settings' copy stores none
of them), so the write's check path, EAGAIN and every signal's
sending were reached by no run; the simulator now writes them as the
environment (`envWords`), and the workload asks now and then for the
window size, FIONREAD, a request of proc's, one that is none, a bad
TCFLSH argument, a refused change (432) and a refused reader (249).
`tty_rw --deep`: 936 killed, 469 survived, 0 crashed (G8's 804,
601): 153 of G8's survivors killed, among them every gap G3 and G8
named in these calls (1149, 1336, 1308, 902, 903, 907, 951, 952,
956, 1401, 623, 639, 640). The workload change moved which rare
paths the two runs reach: a reader refused one time in forty-eight
left the erase's and the kill's echo unreached and some thirty
mutants of the byte's call survived, so it is one in fifty-six, at
which both are reached and the reads that could be answered are 303
and 352 (G8's runs 139 and 318); still, 21 mutants G8's runs killed
survive the two runs, 16 of them killed by the deeper runs (read as
not reached) and five rare paths inside a byte's call or a deleted
choose (228, 244, 281, 508, 1069). Survivors in the six calls' pcs,
read: behaviour-preserving (values equal to what they replace, the
chooses' deletions, jumps onto the same place, the release's 0, a
wake after any request), or not reached (VTIME's store, as G8; the
TOSTOP load deleted). Real holes in them: none. Left as before: the
read's path outside its take (VMIN and VTIME as first loaded, the
timer's choices, the wait's loop), G3's gap, not this grain's.
(2) `section_spec`'s second half between two TSO states, and the
terminal's state as the fold of `Spec` over the sections in lock
order (a ghost history). (3) The signal's sending and the
job-control checks against proc's interface, when it is a
specification. (4) VTIME: `vtime_left` emitted, and the bound on a
due timer's lateness from time/. (5) Orphaned process groups.
Decision for the owner, not blocking: the
emitted `tty_emit` takes a token where tty.c's `out` took bytes, so
the echo's bytes are trusted C's reading of a token (three lines);
the alternative, the bytes themselves in the model, costs three
ghost stores per byte and buys nothing the fuzz against the old C
did not check.
