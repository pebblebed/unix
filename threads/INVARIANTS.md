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
(thread_alloc.c, generated from thread_alloc.lean), a list under the
core lock tcache.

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

Wake token: where the one reference that may wake a thread is. It is
the thread's own while the thread is awake, and after it has exited;
enrolled, from the switch that takes a blocking thread off its CPU,
on the queue the thread put itself on (a sleep queue's list, a
turnstile's list of its level, a callout armed for it), or in the thread cache for
a record that is no thread; in one CPU's hand from the moment a waker
takes the thread off its queue to that waker's compare-and-swap of
the state word. A ghost of the proof (thread_wakers.lean, `gtok`),
not a word of the record.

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
scheduler/whole3_thm.lean, where a thread on a wake list is WAKING:
`listed_waking`; and of the loop the kernel runs since G8p, the
same statements, scheduler/whole4_thm.lean)

A waker names an enrolled thread, and takes it. This is the wakers'
discipline (thread_wakers.lean, `WAllowed`): the thread an arrival
names has its token enrolled, or is one of a fixed set of threads
that never call thread_exit. From it the discipline the lifetime
theorem was first proved under (thread_life_step.lean, `Allowed`: no
arrival names an exited thread, and no thread begins its exit with an
arrival aimed at it) is a theorem, `wakers_allowed`
(thread_wakers_thm.lean), so nothing about exits is assumed of a
waker. What is assumed is the shape of each wake, which is each
waker's own statement about its own queue. Every compare-and-swap of
a state word from BLOCKED is thread_wake (thread.c), reached through
sched_wake or sched_stub_wake (scheduler/sched.c, trusted glue) from
eight places (listed below). In the one program that has the
scheduler's real loop with creation, exit and a waker in it
(life2.lean) the discipline is not assumed: an arrival is of the
target the work named, a record just made or a thread whose
enrolment a waker took by compare-and-swap, and the token is the
program's own words (life2_tok.lean; `arrival_holds`,
`exit_in_no_hand`, life2_thm.lean). Its waker stands for the eight,
and its enrolment word for their queues; the stub's wake of its
interrupt thread is not in it. The eight:

  the sleep queue's wake and the wake share of its requeue
    (scheduler/sleepq.c, dequeue_wake; emitted), and its kick
    (sleepq_kick; emitted), which is the timeout's callout and the
    signal sender's. Proved, scheduler/sleepq_wakers.lean,
    `wake_takes_one`: the thread in hand at each of the three
    compare-and-swaps is a thread asleep in sleepq_wait, published
    BLOCKED before its lock was served, on no list, in no other
    waker's hand; `listed_in_wait`: a thread on a list is in its own
    wait. Whatever record a kick is handed, the thread it wakes is
    one it found on a list under that list's lock.
  the turnstile's (concurrency/gatelock2.c, turnstile_wakeone;
    emitted), which is the adaptive lock's. SINCE THE LENDING
    SWITCH (Linear PEB-1099, 2026-12-04) the kernel's turnstile
    is by priority level, the hand-off lock's since PEB-1144
    (2026-12-09), and what is proved
    of ITS wake is concurrency/gatelock2_sleep.lean's `popped`
    (the thread a release has popped is in its sleep loop on the
    popper's lock, BLOCKED) and `asleep_above` (a thread whose
    `on` word names a lock is in its own block on that lock),
    with gatelock2_lists.lean's `wake_finds_blocked`: under
    sequential consistency, on at most 8 CPUs, and not said in
    one statement of the discipline's shape (that no other waker
    has the thread in hand is the chain lock's exclusion,
    gatelock2_step.lean's chain_exclusive, read beside them). The
    two statements this line stood on before,
    concurrency/turnstile_wakers.lean's `wake_takes_one` and
    `queued_in_block`, are of the first-in-first-out turnstile
    the kernel linked until then, a model since. WEAKER than it
    was: no x86-TSO form, a bound on the CPUs, and a reading
    where there was one theorem (concurrency/INVARIANTS.md, "The
    adaptive lock's contract", WHAT THE SWITCH WEAKENS, (4)).
  the stub's (time/handoff.c, handoff_post; emitted), of a thread
    that may be doing anything. Each CPU's timer thread and the
    serial, keyboard, network and block threads run handoff_loop, which
    never returns. We trust that each pointer is set once to a
    thread pinned to the CPU that receives the interrupt
    (arch/x86_64/INVARIANTS.md, "The wakers").
  a creation's, here and onto another CPU (scheduler/sched.c,
    make_runnable, which calls make_runnable_here or makes a stub wake
    onto the CPU it chose, and thread_create_on; trusted): the record
    thread_alloc returned, which was in the cache and is in the
    creator's hand alone.
  sleep_ticks' callout (time/callout.c, sleep_wake; trusted): armed
    by the sleeper for itself and blocked on under one mask, the
    timer thread pinned to that CPU, unlinked before it runs.

Three of the eight are trusted C, and so is the glue. The wake list
is not a ninth: a thread on it is WAKING, the compare-and-swap made
(scheduler/whole3_thm.lean, `listed_waking`). wait4, poll, pipes, the
terminal, futexes and signals sleep and wake through the sleep queue.
The reaper and the adaptive lock's spin load a state word and wake
nothing; the second reads the word of an owner that may have exited,
which is sound because a record is never returned to the slab.

What joins the token to a sleep queue's list or a turnstile's is
that the module's theorem has the discipline's shape, read at the
call of sched_wake; no program has the queues and thread_exit both.
That a thread enrols only at its switch is "Blocking across CPUs"
(PLAN.md): the queue's lock is held across the switch and served
after the publication, or the waker is pinned behind the sleeper's
mask. A thread calls thread_exit running, in no wait: of the
lifetime program that is a theorem (`exit_holds_token`); of the
kernel it is that thread_exit is not called from inside sleepq_wait
or turnstile_block, which their texts show, and that the caller has
no sleep_ticks callout armed (scheduler/sched.h).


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
(thread_life_thm.lean, of thread_life.lean's program; under the
wakers' discipline above by thread_wakers_thm.lean,
`wakers_recycle_published` and its fellows): at thread_free the zombie's state is BLOCKED, it
is on no run queue, no CPU runs its context, has claimed it or has
switched from it without publishing, no wake of it is in flight, and
one CPU is there (`recycle_published`); it is on neither the zombie
list nor the reaper's (`recycle_unlisted`), so it is freed once; and
from thread_exit's mark to that point it is RUNNING and owned or
BLOCKED, never RUNNABLE and never WAKING (`zombie_states`). BLOCKED
is also "on no wake list" (whole3_thm.lean, `listed_waking`). Its
token is its own from its mark to thread_free (`exit_holds_token`,
`recycle_unnamed`): it is enrolled nowhere and in no waker's hand,
and two wakers never hold one thread (`hand_exclusive`). That it is
on no turnstile chain or sleep queue is then the two queues' own
theorems (a thread on one is in its wait), not a theorem of one
program; thread_free panics on a turnstile in use, and, since the
lending switch (PEB-1099), on a thread that exits enrolled on a
lock or lent a level (threads/thread_alloc_unit.c: the zeroing of
its lending counts is the proofs' initial state only then). The
record's word qback (thread.h, since PEB-1099's S6: the loans
taken back from it in its present stay on a run queue) is the run
queue's, written under the lock of the queue qof names and cleared
at each enqueue (scheduler/INVARIANTS.md, "A stay on a run queue
counts its loans taken back"); the reset zeroes it with the rest,
and a zombie is on no queue.

The same of the scheduler's real program with a thread's making and
its end in it, and no discipline assumed of the run (life2_thm.lean,
of life2.lean's program: scheduler/whole3.lean's loop, the real run
queues and wake lists, with thread_alloc from the cache, a new
thread's first act, thread_exit, the reaper's pass with thread_free
and a waker; every theorem of `Reach prog (init n)`, n ≤ 4 CPUs, 8
workers, sequential consistency). thread_alloc and thread_free there
are the capped ones the C is emitted from (thread_alloc.lean's
`allocCap`, `freeCap`: the live count taken and given back under the
cache's lock), so the theorems are of the allocation as it is. A
thread_alloc that answers THREAD_NONE, at the cap or with no unit,
makes no thread: no record is in its hand from the answer on (the
token's hand `ct` is not held at the capped answer, where the local
is stale, and is THREAD_NONE after it), it names no target, and the
lifetime invariant has nothing of that path but the scheduler's own
facts. At thread_free's reset the record
has exited, is published BLOCKED, is enrolled nowhere, is owned by no
CPU and in no CPU's hand, and one CPU is there (`recycle_published`);
it is on neither zombie list nor on the cache (`recycle_unlisted`)
and on no run queue (life2_queue.lean, `recycle_unqueued`);
an exited thread is RUNNING and owned or BLOCKED (`zombie_states`);
the thread an arrival's compare-and-swap is aimed at is the target
the work named, BLOCKED and not exited, so the compare-and-swap does
not fail (`arrival_holds`, `wake_not_zombie`); the thread that begins
its exit is in no hand (`exit_in_no_hand`), and its CPU takes the
block arm and switches (`exit_armed`). A worker is in at most one
CPU's hand (`hand_exclusive`); firmly held, never made or cached it
is BLOCKED, not exited and not enrolled (`firm_blocked`,
`unborn_blocked`, `cache_ok`: the cache's chain has no repeat and
none of its records is in a hand); enrolled, it has not exited and
is BLOCKED or on its way to be (`enrolled_parked`). The cache's five
sections (the push, the pop, the live count's take and its two drops)
exclude each other (life2_cache.lean, `cache_exclusive`).
Not in that program: the queues a waker pops (one word, `enr`, stands
for them) and sched_requeue.

Under x86-TSO too (life2_tso.lean), in this form: the drained view of
every state model/Switch.lean's machine reaches on life2.lean's
program, a switch's save in the store buffer, is a state a comparison
program reaches under sequential consistency (`life_tso`), and every
theorem of the last paragraph holds of the drained view
(`recycle_published_tso` and the rest, the same statements; `inv_tso`
the invariants; `resume_saved_tso`: no CPU resumes a thread whose
save is in another's buffer). The comparison program
(life2_tso_prog.lean) is life2.lean's with two instructions
changed: thread_reap's two stores of `reaping` are made at once.
Every x86-TSO run of life2.lean's program is a run of it
(`tso_sim`), and every state it reaches is one life2.lean's own
program reaches (`reach_own`), so the view is a state of that
program too (`life_tso_own`). Until X12d that could not be said: the
comparison program had a third change, thread_exit's first read of
`zombies` as a read of any value (the exiting thread's CPU could
still have pending the store that publishes the thread it switched
from, so that read and a waker's read of that thread's state could
each miss the other CPU's write, which no interleaving gives). The
push is an exchange now, which drains the buffer before it reads.
The link's store behind the exchange waits in the buffer like any
store of a window; the reaper loads a zombie's link only after it
read the zombie BLOCKED, which a later store of the same CPU
publishes (life2_sim.py's `link_drained`, on executions).
The stores of `reaping` are read by the holder of `reap_busy` alone;
taken as buffered, the reaper's read of a zombie's state behind one
could be replayed after the zombie's last CPU published it, and the
bridge has no place for that. What a CPU may load plainly with stores
pending, and why no other CPU writes it meanwhile, is
life2_tso_stab.lean's header: its own control block and registers, a
FIFO's ends inside an insert, the words of the thread it runs or has
claimed (`start`, `sblk`, the save area and its mark), the cache's
count inside the cache's sections. life2_sim.py's `tso` mode runs
both machines side by side on executions, counts the two reads, and
fails on two wrong machines.

Threads are capped. At most thread_cap threads are alive at once,
the CPUs' idle threads apart, and thread_cap is at most THREADS_MAX.
thread_cap is a word the boot fixes from memory (PLAN.md, t2;
thread.h has the rule, in THREAD_UNIT_FRAMES, THREADS_MEM_SHARE and
THREADS_KERNEL; arch/x86_64/INVARIANTS.md, "Constants", says how
the numbers were obtained; they are the owner's to change):
thread_cap_init stores it once, on the boot CPU, before any thread
is made and before another CPU starts, and nothing writes it again.
THREADS_MAX is the compile-time maximum (1024, thread.h and
threads_max.lean): the boot stores no more, and a number past it is
a panic in the two arenas' inits, never a cap. A thread is alive
from the thread_alloc that hands out its record to the thread_free
that takes it back. thread_alloc takes a place first
(thread_live_take: under the lock tcache, the count thread_live is
read and, below thread_cap, stored one higher) and at the cap
answers THREAD_NONE with nothing else done; with a place and then no
unit it gives the place back (thread_live_drop) and answers
THREAD_NONE; thread_free drops after its push. Proved of the emitted
program for any number of CPUs and for every cap, the cap the
program's parameter as a slot arena's count is, each CPU of the test
a thread's life (thread_alloc_cap.lean): in every reachable state
thread_live is the number of lives that have a place, and that is at
most the cap (`live_capped`); the lives holding a record
thread_alloc returned are at most the cap (`threads_capped`), and at
most THREADS_MAX where the cap is (`threads_capped_max`); a
thread_alloc that read the count at the cap goes to its answer of
THREAD_NONE and to nothing else (`capped_none`); a drop subtracts
from a count of at least one (`drop_real`). Under x86-TSO the same
of the drained state (`live_capped_tso`, `threads_capped_tso`,
`threads_capped_max_tso`): the count is a plain store under the
lock, in thread_alloc_tso.lean's footprint. No proof reads the
number: these hold of every cap, with no maximum. What holds for
caps up to THREADS_MAX and no further is what names it: the other
modules' bounds in that symbol (scheduler/INVARIANTS.md, "What the
cap on threads bounds"; time/INVARIANTS.md, CALLOUTS_MAX), true of
the kernel because thread_cap is at most it, and the arenas' static
arrays (vm/INVARIANTS.md, "The runs out at once"). The margin
THREADS_KERNEL is in the number and is not places held back:
thread_alloc has one compare, and user programs can take every
place. That is sound today for one reason, by reading every caller
of thread_create and its kin (2026-11-16): the kernel creates the
threads it needs before the first user thread exists (the timer
threads, the reaper, serial, keyboard and net threads, the boot
exercise's, the selftests'), and a creator that has no error to
give panics by name on a refusal (sched.c, thread_new). Three
creations come after init has started, all the boot exercise's or a
test's: the spawner's threads and the FUSE test's senders
(files/fuse_glue.c), which ask by thread_create_try and take a
refusal, and the storm's pinner and waker (start.c), made by
thread_create on a boot with "storm" on the command line only. If
that changes, and it may (the socket layer, FUSE's operations and a
tmpfs are being built): a kernel thread made after init starts must
ask by thread_create_try and take a refusal, or the margin must be
held back from clone, which is one more instruction in thread_alloc
(a limit the caller passes to the take's compare), its 119 pcs and
life2's renumbered. Trusted, by reading: that thread_cap is stored
once, before the first thread_alloc and before another CPU runs, is
at least THREADS_KERNEL and at most THREADS_MAX, and is never
written again (thread_alloc_unit.c, thread_cap_init; start.c's
call); that every thread but the
idle threads is made from a record thread_alloc returned
(scheduler/sched.c, thread_new, thread_create_try and
thread_create_user_frame_in) and
that thread_free is called once a record, by the reaper for an
exited thread and by clone for a record it took and did not use
(proc/proc.c). The lifetime program, life2.lean's, has the capped
thread_alloc and thread_free (since 2026-11-15), the compare at the
numeral THREADS_MAX, which its twelve records never reach; its
theorems are of the records, and the count is in them only as words
of the cache's lock's sections. What the cap bounds
elsewhere is each module's own statement: the wake lists
(scheduler/INVARIANTS.md), the callouts (time/INVARIANTS.md), the
sleep queues, and not the exit's push (below, "The exit's push").

Creation never blocks. thread_alloc takes the core lock tcache only,
so the idle thread may create threads at bring-up; the cache holds
THREAD_CACHE_BOOT units from boot and is refilled from the slab only
by a creator that is a thread with preemption and interrupts on.
Proved of the emitted thread_alloc (thread_alloc_step.lean,
`refill_may_block`): it is at thread_unit_new(), the one call under
it that takes a lock that blocks, only with thread_may_block() true;
what thread_may_block answers is trusted (thread_alloc_unit.c). Its
mask is the CPU's index and three loads of its block (current, idle,
preempt_count), no store, no loop, by reading; no model has it. A
creator that may not block and finds the cache empty is answered
THREAD_NONE (until 2026-11-15 it stopped inside thread_alloc). THE
RULE THAT FOLLOWS, for whoever makes threads at boot (PEB-1166): a
creator that may not block draws on the boot cache alone, and its
caller, thread_new, panics when the cache is empty. The creators
that may not block, all of them, by reading: the boot CPU's idle
context in kmain (arch/x86_64/boot/start.c: its timer thread, the
reaper, the bring-up thread and the boot exercise's threads,
"remote" the last; sixteen at most); each other CPU's idle context
for its own timer thread (hal/smp.c), before kmain makes any; and
up to four interrupt threads the bring-up thread makes under
preempt_disable, each pinned with its interrupt routed to the same
CPU in one stretch: the serial's and the keyboard's (hal/serial.c,
hal/keyboard.c; since PEB-1167, before which they were made with
preemption on and the line routed after, to whichever CPU the
bring-up thread was then on) and the network and disk workers
(virtio_route in devices/virtio/virtio_pci.c). The latter two
share one worker when they share a line. Init,
the selftests' threads and every clone are made with preemption and
interrupts on, so by a creator that may block. A thread that may
block takes from the same cache while it has units, so a boot-time
selftest or exercise that makes kernel threads of its own must not
leave the cache empty for one of those: it pays, or it waits. The
storm and the requeue exercises pay (start.c, storm_pay: a fresh
unit pushed for every thread before the first is made, pinners,
wakers and movers included), so the cache is never lower than with
neither and they run beside the whole bring-up. The inversion
judge and the spawner wait (start.c, boot_creators_wait, for the
flag the bring-up thread sets after virtio_blk_init):
the judge since PEB-1099's S5, whose first gate panicked making the
net thread after the judge's fifteen threads had drained the cache;
the spawner because its threads exit and how many are not yet
reaped when it makes the next eight is the reaper's timing. With
those, the creators that may not block make at most sixteen, a
timer thread for each other CPU and up to four interrupt threads,
and nothing else is made before the flag without payment:
twenty-seven of THREAD_CACHE_BOOT's thirty-two with MAX_CPUS CPUs
(16 + 7 + 4), whatever the timing. What
would break it: a new creator before the flag that neither pays
nor waits, whether it may block or not; one more thread made from
the idle context in kmain for each unit of slack, five today; and
MAX_CPUS raised past thirteen, where the sum is the whole
thirty-two (each CPU more is one timer thread more). The
kernel's own creators that run before any user program can (bring-
up, the boot exercise's threads, init's first) panic on that answer
in thread_new; the one that runs while user programs do, which can
hold every place, the boot exercise's spawner, asks through
thread_create_try (scheduler/sched.c), takes THREAD_NONE and skips
its round (arch/x86_64/INVARIANTS.md, boot/start.c's spawner).

Thread cache. thread_alloc.c is emitted from thread_alloc.lean: the
cache's list (thread_cache_push, thread_cache_pop), thread_alloc and
thread_free. For any number of CPUs (thread_alloc_step.lean): a
record is handed out once, in one hand from the step that made it or
the pop that returned it to the push that caches it (`handed_once`);
with no CPU inside a section the cached units are a chain from the
head without repeats, no record in a hand is cached, and
thread_cache_free is the chain's length (`cache_ok`); no two CPUs are
inside a section (`lock_exclusive`), and a section is at most
TCACHE_MAX = 8 model steps (`section_bounded`), the take's and the
drops' sections of the live count among them (five steps at most,
`cnt_len`). The proof's holders
write their record's link at will, as the zombie list does while a
record is out, and the sections touch no record in another's hand.
This is the cache's side of the lifetime theorem's assumption that an
exiting thread's record is not in the cache before thread_free; the
lifetime theorem's side is that thread_free is called with a record
on neither list, by one CPU (`recycle_unlisted`). Of a run, not only
of a state: a record in a hand stays in that hand through every step
of every CPU until its holder's own push enters its section, the
pop's section being entered with no record in hand (`hand_kept`), and
a record that comes into a hand is in no other (`hand_new`); so from
a hand-out to its holder's thread_free no thread_alloc returns the
record, which is the discipline's "a creation names no thread that
has exited unrecycled" given that an exited thread's record is in a
hand until the reaper frees it. No program has both. Trusted: making
and resetting a unit (thread_alloc_unit.c). Its frames (the exec
buffer's and the save area's) are never passed to frame_share, so
the frame_free of its failure path is the share count's "a frame
never shared is given up by either" (memory_management/INVARIANTS.md,
"Share count").
A unit is never given back. Its frames (KSTACK_PAGES of stack, the
exec buffer's and the save area's: KSTACK_PAGES + 2) and its record
and turnstile in the slab stay with it on the cache, so the units in
being are the most records out at once since boot: live threads and
zombies the reaper has not yet freed, each holding its place until
thread_free, so at most thread_cap, and their frames at most
thread_cap * THREAD_UNIT_FRAMES (KSTACK_PAGES + 2 each) beside the
slab's share, which the boot's rule keeps to a
THREADS_MEM_SHARE-th of the frames free at boot, the margin's
THREADS_KERNEL units apart (arch/x86_64/INVARIANTS.md, "Constants",
THREADS_MAX). Measured
(PLAN.md, m2): rounds of a hundred processes made new units only
while more records were out at once than before, KSTACK_PAGES + 2
frames each, and no frame was lost.
Under x86-TSO too (thread_alloc_tso.lean, `cache_tso`,
`handed_once_tso`, `cache_ok_tso`): the cache's words are plain
stores under the lock and the one store outside it is to the link of
a record in its storer's hand, drained by the ticket's fetch-and-add
before thread_free's section; every state reached under TSO has,
drained, a state reached under SC.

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
on whichever CPU it is on. One other store: a thread leaving its
group has its space cleared (proc/proc.c, proc_thread_exit, under
proc_lock after proc_tree_thread_leave), and a copy by a thread of
a group with no space panics by name (uaccess_enter). No other code
changes a thread's space. A
CPU may keep a user root loaded while it runs kernel threads (every
root carries the kernel half); space_evict (emitted,
vm/space_switch.c) takes such a root back before a destroy.

The floating-point state is the thread's. A user thread's x87, SSE
and MXCSR registers stay in the hardware while it is in the kernel,
which never touches them: `schedule` saves them into the thread's
own area (`fpu`, a frame of the unit, threads/thread_alloc.c) when it
switches from the thread, and a return to ring 3 loads the area
unless the CPU still has them (arch/x86_64/hal/fpu.h), so the state
follows the thread across a switch or a migration. The area is
written by the kernel only for a new image (exec: the reset state)
and a new thread (clone: the parent's registers, saved by the copy
that reads them; the ring-3 selftest's bare threads: the reset
state), both before the thread next returns to ring 3.

The TLS base and the mask are the thread's. `utid` is the id user
space sees (the group's pid for its first thread, a number from the
same counter for the others; `tid` stays the kernel's own, for
messages), written by the thread's maker before the thread is
runnable, so that it is found by that id from its making
(proc/INVARIANTS.md, "The tid word before the child"). `fs_base` is loaded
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
runnable switches to idle); no one wakes it (`wakers_allowed`), so it
is never claimed again (`zombie_states`); thread_reap alone takes the
list, one thread at a time (the flag), and recycles a zombie only
once its state reads BLOCKED (`recycle_published`). That
schedule(SCHED_BLOCK) does not return to thread_exit is not among the
theorems: the model puts a thread_exit that returned in a loop,
exited and never recycled, and the C panics there.

The exit's push. thread_exit pushes its thread on the zombie list by
one exchange of the list's head, which cannot lose, and stores the
thread's link, the head exchanged out, in the next instruction
(thread_life.c; PLAN.md, X12d): the wake list's push (scheduler/
wakelist.lean). So thread_exit from its mask to its call of
`schedule` is a straight line, of thread_life.lean's program and of
life2.lean's (thread_exit_bound.lean, `exit_bounded`,
`exit2_bounded`: within EXIT_PUSH_MAX of the CPU's own steps, on
every schedule), and INTR_OFF_MAX's chain has no hypothesis about it
(arch/x86_64/hal/intr_off_max.lean).
What the lists are. A thread is on the zombie list from its
exchange, and for one instruction its link is not the word: the
lists are chains through `nxK` (thread_life_inv.lean), the word
`reap_next`, or for a thread whose pusher stands at its link's store
(`lkK`) the head that pusher holds. Several pushers can stand there
at once, and the reaper can take the list while they do. The
invariant is otherwise what it was (`Lists`: no repeats, every
member exited and not recycled, a thread before its exchange on
none, the record at thread_free on none), and the exported
`recycle_unlisted` speaks of chains through `link`, which is `nxK`
written of the state.
What the reader does. Nothing new: thread_reap unlinks a zombie only
having read its state BLOCKED, and a thread at its link's store is
RUNNING (its switch is ahead), so the reaper never follows a link
not yet stored and waits for none (the wake list's drain, which has
no such state to go by, waits: model/Wait.lean). Under x86-TSO the
link's store is in memory before the reaper can read it: the store
that publishes the thread BLOCKED is a later store of the same CPU,
and the buffer is first in, first out (the paragraph "Under x86-TSO
too", above).
Until X12d the push was a compare-and-swap in a loop, tried again
while the head read had changed. No constant bounded the tries: a
try lost is another thread's push or the reaper's take, and records
are recycled (the reaper frees a record, thread_alloc hands it out,
the new thread exits), so "at most THREADS_MAX other exits" was
false of both programs, and the bound on masked stretches carried
the tries as a hypothesis (`exit_losses`). The loop needed no
argument about recycling for safety (the link was stored before
the compare-and-swap, of the value compared); what it could not
give was the count.
The six instructions the loop had and the push does not are six
ghost assignments in both programs (thread_life.lean's `pad`), so
that no instruction behind the push moved and the families, which
name pcs, were re-proved in place. They are no C. Owed: renumber
both programs and drop them.
On executions: thread_life_sim.py and life2_sim.py check the lists
through the link, that a thread at its link's store is listed, in
one pusher's hand and not BLOCKED, that the reaper reads no link of
such a thread, and that no zombie is lost; each refuses three wrong
programs (`noblocked`, `nolink`, `linkfirst`). In the kernel:
user/t_storm.c, many threads exiting at once on four CPUs, round
after round, every one reaped and the frames back where they were:
every owner's but the slab's, whose frames are judged only in sum
with the free ones (PEB-1160; the test's head has why).

Reading the CPU's block. A word of the CPU control block reached
through this_ccb() or cpu_id() is two loads, the CPU's index and then
the word. A thread running with interrupts on and preemption on can be
preempted between them (an interrupt's exit schedules when
preempt_count is 0, scheduler/sched.c, sched_irq_exit) and resumed on
another CPU (its home queue is stealable), and the second load is then
of the block of the CPU it left: `current` names whoever runs there.
So such a read is made only by code that cannot move between the
loads: masked; or with preemption off (a core lock held, or between
preempt_disable and preempt_enable); or a pinned thread or a CPU's
idle; or at boot before the CPU's first switch. A thread context that
is none of these asks thread_self() for itself (threads/thread_prims.h:
the two loads under one mask, no store, by reading; hal/fpu_defer.lean
has them as one load, which arch/x86_64/hal/fpu_masked.lean's
`self_bounded` counts as THREAD_SELF_MAX = 1 step), and
preempt_disable and preempt_enable find the count they change under a
mask of their own. Every use in the tree, 2026-11-12 (by reading;
nothing checks the table against the code):

  where                                 context                  verdict
  ------------------------------------- ------------------------ -------
  scheduler/loop.c, wakelist.c (drain)  schedule: masked         safe
  threads/thread.c (current's stores)   in schedule: masked      safe
  threads/thread_life.c, _prims.h       after intr_disable       safe
  threads/thread_alloc.c may_block      under intr_disable       safe
  time/handoff.c, callout.c             stub (masked), the       safe
    (me()->ticks, timer_pending,          pinned timer thread,
    callouts, current at sleep_ticks)     or under intr_disable
  scheduler/sched.c me(): tick, the     stubs: masked;           safe
    resched stub, sched_stub_wake,        sched_wake and
    sched_wake, thread_create_on,         thread_create_on and
    make_runnable, home_queue,            make_runnable:
    sched_init                            preemption off; boot
  concurrency/xcall.c, xcall_prims.h,   preemption off (the      safe
    xcall_handlers.c                      call), masked (stubs)
  concurrency/gatelock2.c's turnstile   the chain's core lock    safe
    and walk (current, block_lock)        held: preemption off
  scheduler/sleepq.c block_lock store   the queue's core lock    safe
                                          held
  hal/user.c user_return_prepare,       masked                   safe
    hal/gdt.c tss_set_rsp0
  hal/user.c uaccess_enter (current,    after preempt_disable    safe
    space), vm/space_switch.c space_switch
  hal/fpu.c fpu_sync,                   masked (its own mask;    safe
    fpu_user_return                       the return path)
  hal/serial.c, keyboard.c (apic_id),   boot, on the boot CPU's  safe
    boot/start.c's selftests              idle; or preemption
                                          off; or a printed
                                          number only
  concurrency/corelock_prims.h          any, thread contexts     RACY,
    preempt_disable, preempt_enable       unmasked among them      mended
  syscall/ucopy_prims.h, proc/exec.c    system calls: thread     RACY,
    (the exec buffer, user_frame)         context                  mended
  proc/sys.c, proc.c, signal.c,         system calls and the     RACY,
    files/vfs.c, calls.c: me()            return path: thread      mended
                                          context
  hal/user.c syscall_glue (sys_nr),     interrupts on            RACY,
    the bad-rip exit                                               mended
  scheduler/sched.c user_thread_start   a new thread's first     RACY,
                                          act: thread context      mended
  scheduler/sleepq.c sleepq_wait_any    before the queue's lock  RACY,
    (t = current)                         is taken                 mended
  hal/fpu_image.c copy_in_fpu, hal/     system calls             RACY,
    fpu.c fpu_area_init, fpu_area_copy                             mended
  concurrency/gatelock2.c               thread context, nothing  RACY,
    adaptive_acquire (me, self),          held                     mended
    adaptive_chain (current)

What each racy read could do, the reader having moved between the
loads. preempt_disable: the count of the CPU left is raised and never
lowered there, so that CPU stops preempting and the next return to
ring 3 on it panics (user_return_prepare's check), while the thread
runs its section with preemption on and its preempt_enable takes the
new CPU's count below zero. me() and the exec buffer: the call acts as
the thread now running on the CPU left, another process's as likely as
not: its descriptors, its credentials and signal state, its exec
buffer for the bytes copied in and out. syscall_glue: another
thread's sys_nr, so a restart of the wrong call. user_thread_start:
the new thread's registers, TLS base and signal mask go into another
thread's record. sleepq_wait_any: another thread is put on the sleep
queue and its timer armed, and the caller blocks on no queue: a
sleep with no wake. copy_in_fpu: rt_sigreturn's image written into
another thread's save area. adaptive_acquire: the lock's owner word
names a thread that does not hold it, which is the thread a spinner
watches and a lender lends to. None can be aimed: each needs an
interrupt in a window of two or three instructions, a need-resched
set, and another CPU stealing the thread before it runs again; a user
program can only make the calls often. No boot or differential run
has shown one. Mended means the read is thread_self() (or, for the
count, masked) as of 2026-11-12; scheduler/sleepq.c's is the
generator's spelling of `current[cpu]` (sleepq_gen.lean), the model
unchanged. The adaptive lock's is its generator's spelling too
(concurrency/gatelock2_gen.lean since the hand-off switch,
PEB-1144, as lendlock2_gen.lean's did: `current[me]` and
`current[cpu]` print as thread_self()
in the acquire, the chain's function, the block and the wake).
