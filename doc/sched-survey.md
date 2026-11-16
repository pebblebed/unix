The placement survey (PLAN.md, sp1).

Why. Two sessions on 2026-11-16 saw one symptom. X12b: a storm of
wakes beside the default boot made init's exercise eight times
slower in 3 boots of 80, init and its seven children on one CPU, no
wake lost. m5b: eight spinning threads of one process never reached
the fourth CPU in 100 batches until they were made anew each batch.
And m5's finding and j2's measurements: a cross-call waits long for
a vCPU the host is not running, which costs more when work is piled
on few CPUs. The owner has said this kernel may run real-time
applications, and it runs Go programs, whose runtime starts a
thread per CPU and expects them to run on different CPUs. A survey,
measured on 2026-11-16, with no kernel change: what the scheduler
does with placement today, read from the emitted text and its
proofs; what it does to programs, measured beside the reference
kernel; the design space; the grains; the questions.

How it was measured. test/sched/ (out of the gate: no gate script
names it). run.sh builds t_spread.c against musl and gospin/ with
the gate's Go toolchain (go1.27.4, static, cgo off), makes an image
of the gate's manifest and the two, and boots each as init on the
reference kernel (Alpine linux-virt 6.12, the differential test's)
and on this one (build/kernel.bin, `make NOCHECK=1` at 4631259),
both under the differential test's QEMU: -cpu max -smp 4 -m 128M,
TCG, on a four-core container. Each spinner counts and reads the
clock every 2^14 counts, and notes its count at 10, 100 and 1000
ticks after its phase began (T = 10 ms, so the windows are 10, 90
and 900 ticks long); a spinner off its CPU at a mark notes what it
had. table.py takes as the unit the most any spinner counted per
tick in any window of 90 ticks or more in that boot (a spinner alone
on a CPU), so "CPUs occupied" in a window is the window's counts
over that unit times the window: 4.00 is four CPUs. "min" is the
least share of a CPU any spinner had; "starved" the spinners with
no count in the window. sample.py asks QEMU's monitor for every
vCPU's registers five times a second and names what each ran: a
spinner (RSP within a page below the stack address it printed, at
CPL 3), other user code, the kernel (RIP, read against kernel.elf's
symbols), or halted. storm.sh boots the default image with and
without "storm" and times init's exercise. getcpu and
sched_setaffinity are ENOSYS here and getrusage answers zeros, so
nothing on this kernel was read from the kernel itself. To run it
again: `test/sched/run.sh OUT build/kernel.bin`, then `python3 -I
test/sched/table.py OUT/linux-t_spread.r OUT/punix-t_spread.r`
(files joined by commas are one column, the median of those boots).

One experiment that is not the kernel: a copy of the tree in a
scratch worktree with the boot exercise's six busy threads not made
(arch/x86_64/boot/start.c's loop over "A" to "F" under `if (0)`),
built the same way, called "no busy" below. It is not committed;
it tells what the scheduler does without those threads.


1. What the scheduler does today
--------------------------------

Read from scheduler/loop.c (emitted from loop.lean), runqueue.c
(from runqueue2.lean), wakelist.c (from wakebatch.lean) and the
trusted glue scheduler/sched.c, as of 4631259.

1.1 A thread's home queue. There is no home recorded in a thread.
A CPU has two queues, its stealable queue (index cpu) and its pinned
queue (MAX_CPUS + cpu), four levels each (NPRIO = 4). Every enqueue
is sched_enqueue_home, which reads cpu_id() at the moment: the
pinned queue of the CPU doing the enqueue if t->pinned, else that
CPU's stealable queue. So a thread's queue is the CPU that last
enqueued it:
- creation: thread_create, thread_create_try, thread_create_proc,
  thread_create_user_frame_in (clone and fork, proc/proc.c) all end
  in make_runnable_here: the wake CAS and the home enqueue on the
  creator's CPU, masked. The one exception is thread_create_on
  (a stub wake onto a named CPU's wake list), which only the boot
  exercise calls.
- exec keeps the thread, so nothing moves.
- a preemption or a yield: sched_finish publishes the thread
  switched from on the queue of the CPU it ran on.
- a wake: see 1.2.
So a thread changes CPU only when another CPU's pick takes it
(1.3); from then on it is that CPU's.

1.2 Where a woken thread is enqueued. sched_wake (every sleep
queue's wake: futexes, pipes, poll, waits, the adaptive lock's
turnstile) is sched_stub_wake(t, me()): the WAKER's CPU's wake list,
need-resched on that CPU. A stub's wake of an interrupt thread is
this_ccb(), the stub's CPU, which is the pinned thread's own. A
sleep_ticks's wake is the timer thread's, on the CPU that armed the
callout. The drain (wakebatch.lean, DRAIN_BATCH a pass) enqueues on
the draining CPU's home queue. The reschedule IPI is sent only when
the list is another CPU's, which only thread_create_on and the
storm test do. No caller of the wake looks for an idle CPU.

1.3 What an idle CPU does. The idle loop masks, calls schedule and
halts with sti;hlt; it is entered again at each interrupt, so at
least every tick. schedule's pick loop makes `lim` rounds: 2 when
the CPU's current thread is not idle (its pinned queue, then its
stealable queue), smp_online() + 1 when it is idle (its pinned,
its stealable, then the stealable queues of cpu + 1, cpu + 2, ...
mod n). Each round is sched_pick on one queue: that queue's lock
alone, the oldest thread of its best level, the claim. So there is
stealing, and only by an idle CPU: a CPU running any thread, of any
level, never looks at another queue. An idle CPU looks at its next
interrupt, not when a queue gains a thread: nothing tells it.

1.4 What a busy CPU does with a long queue. Nothing: no push, no
periodic balance, no queue length kept. A queue drains only by its
own CPU's picks and by idle CPUs' steals.

1.5 Levels and slices. Level 0 is the interrupt threads' (pinned:
timer, serial, keyboard, net), 1 is user threads (USER_THREAD_PRIO,
proc/proc.c) and most kernel threads, 2 is the boot exercise's six
busy threads, 3 is idle's (never on a queue). The pick serves the
pinned queue first at any level, then the stealable queue's best
level. A slice is SLICE_TICKS = 5 ticks (sched_tick sets
need-resched). Levels are per queue: a CPU compares its own queues'
heads and nothing else, so a level-1 thread on one CPU's queue
waits while another CPU runs a level-2 thread, for as long as that
CPU never goes idle.

1.6 The run queue for priority lending. scheduler/runqueue3.lean is
not on main (origin/main at da134a2): G8o lands it and flips the
callers on the owner's word of 15:20 UTC, G8p runs on it (PLAN.md,
G8o's survey and G8n's checklist, "THE SWITCH"). What G8o's survey
says it changes is where the level is read: under the queue's lock
at the enqueue, so that a lent level is not stale, and the requeue
that a lender calls. The queue chosen is the same
sched_enqueue_home(cpu_id()). So it does not change placement, and
lending's guarantee stays one queue's: a holder lent level 1 is
first on its own CPU's queue, and waits there while another CPU
runs a level-2 thread (G8n's checklist item 3 has exactly that
case's shape, a holder "RUNNABLE behind six busy threads at level 2
on four CPUs", judged on one CPU).

1.7 Affinity. sched_getaffinity (204, n1e) answers the online CPUs
for every thread ("nothing pins a user thread", syscall/ABI.md).
sched_setaffinity (203) is ENOSYS. So the set is not honoured, and
there is nothing for it to set: a user thread is never pinned. A
kernel thread is pinned by thread_create_pinned, to the CPU that
creates it.

1.8 What the proofs say about placement, and do not. Liveness
(scheduler/root_live3.lean: claim_bounded, claim_from_work,
claim_in_pass, claim_fair) is of one CPU d and one of d's queues:
while that queue has a head, d claims a thread within LIVE_MAX n TS
steps of the CPUs it waits on, or the queue was emptied by other
CPUs' picks. Starvation freedom (root_fair3.lean) bounds a thread's
wait by the threads ahead of it on ITS queue, for as long as
nothing outranks it on that CPU. The passes (whole3_pass.lean) bound
a woken thread's wait on its CPU's wake list. Every one is a bound
on a CPU's own queue. Nothing says an idle CPU does not stay idle
while another queue holds runnable threads, or that a level-1
thread does not wait behind a level-2 thread on another CPU.
scheduler/INVARIANTS.md says both are owed: "Stealing is atomic"
names BALANCE_MAX and Guarantees.lean's row says "no theorem
bounds how long a runnable thread waits while another CPU is idle;
the constant has no proof"; and "Wakeup latency" says "the choice of
an idle CPU, which is policy the stub wake's callers make and no
proof reads". Read against 1.2, no caller makes that choice, so the
guarantee's first sentence (a wake with some CPU idle runs within
IPI_MAX + INTR_OFF_MAX + CORE_MAX + S) is true only when the idle
CPU is the waker's; otherwise the woken thread waits for the idle
CPU's next tick to steal it, or for its waker's CPU. A finding: the
row should say so.

What such statements would be, in the family's forms:
- Idle work conservation: if CPU d is in its idle loop and some
  CPU's stealable queue has a head, then within T + SCHED_MAX n
  steps of the CPUs waited on (the tick, then one pass of
  smp_online() + 1 rounds) d has claimed a thread, or every queue
  it looked at was empty when it looked. Of today's program this is
  nearly true and nearly provable (the idle pass already makes the
  rounds; the steal's pick is runqueue2's, of any queue); what is
  missing is the tick's clock on an idle CPU and the round order as
  a statement.
- Level conservation: no CPU runs a thread of level L' for longer
  than a bound while a thread of level L < L' is RUNNABLE on any
  stealable queue. False today (1.5, measured in 2.1). It is what a
  real-time application needs of priority and what lending needs
  to mean "at least that priority" across CPUs.
- Balance among peers: lag across CPUs, for N peers on fewer CPUs.
  Neither kernel promises it; Linux approximates it.


2. Measured
-----------

Three boots each (rounds 1 to 3), every figure the median of the
three; the 10-tick window is noisy on both kernels. Linux is the
reference kernel, Punix this kernel as built, "no busy" the
experiment above. N spinners on four CPUs; CPUs occupied in the
window ending at the tick named; min the least share any spinner
had.

    case      N  tick   Linux       this kernel   no busy
                        occ  min    occ  min      occ  min
    procs     2    10   1.69 0.81   0.88 0.40     1.72 0.85
    procs     2   100   1.95 0.97   1.72 0.83     1.86 0.92
    procs     2  1000   1.94 0.96   1.95 0.97     1.91 0.95
    procs     4    10   3.25 0.66   0.93 0.00     2.69 0.60
    procs     4   100   3.84 0.93   2.16 0.35     3.82 0.91
    procs     4  1000   3.81 0.93   2.95 0.49     3.77 0.93
    procs     8    10   3.67 0.29   0.87 0.00     3.33 0.00
    procs     8   100   3.91 0.47   1.96 0.11     3.76 0.16
    procs     8  1000   3.86 0.48   2.92 0.16     3.81 0.19
    procs    16    10   3.47 0.07   0.90 0.00     3.11 0.00
    procs    16   100   3.87 0.23   2.22 0.05     3.85 0.05
    procs    16  1000   3.79 0.23   2.85 0.06     3.80 0.07
    threads   2    10   1.62 0.80   0.87 0.38     1.68 0.82
    threads   2   100   1.94 0.96   1.71 0.85     1.86 0.92
    threads   2  1000   1.94 0.96   1.93 0.96     1.91 0.95
    threads   4    10   3.64 0.87   0.93 0.00     2.64 0.51
    threads   4   100   3.87 0.93   1.63 0.27     3.81 0.91
    threads   4  1000   3.86 0.96   2.91 0.48     3.76 0.93
    threads   8    10   3.80 0.26   0.93 0.00     2.87 0.00
    threads   8   100   3.91 0.47   2.86 0.16     3.77 0.32
    threads   8  1000   3.87 0.48   2.86 0.16     3.82 0.31
    threads  16    10   3.60 0.14   0.88 0.00     2.92 0.00
    threads  16   100   3.82 0.22   1.75 0.03*    3.85 0.00*
    threads  16  1000   3.89 0.24   2.92 0.06     3.80 0.07

    * some spinner had no count in that window in one boot or more

2.1 What was where. In every phase with N of 4 or more, 18 phases
over the three boots, the sampler saw spinners on three vCPUs of
four on this kernel and on all four on the reference kernel and on
no busy. The fourth vCPU here was in the kernel in 899 samples of
its 18 phases, and 873 of them read kthread_busy (RIP against
kernel.elf's symbols): the boot exercise's busy threads, level 2,
while level-1 spinners waited on the other three CPUs' queues. The
three held the spinners unevenly: in one boot's threads 8, one vCPU
had five spinners taking turns and two had one each. On the
reference kernel every vCPU held spinners in every such phase.
The occupancy says the same: about 2.9 CPUs at 1000 ticks for every
N of 4 or more, against 3.8 to 3.9, and about one CPU at 10 ticks
(the creator's) against 3.3 to 3.8.
This is the mechanism of m5b's observation: the six busy threads
keep every CPU busy, so no CPU is idle, so none steals (1.3); a
thread is made on its creator's CPU (1.1) and reaches only the CPUs
that went idle for an instant while it was queued (a busy thread
blocked on the exercise's lock or its cross-call). Made anew each
batch, threads land on whichever CPU the creator is on then, and
in time on every CPU.
With no busy thread (no busy), CPUs go idle, idle CPUs steal at
their tick, and N of 4 or more occupy about as many CPUs as on
Linux by 100 ticks. What is left is the spread among peers: with
N = 8 the least share is about two thirds of Linux's, since a
queue that holds three of the eight keeps them; and the start, the
10-tick window, is slower than Linux's, the threads made on one CPU
and taken one a tick by the others.

2.2 Go (gospin: GOMAXPROCS = 4 goroutines spinning, then 8).
    case      G  tick   Linux       this kernel   no busy
                        occ  min    occ  min      occ  min
    gospin    4    10   3.69 0.81   0.97 0.00*    2.82 0.56*
    gospin    4   100   3.83 0.90   1.88 0.34     3.67 0.88
    gospin    4  1000   3.89 0.95   2.97 0.49     3.89 0.96
    gospin    8    10   3.87 0.32   1.02 0.00*    3.48 0.00*
    gospin    8   100   3.89 0.39   3.07 0.11     3.87 0.33
    gospin    8  1000   3.90 0.46   3.06 0.32     3.90 0.39
NumCPU and GOMAXPROCS are 4 on both (sched_getaffinity). This
kernel as built gives a Go program of four spinning goroutines
about three CPUs after 1000 ticks and less before, for the same
reason as 2.1. The runtime's Ms are made by clone on the creating
M's CPU and parked and woken by futex onto the waker's CPU (1.2),
so an M the runtime wakes to run a goroutine waits for its waker's
slice or an idle CPU's tick.

2.3 The pipe pair (a producer writing 4096-byte blocks, a consumer
reading, 1000 ticks). Kilobytes moved a tick, three boots: Linux
1177, 1250 and 1503; this kernel 104, 165 and 177; no busy 119, 131
and 139. About one eighth.
Both kernels end with the pair alternating, on Linux one CPU each
(sched_getcpu: each saw one CPU), here mostly one CPU at a time
and that CPU changing (the sampler: three of four vCPUs halted most
of the time with no busy thread). The rate's gap is not placement:
it is the same with and without the busy threads, and this
kernel's pipe holds PIPE_SIZE = 4096 bytes (files/pipe_prims.h)
where Linux's holds 65536, so a block here is a switch each way.

2.4 The storm, X12b's observation again. Not reproduced. storm.sh
booted this kernel with "storm" 80 times and without it 15 times
(the boot test's machine, its network device included) and timed
init's exercise from its first line to "init: done": with the storm
1.4 to 3.6 s, the median 1.8, none past twice the median; without,
1.6 to 2.4 s. X12b's three slow boots of 80 ran with the boot test's
wait as the limit on a machine running its own gate; here nothing
else ran. At X12b's rate no slow boot in 80 is about one chance in
twenty, so the rate here is lower, not shown to be zero. The
sampler cannot name init's processes in the kernel, where most of
the exercise is (system calls), so it says nothing of the fast
boots' placement either. What X12b saw at the monitor, init and
its seven children on one CPU, is 2.1's mechanism read from the
text: fork makes each child on its parent's CPU (1.1), and the
children leave it only when another CPU is idle at a tick (1.3);
the storm's waker, which polls each tick, and its 48 threads are
more work on CPUs the busy threads already keep from idling. Any
of (B), (C) with an idle CPU, or (D) below removes it; (B) does
whether or not a CPU is ever idle.


3. The design space
-------------------

The costs in the interrupts-off bound are read from its terms
(arch/x86_64/hal/intr_off_max.lean, whole3_live.lean): at n = 4,
INTR_OFF_MAX is 6 924 model steps, the pass 5 754 of it: sixteen
drain trips of TB 4 = 41 + 4 * CORE = 253 (4 048) and 1 706, which
holds five rounds of the pick, each RB 4 = 64 + 4 * CORE = 276
(1 380), with CORE = 53 a ticket's tenure. The bound
already budgets five rounds for every pass, the idle pass's
smp_online() + 1 at n = 4, so any placement work that a pass does
within five rounds costs the bound nothing.

(A) Placement at wake: sched_wake pushes onto an idle CPU's wake
list if one is idle, else its own as now. An idle word per CPU (or
one mask word) set by the idle loop before its halt and cleared
when it wakes, in sched.c; the wake reads it, chooses, and the
push and the IPI are those thread_create_on already makes. Masked
work: none added to any masked stretch (sched_wake runs with
preemption off and interrupts on; stub wakes keep this_ccb(), the
pinned threads' rule); the idle pass gains two stores, inside
SCHED_MAX's slack or 2 steps. New lock order: none (the push takes
no lock). Proofs: wakebatch's push is to any CPU's list already
(wakelist_push(t, d)) and "Wake lists are drained" is per list, so
no family moves; the word is a hint, a stale read lands the thread
where it lands today. A theorem it makes provable: Wakeup latency's
first sentence as written, given the word read idle (the push, then
IPI_MAX, then the pass). Fairness: none. Lending: the level is read
at the drain's enqueue on the target, as now. It does nothing for
threads that never sleep (2.1), and nothing while no CPU is idle.

(B) Placement at creation: make_runnable_here chooses a CPU, by
round robin over smp_online() or the idle word first, and makes
the thread runnable there by sched_stub_wake(t, d) with preemption
off, as thread_create_on does; pinned threads stay on the
creator's CPU. Masked work: less (make_runnable_here's masked
enqueue, one of INTR_OFF_MAX's heads, becomes a push with
preemption off; the head's term stays an upper bound). Lock order:
none. Proofs: none new; thread_create_on's path is the stub wake's,
already proved, and the drain enqueues it. Least loaded (a count
per queue) costs a word in runqueue2's sections (B, below). It
spreads spinners at once, as Linux's fork balance does (2.1's
10-tick window), and a level-1 thread made on a CPU that runs a
level-2 thread runs at that CPU's next pass (the IPI's
need-resched). It does nothing for a thread that yields back to a
loaded CPU later.

(C) Idle stealing from the longest queue. Today an idle CPU takes
the first head in the order cpu + 1, cpu + 2, ...; taking from the
longest wants a length per queue, a word written in runqueue2's
(runqueue3's) insert and take sections: two steps in a section
whose tenure CORE every lock wait counts n times, so CORE 53 to 55
and INTR_OFF_MAX about 3 % more at n = 4 (sixteen TB and five RB
each n * 2 steps larger, the waits of the callout segment besides),
or read without the lock as a hint: no section grows, a
round of the pass may pick a queue that has just shrunk. One lock
at a time as now: no new lock order, and runqueue3's "queued at the
level lent" is a statement of the insert, untouched by which CPU
pops. Theorem: idle work conservation (1.8), within the pass's five
rounds. It changes nothing while no CPU is idle.

(D) Pull by level: a CPU's pass, idle or not, looks at the other
stealable queues when its own best is worse than another head (the
current thread's level for a yield or a slice's end), and takes
that head only if it is better: loop.lean's round count
smp_online() + 1 for every pass and a pick that takes only a head
better than a level, a new entry of runqueue2 (and runqueue3) with
the same scan and one comparison more. Masked work: at most the
five rounds already budgeted, each one or two steps longer (about
+10 steps, 0.15 %); unlocked peeks at the heads first keep a busy
CPU from taking four locks a pass for nothing. Lock order: none
(one queue lock at a time). Proofs: loop.lean's program changes, so
whole3's family is ported (whole3_r's simulation, whole3_live's
ranks, loop_irq3, loop_ipi3, root_live3, root_fair3, loop_tso3 and
whole3_live_tso), and runqueue2 (and runqueue3, which G8o is
landing) gain the conditional pick with take_is_best's form for it.
Theorem: level conservation (1.8): a thread at level L on any
stealable queue waits no longer than TS + LIVE_MAX's terms while a
CPU runs a level worse than L, in steps of the CPUs waited on, of SC
and, by whole3_live_tso's lagging states, of x86-TSO. Lending: the
lent level is the queued level (runqueue3), so a lent holder is
pulled by a CPU running anything worse; this is the cross-CPU form
of "the holder runs at least at that priority". It fixes 2.1 at its
cause: the CPU running a busy thread pulls a spinner at its slice's
end.

(E) Periodic balancing among peers: a CPU whose queue is longer
than another's by two moves one thread there. Moving a RUNNABLE
thread is a new transition (RUNNABLE to WAKING under the source
queue's lock, then a push onto the target's wake list, the drain
enqueuing it there), in threads/thread.lean's state machine and
thread life's theorems, and in whole3's runnable_queued (a thread in
a move, as a requeue's agent is in whole3_qa). Done in a per-CPU
kernel thread with preemption off, nothing masked: no INTR_OFF_MAX
term; one queue lock and then a lock-free push, so no lock order;
the theorem is a bound on lag across CPUs, which neither kernel
promises and which is measured, not proved, in this family's
style. Lending: the target's drain enqueues at the thread's level.

(F) Affinity honoured. A mask of one CPU is a pinned thread on that
CPU (the pinned queue exists, and stealing reads stealable queues
only); the full mask is today's thread. Other masks need a check in
every steal and every placement (a word of the thread read in the
pick: a head not allowed on the thief is left, so the queue is
skipped, not searched). sched_setaffinity of one CPU moves the
thread at its next enqueue to that CPU's pinned queue (by a push
onto that CPU's wake list). The pinned queue is served before the
stealable one at any level (1.5), so a pinned user thread outranks
every stealable thread of its CPU, interrupt threads aside: a
policy change to INVARIANTS.md's "Policy keeps only interrupt
threads ... on pinned queues", and Starvation freedom's clause
already reads it. Masked work: none new. Go never sets affinity;
real-time programs do.

What the reference kernel does that these programs depend on, read
from the measurement and Linux 6.12's fair class: placement at
creation (wake_up_new_task's select_task_rq with SD_BALANCE_FORK:
the 10-tick window, every vCPU holding a spinner at once); idle
balancing (newidle and nohz) and periodic balancing at the tick
(the N = 8 and 16 shares, about equal); placement at wake to an
idle CPU near the waker (select_idle_sibling: Go's woken Ms, the
pipe pair on two CPUs). Real-time threads (SCHED_FIFO, SCHED_RR)
are placed and pulled by priority across CPUs (rt push and pull),
which is (D)'s statement for a class of its own. These probes
depend on the first three; nothing measured here needs Linux's
fairness across CPUs beyond (D) and (C).

The recommendation. (B) then (A), each a few lines of trusted C in
sched.c with no proof moved and no term of INTR_OFF_MAX grown, and
each with a judge both kernels agree on; then (D), the one that
gives a theorem worth having (level conservation, the cross-CPU
meaning of priority and of lending) inside the pass's budgeted
rounds, ported onto runqueue3 once G8o and G8p have landed so the
family is ported once; (F) for one-CPU masks with (D); (C) as a
hint read with (D), and (E) not until a program needs fairness
among peers across CPUs that (B), (C) and (D) do not give.


4. Grains
---------

Each judge is a program both kernels agree on in kind, run by
test/diff's harness (its "t: " lines are truth values the program
fixes, as t_gohello's are): for instance "four spinners occupy four
CPUs within K ticks: yes". The occupancy is test/sched's measure
(counts against the best single spinner's), printed as a yes or no
against a threshold that the reference kernel passes in every one of
ten boots.

sp2 (smaller model) Placement at creation, (B). make_runnable_here
chooses the next online CPU by a per-CPU counter (round robin, the
creator's own CPU last) for an unpinned thread and makes it
runnable there by sched_stub_wake with preemption off; pinned and
idle-loop paths unchanged. Trusted C in sched.c (its axiom line in
arch/x86_64/INVARIANTS.md); nothing emitted; nothing proved anew;
intr_off_max.lean's make_runnable_here head kept as a bound or
struck if no masked stretch is left there. INVARIANTS.md
(scheduler: "A thread's home", new; Wakeup latency unchanged).
Judge: user/t_spread_c (smaller than test/sched's): four spinning
threads, and four forked processes, each occupy at least 3.5 CPUs
in the window from 10 to 100 ticks; on both kernels "yes". Waits on
nothing; with the busy threads in the boot it passes only because
a level-1 thread placed on a busy CPU preempts there.

sp3 (smaller model) Placement at wake, (A). An idle word per CPU in
the CCB, stored by sched_idle_loop around its halt; sched_wake
chooses an idle CPU (the waker's own if it is idle, else the first
idle from cpu + 1), else its own. Trusted C in sched.c and ccb.h.
Wakeup latency's row restated: proved in its three stretches given
the word read idle; the race (two wakers, one idle CPU) named. The
"Stealing is atomic" row's BALANCE_MAX sentence corrected to what
is true today. Judge: a sleeper woken by a spinner of its own level
while two CPUs are idle runs within two ticks of the wake, on both
kernels "yes" (on this kernel today it waits for an idle CPU's tick
or the spinner's slice, five ticks). Needs sp6 (question 4) or a
boot with no busy threads to have an idle CPU to choose.

sp4 (larger model) Pull by level, (D), on runqueue3 after G8o and
G8p. loop.lean: smp_online() + 1 rounds for every pass, the rounds
after the first two a conditional pick; runqueue3: sched_pick_above
(the oldest head of the best level if better than a level given, as
sched_pick otherwise) with its conservation and take_is_best
theorems; whole3's family ported to the new loop (the twin
procedure of X12b: the new program, its simulation, the ranks with
the rounds' new bound, the TSO form); level conservation proved in
root_live3's form; SCHED_MAX restated and INTR_OFF_MAX read again
(expected within 1 % of 6 924; to be checked). Emitted: loop.c,
runqueue.c. Judge: four spinning threads beside the boot
exercise's busy threads occupy four CPUs within 20 ticks (two
slices and a tick), "yes" on both kernels (Linux has no busy
threads and passes); and the storm case's init exercise within its
plain boot's time in 20 boots of 20.

sp5 (smaller model) Affinity of one CPU and of all, (F):
sched_setaffinity with one online CPU pins the thread there (its
next enqueue is that CPU's pinned queue, by a push onto that CPU's
list if it is elsewhere), the full mask unpins, other masks EINVAL;
sched_getaffinity answers the pin. The policy sentence of "Pinned
thread" restated for user threads. Judge: t_affinity: a thread
pinned to CPU 2 reads getcpu (309, added: the CPU from the CCB) as
2 after a hundred yields, on both kernels; a mask of two CPUs is
EINVAL here and accepted on Linux, so that line is the program's
own "t: two-CPU mask refused or honoured". Waits on sp2 only for
its probe.

sp6 (smaller model) The boot exercise's busy threads off under
"init=" (question 4): the six "A" to "F" made only when no init=
names a program, so the differential programs and the probes run
on a machine with idle CPUs, as on the reference kernel. Trusted C
in start.c; the boot test's cases that read the busy threads' lines
keep their boot. Judge: test/sched's t_spread under init= reads
four CPUs occupied by 100 ticks (no busy above). Smallest of all
and changes no scheduler line; listed after the scheduler grains
because it hides 2.1 rather than mending it.

sp7 (larger model) Idle work conservation, proved of today's loop
(1.8's first statement): the idle CPU's tick and its five rounds as
a ranking in whole3_live's form. No text changes. Can go before or
after sp4; after sp4 it is a corollary of level conservation with
idle's level 3 the worst.

(E) is not cut: no measured program needs it.


5. Questions for the owner
--------------------------

(1) Work conservation: a guarantee proved, or a property measured?
Recommended: proved in two forms, idle (sp7) and by level (sp4),
in the families' SC and TSO forms; balance among peers measured
only (test/sched), as Linux promises none either.

(2) May INTR_OFF_MAX grow for placement, and by how much?
Recommended: no growth is needed for sp2, sp3, sp4 or sp5 (each
stays within the pass's five budgeted rounds, sp4 by about 10 steps
of 6 924); set the rule that placement work stays within the
pass's rounds and anything that holds two queues (balancing) runs
unmasked in a thread.

(3) Real-time threads: pinned and exempt from balancing? Recommended:
yes. A real-time thread is a pinned thread (sched_setaffinity of one
CPU, sp5), never stolen or pulled, served before the stealable
queue; a real-time class of its own (SCHED_FIFO) with level 0 or a
fifth level is a later question, with (D)'s pull among its own
class as Linux's rt push and pull.

(4) The boot exercise's six busy threads (level 2, never idle) run
on every boot, init= included, so every program here runs on a
machine with no idle CPU. Keep them under init=? Recommended: off
under init= (sp6), after sp4 lands so that sp4's judge runs beside
them; on in the default boot, where they keep the level question
honest.

(5) The order: creation placement (sp2) first, small and with no
proof, or pull by level (sp4) first? Recommended: sp2, then sp3
and sp6, then sp4 once runqueue3 is on main and G8p's switch is in,
so whole3 is ported once.

(6) Affinity: one CPU or all CPUs only at first? Recommended: yes,
other masks EINVAL, and getcpu (309) added for the judge; Go and
musl ask only sched_getaffinity, and Linux's real-time users pin to
one CPU.
