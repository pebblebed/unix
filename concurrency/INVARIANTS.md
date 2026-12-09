Concurrency invariants.

The kernel is preemptible and reentrant by default, and interrupts run
as threads woken by stubs. This file is where those decisions become
rules. There are two kinds of lock. Adaptive locks guard everything
above the scheduler core; holders are preemptible and waiters lend
them priority. Core locks guard the scheduler's own structures, which
a blocking waiter has to touch and so cannot block on; holders run
with preemption off for a bounded, provable number of steps. Stubs
take no locks at all.


Definitions
-----------

Interrupt context: the state of a CPU while it runs a stub. Interrupts
are masked, the current thread is whatever was interrupted, and that
thread's locks are held by it, not by the stub. There are two contexts
in the kernel, interrupt and thread; there are no levels.

Masked: interrupts disabled on the current CPU. The primitives are
intr_disable, which masks and returns the previous state, and intr_set,
which restores it; see arch/x86_64/hal/intr.lean for the model and
proofs of their nesting.

Scheduler core: the run queues, the wake lists, the wait queues of
adaptive locks and condition variables, and per-thread scheduling
state. The set of structures a thread touches in order to block or to
be made runnable.

Core lock: a ticket spin lock. Acquiring it disables preemption on the
current CPU; releasing it re-enables preemption and enters the
scheduler if need-resched was set meanwhile. Interrupts stay unmasked
unless the lock is also declared masking, which is allowed only for a
structure a stub writes; the goal is that no such lock exists. The
critical section of any core lock is at most CORE_MAX instructions.
Core locks guard the scheduler core and nothing else.

Sleep queue: a queue of blocked threads keyed by wait channel, under a
core lock of class sleepq. The structure a thread blocks on, for an
adaptive lock or a condition variable; held in a turnstile (below).
Its lock is the one lock held across a context switch: the blocker
acquires it, tests, inserts itself and switches without releasing it,
and the thread switched to releases it after publishing the block
(scheduler/INVARIANTS.md, "Switches publish late"). While a thread sleeps, its sleep queue's
lock is its thread lock: whoever holds it sees that thread's state
and what it is blocked on unchanged. The blocker records the lock's
index in ccb.block_lock before schedule(SCHED_BLOCK); sched_finish
(scheduler/loop.c) clears the slot and serves the lock with
corelock_serve, the release's lock half, after the BLOCKED store. The
scheduler stores the preemption count 1 on entry rather than counting,
so the blocker's reference becomes the scheduler's. The locks are the
table in scheduler/sleepq.h and the queues are scheduler/sleepq.c
(emitted from scheduler/sleepq.lean, PLAN.md decision 12): one
doubly linked FIFO per lock, each thread carrying its channel, with
the wait
in the futex's shape for every client, a word compared under the
lock with the value the caller saw, so a waker that stores to the
word and then wakes under the lock cannot be missed. A wait ends by
a wake, by the thread's callout or by a signal's sender, the last
two through a kick: the kicker sets the thread's mark by a
read-modify-write and then reads the lock index the thread
published, again if a requeue moved the thread between its read and
the lock (a requeue moves a thread only having read its mark clear
under the lock, and ends the wait of one whose mark is set, so that
is once at most after the mark), and takes the thread off only if a
mark is still set (a
later wait clears it, so a kick for an ended wait leaves the next
alone); the sleeper publishes its index by a read-modify-write under
the lock and then reads the mark; so at least one sees the other (the
one store-load pair, each side's store a read-modify-write, which
drains the store buffer before the load). Proved for any number of
CPUs under sequential consistency (scheduler/sleepq_inv.lean) and
under x86-TSO (scheduler/sleepq_tso.lean: every TSO-reachable state
has an SC-reachable drained view, and memory itself is always the
memory of an SC-reachable state): the lists are well formed and a
queued thread's index names its list; every wake finds its thread
BLOCKED; a queued thread whose mark is set has a kick in flight for
it; a wait returns a reason, never 0. The TSO form rests on one
discipline: a thread's list words, its channel included, are written
only by the holder of the lock its index names, or while its index
names none. The turnstiles' chains take the locks directly and
keep their own queues; the thread groups' channels, nanosleep and
the futexes are clients of the queues (PLAN.md, "Blocking across
CPUs", decisions 12 and 15). Two sleepq locks are nested only by a
requeue, in index order.

Turnstile: the sleep queue of one contended lock, plus the lock it
belongs to, a head and a tail for each priority level and a count
of its waiters (the lending record's inheritor is the lock's,
"Lending record"). Every
thread owns one, allocated with it; a
lock names its active turnstile in one word and has none until a
thread blocks on it and donates its own; later blockers keep theirs,
and a woken thread takes the next best's turnstile, whose own
becomes the lock's. SINCE THE LENDING SWITCH (PEB-1099, 2026-12-04)
the emitted turnstile is the queue by level, in
concurrency/lendlock2.c from lendlock2.lean: the best level is
woken first, the oldest at that level. The first-in-first-out
turnstile the kernel linked until then (turnstile.lean, PLAN.md,
G8r) is a model, and the theorems of it below are of nothing the
kernel runs ("The adaptive lock's contract", WHAT THE SWITCH
WEAKENS, (4), names what stands of the kernel's). lendlock.lean,
the first lending listing, is a model too ("Priority is lent",
below). Proved of lendlock.lean's
listing, a model that emits nothing
(concurrency/lendlock_inv.lean and lendlock_step.lean, under SC;
PLAN.md, "G8a"): mutual_exclusion (no two threads have one
lock in hand, from a winning compare-and-swap to the release's
exchange), release_by_owner, owner_on_stack (an owner word names a
thread only while the lock is on that thread's stack of held locks,
or just won), chain_exclusive (one holder to a chain lock, the
walk's hops included), two_chains (a CPU holds two chain locks at
most, one of them its own lock's), no_self_wait (a CPU that waits
for a chain it holds is not served) and flag_under_chain (the
lock's flag is set from the blocker's second compare-and-swap to
the end of turnstile_block's chain section: the half of
waiters_flagged that reads no queue). And of its queue (PLAN.md,
"G8b"; concurrency/lendlock_view.lean, lendlock_view_step.lean,
lendlock_lists.lean; on at most MAX_CPUS CPUs, the kernel's eight,
scheduler/ccb.h, under SC; every lending theorem below is of the
same bound, `n ≤ MAX_CPUS`, and four CPUs until G8k): every state
the listing reaches is seen as a state turnstile2.lean's program
reaches, two agents of that program to a CPU, the thread and one
that makes the walk's moves, the queue's nine words the same in
both (view_reach), so that family's invariant holds of what is seen
(view_inv); from it wake_finds_blocked (the wake's compare-and-swap
finds its thread BLOCKED) and queue_lists (each level of each
turnstile a list by its links, without repeats, no thread on two);
and on the view (concurrency/lendlock_flag.lean) waiters_flagged
past the fast path (while a thread's `on` word names a lock the
lock's flag is set, so that lock's release takes the chain) and
flag_while_lends (while a lock's record lends its flag is set).
Under x86-TSO (PLAN.md, "G8j"; concurrency/lendlock_tso.lean, on
lendlock_tso_scan.lean; on at most MAX_CPUS CPUs): the drained view of
every state the listing reaches under x86-TSO is a state it reaches
under SC (lendlock_view_tso, by model/DRF.lean's drf_tso_foot), so
every theorem above holds of it (mutual_exclusion_tso to
flag_while_lends_tso; sc_to_tso carries any later one in a line).
The footprint: a CPU may have pending only the words it claims, the
`lts` word of a lock whose chain it holds, the thread and turnstile
words of that lock's sleepers and turnstile, those of the thread its
wake unlinked, and its own `blk`, which no instruction reads; two
CPUs' claims are apart because a chain has one holder
(`Chains.one`), shown through the view as two agents' claims of
turnstile2.lean's program (turnstile2_tso.lean's nf_apart).
And the sleeper's side (PLAN.md, "G8c"; concurrency/
lendlock_sleep.lean, lendlock_quiet.lean; the same bound): woke and
asleep_above (a thread's `on` word names a lock only inside its
block, from the exchange to the end of the sleep loop, and then its
own lock), sleep_st and st_on (asleep and named, a thread is
BLOCKED; read as not BLOCKED, it is not, and is named by nothing),
popped (a thread a release has popped is in its sleep loop on the
releaser's lock, BLOCKED, until the wake; its `on` clear from the
release's clear), and quiet_queue (of a lock whose chain no CPU
holds: the best level is the least a sleeper says and its head's;
the threads that name the lock are exactly those queued on its
turnstile, at the levels they say, BLOCKED; the count, tails,
back links and the turnstile's mark agree). And the queue's order
(PLAN.md, "G8i"; concurrency/lendlock_place.lean, lendlock_fifo.lean,
lendlock_move.lean, lendlock_wake.lean, lendlock_trace.lean; the same
bound): pop_first (the wake's head store takes the first of the
lock's waiters, best level first, in order within a level),
place_step (a step puts a thread before a sleeper only by linking it
into a better level of the lock; a pop takes a thread of a better
level if there is one, else the head of the sleeper's), enrol_last
and move_last (a link is at the back of its level), leaves_by (a
sleeper leaves its level only taken first by a pop or moved by the
walk) and move_better (a move is to a better level); so wake_order
(a sleeper at place p of level q, r threads on better levels, is
popped within p + r + 1 pops of its lock and one more for each
arrival at a better level meanwhile), wake_order_level (within
p + 1 pops of its own level, whatever arrives) and woken_within
(while it waits, at most p + r + 1 + a + n releases of the lock are
begun, a the arrivals at better levels, n the CPUs: a release begun
while it waits reaches its pop, flight_keep). Nothing bounds a: a
priority queue lets a worse sleeper be overtaken for ever, and
lending does not change that. And view_run: a run of the listing is
a run of turnstile2.lean's program with the pops in the same order.
And the liveness bound (PLAN.md, "G8m"; concurrency/
lendlock_rank.lean, lendlock_bound.lean; the same bound, under SC,
counted as model/Progress.lean counts, in steps of the CPUs waited
on): tenure_bounded (while a CPU holds chain b, the walk and its
hops in the section, or has the ticket being served there, the CPUs
it waits on take at most LEND_SECTION_MAX n b = LEND_OWN * (n + 1) ^
(NLOCKS - b) steps between them: a tenure waits only for chains
above its own, behind at most n holders each), wait_bounded (while
it waits unserved for chain b, at most LEND_WAIT n b = n *
LEND_SECTION_MAX n b), pop_bounded (a releaser, from the serve of
its ticket to its release of the chain, takes at most LEND_POP
steps, all its own), move_bounded (the walk's move is at most
LEND_MOVE steps of the mover) and wake_bounded (from a releaser's
clear of the owner word of lock b to its wake's compare-and-swap,
at most LEND_WAIT n b + LEND_POP: the FIFO's wake_bounded, of a
release begun); under them rank_step (no step raises a busy CPU's
rank and a step of a CPU it waits on lowers it), rank_le,
tickets_held (every ticket from the one being served is held, by a
waiter or the chain's holder) and awaited_exists (a busy CPU waits
on some CPU that is not waiting unserved). And woken_within_best: a
sleeper at place p of the best level waits through at most p + 1 +
n releases, whatever arrives. Not in these: that the lock is
released (the caller's, as in woken_within), a holder's section and
its stretch off its CPU, a releaser preempted between its clear and
its chain, and the order across a move as one theorem.
And whom a record may lend to, and the order (PLAN.md, "G8d";
concurrency/lendlock_cand.lean, lendlock_order.lean; the same
bound): owner_pinned and lends_to_cand (the thread a walker has read
at the lock it stands at, under that lock's chain, and the thread a
lock's record lends to, is a candidate of the lock: its owner, or a
releaser between its clear of the owner word and its lend_return
that has not read the flag as clear, or a thread in transit, popped,
woken, trying the lock again or enrolled again and not yet through
its own lend_return), cand_slow (such a releaser reads the flag as
set: it goes to the chain and gives back), lock_order (a CPU waits
for a chain lock only while every chain lock it holds has a lower
index), two_chains_ascend (of two held, the lower is the CPU's own
lock's), hop_bound and hop_ascends (a walk stands at or above its
own lock and moves only upward).
And the levels (PLAN.md, "G8e"; concurrency/lendlock_level.lean; the
same bound): level_covers (a record that lends, lends at least the
level of every thread enrolled on its lock and past its store of
its level, except while a CPU is in one of two windows for the lock,
both inside the lock's chain section: a blocker from its store of
its level to its walk's start, or a walker that stands at the lock
and has not finished lending there; a walker that has raised a
sleeper of the lock and does not yet stand at it), level_quiet (so
of every lock whose chain no CPU holds), pop_takes_best (the thread
a release pops, from the end of the pop's scan to its clear of the
thread's `on` word, is enrolled on the lock at a level at least as
good as every thread's enrolled on it), walk_scanned and
release_scanned (the level a walk or a release is about to lend is
at least as good as the level of every thread enrolled on the lock).
And what a walk and a release
leave lent, and that it is counted (PLAN.md, "G8f"; concurrency/
lendlock_cover.lean, lendlock_count.lean, lendlock_none.lean,
lendlock_busy.lean, lendlock_whole.lean; the same bound): hop_lends
(done with lend_inherit at the lock it stands at, and while it holds
that lock's chain, the lock's record lends to the thread the walk
read there, at the walk's level or better), second_inherit_accepts
(one refusal to a hop), own_lent (the blocker's own lock stays lent,
at its own level or better, to its sleep, but for a walk that found
it free and lending to nobody) and release_lends (a release that
lent to the thread it popped leaves the record lending to it);
lend_counts (a thread's count at a level is what was given back, the
records that lend it that level and the CPUs between a count and its
words), so lends_counted (a record that lends is counted at every
instant), epri_covers (the effective priority read off the counts is
at least the level of every record that lends to the thread),
hop_covers, counted_attained and counts_exact (with no chain lock
held the count is the records that lend, exactly); enrolled_queued
and scan_finds (a release that finds no turnstile, pops the last
sleeper or finds no level in its second scan leaves nobody enrolled:
read from the view of the queue, and from the scan's loop invariant,
which holds across other CPUs' stores by the footprint of
lendlock_tso.lean); lends_or_busy (a lock with a thread enrolled on
it has a record that lends, or a releaser of it between its clear of
the owner word and the lock's chain lock, bound for the chain, or a
CPU holding its chain in a window: a blocker not yet at its walk, a
walk standing there that has not lent, a releaser that has not lent
to the thread it popped) and quiet_lends (so with no chain lock held
on it and no releaser of it clearing, sleepers mean the record
lends); and cover_lent (then the thread lent to has an effective
priority at least as good as the level lent) and cover_whole (so,
with level_quiet above, at least as good as every sleeper's level:
the cover with no chain lock held, whole). A
releaser on the release's fast path (the flag read as clear) is not
clearing: nothing rests on it, since a lock a blocker or a walker
holds the chain of, or a thread is enrolled on, is flagged.
And the walk's hop (PLAN.md, "G8g"; concurrency/lendlock_lends.lean;
the same bound, under SC and of the drained view under x86-TSO):
lent_queued (a thread that a lock's record lends to and that is
itself enrolled on a lock, past the store of its level, is queued
there at least as well as what it is lent, whenever no walker that
lent to it at the first lock is on its way to raise it: past its
lend, or past its read of where the thread sleeps with the thread
still enrolled there and its enrolment count as the walker read it)
and hop_travels (so, with level_quiet, the level of a thread
enrolled on the first lock has gone one lock up the chain). And
the other direction, in the form that is true (PLAN.md, "G8h";
concurrency/lendlock_exact.lean, on lendlock_warr_step.lean,
lendlock_warr.lean, lendlock_hopn.lean and lendlock_epoch.lean; the
same bound): e1_run (a thread enrolled on a lock and past the store
of its level is queued at its base level or at a level some record
lends it now, unless a lender is between its count of a loan to it
and its record's words, or a walker that lent to it has not yet
raised it and it is queued no better than every such level: of
every thread no waive has taken a loan from since it enrolled) and
e1_unwaived (so of every thread, at the end of a run that has left
none so marked). The marks are a run's history: a walker's
lend_waive marks the thread whose loan it takes; a thread's own
enrolment clears its mark, unless a walker stands between a waive of
a loan to it and that waive's count. Of a marked thread this
promises nothing: it may sleep at a level better than its base and
than every level a record lends it, with no lender counting for it
and no walker on its way to it, until it is popped or raised; what
is above (the cover, the order, mutual exclusion) is promised of it
as of any thread. The walk's waive on a stale read of the owner is
the cause, as in the walk's own model ("Priority is lent", below),
and is left as it is by the owner's ruling of 2026-11-15. Under it:
whop_reach (a record lending to an enrolled thread has that thread
not yet past the record's level in the scan of its own counts, or
queued at least as well, or a walker that lent to it on its way to
raise it, the thread's enrolment count as that walker read it),
ep_reach (a walker's reading of that count is not ahead of it, and
is the count from the walk's comparison to the end of its move) and
wmoveup_reach (the walk moves a sleeper only to a better level).
Assumed, and needed for this alone: the enrolment count, a natural
number in the listing and a 64-bit word in the C, does not wrap, so
that a reading equal to the count means no enrolment since
(lendlock_exact.lean's header says which clause rests on it). Under
x86-TSO (e1_run_tso): the drained view is the end of an SC run
whose marks give E1 of its unmarked threads. Of a marked thread
that program's executions (concurrency/lendlock_sim.py) show
nothing either: no random run there marks a sleeper. The lock's
chain,
chosen by its class and within the
class by its address, names the sleepq lock that guards its
turnstile (PLAN.md, "Wait queues"); chain indexes ascend with the
classes in LOCKORDER's order (adaptive.h, enum adaptive_class), so
the chains of a thread asleep on one lock while holding another
ascend as the ranks do.
Proved in concurrency/turnstile.lean and turnstile_step.lean, of the
PREVIOUS turnstile (emitted as turnstile.c until the lending switch;
not the kernel's since): fifos (every lock's turnstile holds a
`tnext` chain
from its head, without repeats, of threads blocked on that lock or
appending themselves under the chain lock; a thread is on at most one
FIFO; read with no window open, the count is the FIFO's length and the
tail word names its last member), ownership (turnstile ownership is
one to one among live threads but for the swap instruction, and a
thread's turnstile is a live thread's), active_named (a lock's
turnstile is marked with the lock, and one no lock names is empty and
unmarked), wake_finds_blocked and chain_exclusive, under SC and under
x86-TSO. The thread a wake pops is asleep in its block, BLOCKED, on
no FIFO and in no other waker's hand, and a thread on a FIFO is in
its own block (concurrency/turnstile_wakers.lean, wake_takes_one and
queued_in_block, under SC): the shape the thread lifetime theorem
takes a wake in (threads/INVARIANTS.md, Relies; of the kernel's
turnstile since the switch that shape is lendlock2_sleep.lean's
`popped` and `asleep_above`, under SC on at most 8 CPUs, which do
not say in one statement that no other waker has the thread in
hand). The FIFO is a queue (concurrency/turnstile_fifo.lean, under
SC): a blocker's store appends its thread at the tail (enrol_last),
a wake's takes the head (pop_head), no other instruction changes any
lock's FIFO (fifo_step), and so a sleeper at position p is taken
within p + 1 pops of its lock and leaves the FIFO in no other way
(wake_order, leaves_by_pop). The FIFO's words are plain stores under the chain lock,
outside the all-RMW reduction; concurrency/turnstile_tso.lean carries
the theorems through the footprint form of the data-race-freedom
theorem (model/DRF.lean, `drf_tso_foot`; a chain lock per chain, named
by a local): every TSO-reachable state has an SC-reachable view, memory
with every store buffer drained, so fifos, ownership and active_named
(`fifos_tso`, `ownership_tso`, `active_named_tso`) hold of the drained
memory with the CPUs' own pcs and locals, and chain_exclusive and
wake_finds_blocked hold of the state itself. A CPU outside the block
path's store window (pcs 21 to 35) and the wake path's (52 to 64)
has nothing buffered. The theorems say nothing of what a reader sees in
`T.g` of a word inside a window; none outside the section reads one.

Lending record: what a thread has been lent, counted (PLAN.md,
"Lending", (a)). A lock names its inheritor and the level it lends,
under its chain lock, which the callers hold. The two words are the
lock's own (struct adaptive, since PEB-1099's first piece,
2026-12-04; every lock is two words larger) and not its turnstile's,
which comes and goes with the sleepers: the lending lock's
statements index the record by the lock (concurrency/lendlock2.lean,
`ts := l`), and lend.c's parameter, still named `ts`, is the lock.
lend.lean and the lines below say "turnstile" for the record, its
name when they were written; no statement of lend.lean moved. A thread
carries two words for each priority level: how many times a
turnstile began to lend it that level, and how many times one
stopped. Each only grows, by one atomic add, so turnstiles on
different chains move one thread's counts with no lock between
them; the thread is lent a level while the two differ. (One count
moved up and down is what was decided; the pair is that count in a
language with an atomic add and no atomic subtract.)
lend_inherit(ts, t, p) has `ts` lend level p to t: counted, then
recorded, if it lent to nobody; raised, the new level counted before
the old is given back, if it lent to t at a lower one; refused if it
lends to another thread. lend_waive(ts) clears the inheritor and
then gives the level back. lend_return(ts, t) does that if the
inheritor is t and nothing otherwise: it is the releaser's, which
cleared the lock's owner word before it took the chain lock, so that
by then the lock may have a new owner and the turnstile lend to it;
lend_waive there would stop the new owner's loan with its sleepers
still asleep (concurrency/lend_return_sim.py runs the schedule, and
with --waive shows the failure). Proved in concurrency/lend.lean, emitted
as lend.c, under SC and (every write being a read-modify-write)
under x86-TSO: a thread's count at a level is the turnstiles whose
words say they lend it that level, and those whose count is ahead of
their words for an instruction or two (lent_counts); so a turnstile
whose words say it lends is counted at every instant (lent_covers:
never less than is lent), and a count that stands has a turnstile
behind it (lent_attained). The effective priority read off one
memory, the highest level below the base whose count stands or else
the base, is therefore at least every level lent and at least the
base (epri_covers), and is the base or a level some turnstile is
behind (epri_attained). That is of one memory, and no code reads
one memory: lend_epri(t, b), emitted from the same module, reads the
counts a word at a time with no lock while turnstiles on any chain
add to them. It is not a snapshot, and need not return what any
instant's memory said. What it does return
(concurrency/lend_scan.lean, scan_bounds, scan_covers; under SC and,
the program having no plain store, x86-TSO): the base, or a level
that was lent to t at some instant of the scan, so never better
than the truth at some instant; and every level above the result
was at some instant of the scan not lent, so a level lent from the
scan's first instruction to its last is at or below the result,
never worse than what held throughout. Both rest on reading `back`
before `lent` at each level: the counts only grow and `back` never
passes `lent`, so a level lent when `back` is read reads different,
and a pair that reads different had a lending standing between the
reads (lent_between); read in the other order, a level lent
throughout by two lendings in turn can read equal
(concurrency/lend_scan_sim.py shows it). Assumed of the callers, none of which exists
yet: operations on one turnstile are serialised by its chain lock,
the inheritor is a thread whose record is not recycled while a
turnstile lends to it, and a level is below NPRIO. Not proved here:
what a scan of the counts returns while they move, which is its
caller's (the requeue); that a level is a sleeper's effective
priority; and the walk through a holder that is itself asleep
("Priority is lent").

Adaptive lock: a mutual-exclusion lock whose holder is preemptible. A
thread that finds it held spins while the holder is running on some
CPU, and blocks otherwise. Blocking lends the waiter's priority to
the holder since the lending switch (Linear PEB-1099, 2026-12-04;
"Priority is lent"): the kernel's lock is concurrency/lendlock2.c,
emitted from lendlock2.lean, and the lock it linked before
(adaptive.lean's, which did not lend) is a model ("The adaptive
lock's contract", THE KERNEL'S BODIES SINCE THE LENDING SWITCH,
says what that weakens). Never
taken in interrupt context, while masked, or while holding a core
lock: the Guarantee "No lock above the core is touched masked",
below, says what proves, what checks and what asserts it. Taken
only by a thread: the owner word is the holder's thread id and
THREAD_NONE is "free" (threads/thread.h: a thread is never null), so
a caller before the scheduler is up, whose ccb.current is still
THREAD_NONE, would take the lock and leave it looking free. adaptive.lean assumes
it (every CPU's thread is cpu + 1); the C relies on it. What a
caller holds and has is one page, "The adaptive lock's contract",
below. To a client's
proof the lock is its specification (concurrency/adaptive_spec.lean):
acquire is a CAS loop on the owner word, release the exchange to
THREAD_NONE, and the lock's other words are private to it; a client
that inlines the real bodies proves against the specification and
transfers by model/Refine.lean (by the contract, model/Call.lean,
where it has been moved to it). Mutual exclusion of its sections
is the lock's theorem for a client that declares them
(`Sections.mutex`), and its own eighteen-instruction clause where
it has not.

Condition variable: a wait queue paired, at every use, with one
adaptive lock. Waiting releases the lock and blocks atomically with
respect to signalers holding that lock.

Wake list: a per-CPU, push-only list of threads, intrusive through a
link word in the thread, drained by its CPU in batches. The only
structure a stub writes. Pushing is one atomic exchange on the head,
bracketed by two plain stores to the pushed thread's link: PENDING
before the exchange, the old head after it. Draining is the owning
CPU's scheduler's, masked, once a pass (scheduler/wakebatch.lean,
emitted as wakelist.c; PLAN.md, X12b): an atomic exchange takes the
remainder the CPU's last pass left (ccb.wake_rest), or, when there
is none, a second takes the whole list; the drain walks at most
DRAIN_BATCH threads of the private chain it received, waiting on any
link that still reads PENDING, stores the chain's rest as the
remainder by a third exchange, and asks for another pass
(wakelist_rearm, the reschedule interrupt to its own CPU) when it
left a remainder or began with one. A remainder is a wake list that
only its CPU's drain reads or writes. The wait on a link is for one
store by one CPU (scheduler/wakebatch.lean, pending_has_linker;
under x86-TSO for that store and its flush from the CPU's buffer,
wakebatch_tso.lean, spin_waits_tso), so a push is made only from a
stub or with preemption disabled. A thread on a wake list, a
remainder or a drainer's chain is in the "waking" state of the root
conservation guarantee.

Pending flag: a word, written by a stub and read by its interrupt
thread, that records that an interrupt has arrived and has not yet
been handled. See the handoff protocol below.

Cross-call: a request by one CPU (the initiator) that a set of other
CPUs (the targets) each run a given handler, in interrupt context,
and acknowledge. Synchronous: the initiator waits for every
acknowledgement before continuing. The request record lives on the
initiator's stack; there are no asynchronous cross-calls.

Cross-call mailbox: a per-CPU, push-only, drain-all list of pending
cross-call requests, on the CCB's remote-written line (ccb.xcall_head),
written by initiators with an atomic exchange and drained by the
target's cross-call stub (or by the target itself while it waits on a
cross-call of its own) with an atomic exchange. A request carries one
link per CPU, so the same request is on every target's mailbox at
once; the push and the drain are the wake list's protocol over the
target's link (its drain the whole chain, with no batch), with
interrupts masked from the push's exchange to its link's store, and
a waiting initiator's drain masked from its exchange to the end of
the chain it took (concurrency/xcall2.lean, emitted as
xcall.c).

Cross-call handler: one of the functions enumerated in
arch/<arch>/INVARIANTS.md (concurrency/xcall.h, `enum xcall_op`),
given the request's two argument words. Bounded, takes no lock,
blocks nowhere, initiates no cross-call.

Base priority: a thread's priority as assigned by policy.

Effective priority: the higher of a thread's base priority and the
effective priorities of the threads that lend to it: those asleep on
a turnstile whose inheritor it is ("Priority is lent"). The scheduler
dispatches on effective priority, always.

Lock class: a statically declared kind of lock, with a layer, a rank
within the layer, a kind (core or adaptive), and a section bound. Every
lock instance belongs to exactly one class. Classes are registered in
LOCKORDER in this directory, which is the single source of truth.

Layer: a tier of the system, ordered from the system call interface
down to the hardware. The order of layers is the order of
directories in LOCKORDER.

Guard: the lock, context, or discipline named at a shared datum's
declaration as the thing that protects it. Every shared datum has
exactly one guard. "Discipline" covers the cases where no lock is
used: per-CPU data guarded by preemption being disabled, immutable
after publication, owned by a single thread, a pending flag, or a wake
list.


Relies
------

The architecture provides atomic compare-and-swap, atomic exchange,
and load-acquire / store-release on naturally aligned words, and a way
to mask and unmask interrupts on the current CPU. (arch/INVARIANTS.md)

The architecture's memory model is at least as strong as release /
acquire. Code in this tree assumes nothing stronger, and in particular
does not assume sequential consistency for plain loads and stores.
(arch/INVARIANTS.md)

The HAL runs every stub with interrupts masked, on the interrupted
context, and honours need-resched on return. (arch/INVARIANTS.md)

The scheduler provides a stub wake that is safe to call from interrupt
context, dispatches on effective priority, and drains a batch of its
wake list on every entry, asking for another entry while threads are
left. (scheduler/INVARIANTS.md, "Wake lists are drained")

The HAL can send an IPI to one CPU, to a set, or to all but the
sender, on each of the reschedule, cross-call and stop vectors, within
IPI_MAX; the cross-call stub drains the mailbox. (arch/INVARIANTS.md)


Guarantees
----------

Every shared datum has a guard, and every access to it holds the guard.
This is the whole of the data-race rule. It is checked by reading the
declaration, not by running the code.

Mutual exclusion. At most one owner holds a core or adaptive lock at
a time, and only the owner releases it. An adaptive lock is owned by
a thread. A core lock is owned by the CPU that acquired it, since its
holder has preemption off; it is released on that CPU, by the same
thread except for the sleepq lock, which the thread switched to
releases after the switch. For the core lock this is
corelock.lean; the run queue inlines that lock's program and re-proves
exclusion for its per-queue instances (runqueue3_thm.lean,
lock_exclusive, of the kernel's run queue; runqueue2_thm.lean of
the one before), which is how a proved module composes with the
lock it takes; the
adaptive lock does the same for the chain locks (adaptive.lean,
chain_exclusive) and proves its own exclusion over the owner word
(mutual_exclusion), under SC and under x86-TSO. adaptive.lean's
turnstile is abstract; of the lock with the lending turnstile's
real bodies (concurrency/lendlock.lean, a model that emits nothing
since G8r) both are lendlock_step.lean's mutual_exclusion and
chain_exclusive, under SC. OF THE KERNEL'S ADAPTIVE LOCK SINCE THE
LENDING SWITCH (PEB-1099) the two are lendlock2_step.lean's
mutual_exclusion and chain_exclusive, with release_by_owner and
two_chains, UNDER SEQUENTIAL CONSISTENCY ONLY: adaptive.lean's
x86-TSO forms are of the previous lock (PEB-1140).

The agent is a CPU in the models and a thread in the C. The models
here name the agent by its CPU (`self` is `current[me]`), and the
emitted C is right only where the code cannot move to another CPU
between reading the CPU and using what it read, or where what it
keeps is the thread. adaptive_acquire takes `self` from thread_self()
(the two loads under one mask, threads/thread_prims.h) and reads the
CPU's block nowhere else: `me` is assigned for the model's sake and
read by no emitted line. turnstile_block reads `current` and stores
`block_lock` with the chain's core lock held, so preemption is off.
lend.c and scheduler/runqueue.c read nothing through the CPU: the
queue and the thread are arguments. preempt_disable and
preempt_enable (corelock_prims.h, trusted) change the CPU's count
under a mask of their own. preempt_disable's is two loads and a store
(the CPU's index, movq %gs:0; the count's load and its store, which
the compiler may make one add to memory), no loop and no wait, by
reading; corelock.lean has preempt_* as prims of no effect, so no
theorem counts it (PLAN.md, X10's row 23). The table of every such
read in the tree is threads/INVARIANTS.md, "Reading the CPU's
block".

Who holds what. A stub holds nothing. The idle thread holds core locks
only, and never blocks; the one exception is the boot CPU's idle
context before any other CPU runs, which takes adaptive locks
uncontended to fill the thread and stack caches (threads/
thread_alloc.c, vm/kstack.c). Any other thread may hold either kind.
Holding a core lock, a thread takes no adaptive lock, issues no
cross-call ("Cross-calls", below) and does not
block, with one exception: a thread blocks holding exactly its sleep
queue's lock and no other lock, and the thread switched to releases
it.

Rank order. A thread holding a lock of class A takes a lock of class B
only if B is in a lower layer than A, or in the same layer with a
higher rank. For per-CPU instances of one class, the thread takes them
in ascending CPU id. The scheduler layer's core classes are leaves
(the owner, 2026-11-15; LOCKORDER): below every lock of every layer,
taken on a holder's behalf by a preemption, a block or a wake, and
nothing but each other taken under them, so they do not count
against what the preempted or blocking thread holds. Hence the
held-lock set of any thread is a chain
in a fixed order, and no cycle of waiting exists. Code in a lower layer
never calls up into a higher layer while holding a lock; an upward
callback is made after release. In Lean-emitted code the rank order is
a theorem over the program text. For the adaptive classes it is also
checked at run time, on every acquire from emitted and trusted C
alike, by concurrency/lockorder.c (permanent since PEB-1129): each thread
keeps the set of classes it holds, and taking a class at or before
one held, or the other of kva and space, panics naming both, as does
an adaptive lock taken masked and a return to ring 3 or an exit with
the set not empty. For the core classes each CPU keeps the core
locks it holds and their count: taking one of a class LOCKORDER
puts before one held, or of the same class (but for sleepq at a
higher index, a requeue's nesting), panics, as do an adaptive lock
taken and a cross-call issued with a core lock held on the CPU, and
any core class but a scheduler one taken under a scheduler one. The
mixed order, in the thread's own context (not in a stub, not before
the scheduler): a core lock whose (layer, rank) is at or before that
of an adaptive class the thread holds panics naming both, except the
scheduler layer's core classes, which are exempt; no other class is.
One proved bound relies on the check, of its returning paths alone
(a panic ends the run): scheduler/whole4_checked.lean counts the
core wrappers' work (lockorder_cost.lean), and on those paths a
run-queue lock is the newest entry of its CPU's record, because the
check refuses every core class under one (lockorder_held.lean,
rq_newest; test/lockorder/held.py walks the C against it, and five
mutants of the check fail it). So the lock's release compares once
and moves no entry. What lies under it the check bounds by an
assertion of its own (since 2026-11-28; the owner, 2026-11-27, a
panic before a state nobody has read): a run-queue-class lock taken
with more than RQ_UNDER = 1 core lock held on the CPU panics, the
one being the sleep-queue lock a blocker holds across its pass
(lockorder_held.lean, the acquire's last premise and rq_shallow). And
the serve of a blocking pass's finish panics unless the lock served
is the one core lock the CPU holds. The scheduler's bound on a whole
checked pass counts one trip of the order check an acquire, and no
search at the serve, on these two (scheduler/whole4_pass.lean,
checked_pass_bounded); it is of a kernel that has not panicked.
This is narrower than the rank order above, which allows a run-queue
lock under any chain of sleep-queue locks in index order: above one
core lock it is refused. No path takes one there, a user's requeue
included (its wakes under two sleep-queue locks go to the wake
lists and take no run-queue lock, and no pass begins while a core
lock holds the preemption count above 0); the argument, by reading,
is arch/x86_64/INVARIANTS.md's line for concurrency/lockorder.c.
RQ_UNDER = 1 was of the kernel with lending off, as it was until
the lending switch (PEB-1099, S5, 2026-12-04). RE-STATED for a
lender (PEB-1099, 2026-12-04; concurrency/LOCKORDER, "Lending",
has the argument whole): a LENDER may take a run-queue-class lock
with RQ_UNDER_LENT = 2 held, every one a sleep-queue lock: a
walker's own lock's chain and the chain of the hop it stands at,
which is above its own by the walk's own test. A lender is the
CPU inside the lender's bracket (scheduler/lender_prims.h,
lender_requeue, since PEB-1099's S6: masked, its word ccb.lender
set; trusted, three lines between the emitted relevel and the
emitted requeue, in no listing and no theorem; tools/lendersites.py
checks of the source that nothing goes round it). Before S6 the
lender was the UNMASKED caller and its tenure of the run-queue
lock was as long as whatever interrupted it; masked, the tenure is
the requeue's own section. A pass and a stub never set the word
and keep RQ_UNDER, so the pass's bound and its witness's `gate`
are as they were. lockorder_held.lean's acquire has both in its
last premise and rq_shallow says RQ_UNDER_LENT + 1; the model has
neither the word nor an interrupt flag, so that the deeper acquire
is a lender's and masked is the C's two tests, walked by
test/lockorder/held.py (mutants `word`, `unmasked`, `deeper` and
`chains` of them caught) and queue.py. A lender's admission is within ADMISSION_MAX
(lockorder_cost.lean, `admission_lent_le`). Exercised by
the boot's requeue case, and since the switch by every blocker
that lends.

Core sections are bounded. No core lock is held for more than CORE_MAX
instructions, proved per critical section by step counting. The first
instance is the run queue lock: a ranking function over the section's
pcs that every step decreases (scheduler/runqueue3_bound.lean,
section_bounded, of the kernel's run queue; runqueue2_bound.lean
of the one before), giving SECTION_MAX = 30 + 10 * NPRIO model steps.
The second is the region allocator's lock, whose sections walk a
list: KVAREGION_MAX = 30 + 7 * KVA_EXTENTS model steps, the run to
the release that its invariant carries for a CPU inside a section
(vm/kva_region_step.lean, section_bounded).

Spinning is bounded. A thread spinning on a core lock acquires it
within (number of CPUs) times CORE_MAX instructions, because the lock
is a ticket lock and every holder is running. Proved of the run queue
locks in the scheduler loop's program (scheduler/whole_live.lean,
tenure_bounded): from the fetch-and-add that takes a ticket to the one
that releases it, the holders of the tickets ahead, one after another,
and then the CPU itself take at most (n + 1) * CORE steps between
them on n CPUs, CORE = 49 being a tenure with its spin's exit; and
every ticket from the one being served to the last issued has a
holder (Tickets), so the spinner is waiting on someone. The count is
of the steps of the CPU waited on, which is what a ticket lock bounds;
steps of CPUs not in the queue ahead are not counted and do not
matter. The same of the sleepq locks that adaptive locks' chains
take, in the adaptive lock's program
(concurrency/adaptive_progress.lean, chain_tenure_bounded):
(n + 1) * CHAIN steps, CHAIN = 20, the turnstile's pop counted as
its real body's, which takes the head.

An adaptive lock that is wanted is taken; no thread is promised it.
While any thread is in adaptive_acquire of a lock, some thread's
compare-and-swap takes the lock within
ACQ_MAX = S + D + 38 + n * CHAIN steps of the CPUs waited on, on n
CPUs, S being the holder's section and D its stretch off its CPU
(below, "No lost wakeups"): the holder to its release, then a
thread awake in its acquire to its compare-and-swap, or the releaser
to its wake and the woken thread to its own
(concurrency/adaptive_progress.lean, acquire_bounded_from, want_exit,
acq_awaited). That is the whole of the adaptive lock's promise to
acquirers. THAT BOUND IS THE PREVIOUS LOCK'S (adaptive.lean; SC and
x86-TSO, any number of CPUs). Of the kernel's lock since the
lending switch (PEB-1099) the statement is the same and the bound
is not: `lending_taken`, at most ACQ_CHAIN_MAX n S D steps,
exponential in the classes, under sequential consistency, for at
most 8 threads, 3 locks and 3 classes where the kernel has sixteen
classes ("The adaptive lock's contract", WHAT THE SWITCH WEAKENS,
(3); PEB-1141). No number is cited of the kernel. The lock barges
("Release wakes one"), so the taker is
whoever reaches the owner word first: a thread can be overtaken
without bound, and there is a schedule in which every CPU runs in
every twenty-five steps for ever and one thread attempts a lock in
every round and never holds it (barging_starves). A core lock
promises its acquirer a turn; an adaptive lock promises only that it
is not left idle. Code that needs a turn, bounded waiting for a
particular thread, does not get it from an adaptive lock; and lending
("Priority is lent") changes who runs, not who wins.

A lock outlives its calls. The memory an adaptive lock is in is live
from before a thread's first step of adaptive_acquire of it until
after its last step of adaptive_release, for every thread that calls
them. This is asked of every client, and is what lets the lock's
specification (concurrency/adaptive_spec.lean: a release is one
exchange of the owner word) stand for the real bodies: a release
reads the lock's flag after its exchange, and may take the lock's
chain and write the flag, when another thread can already hold the
lock; no theorem of a client over the specification sees those
instructions. Stated by name, of a client's abstract program:
concurrency/adaptive_outlive.lean, `LockOutlives` (a CPU at an
instruction of an acquire, at a release's exchange, or at the pc
after it, where the real release's other instructions stand, is at a
lock whose object is allocated and not freed). The form a census of
the kernel's kinds can check: the object is never freed; or it is
freed when an atomic count held outside the lock reaches its end,
and every thread inside a call of the lock holds one of the count
across the whole call; or only the threads of one group reach it
and it is freed after the last has left. An object must not decide
its own free under its own adaptive lock. By kind:
  pipe (files/pipe_prims.h, class pipe): PROVED of the program over
    the specification, files/pipe2_safe.lean, `lock_outlives`, of
    the pipe's lock and of its call mutex (class file). An end
    is a reference; a closer gives its reference up, by an atomic
    count outside the lock, after its release of the lock and its
    wake have returned; the count that makes two frees. Before p4
    (2026-11-17) the pipe decided its free under its own lock and
    this did not hold of it (PLAN.md, p4, and "THE PIPE'S FREE UNDER
    ITS OWN LOCK"); the judge on the C is kept by the tag judge/p4.
  an mm's lock (proc/mm.h, class mm; a process's own mm_lock until
    m6): PROVED (PLAN.md, p7), of the program over the
    specification, proc/mm_thm.lean, `lock_outlives`, and of the
    program with the lock's real bodies inlined, proc/mm_c.lean,
    `lock_outlives_c`: a CPU at any instruction of an
    adaptive_acquire or adaptive_release of an mm's lock is at the
    lock of a record that is allocated. What keeps it is the
    third form: the lock is reached only through a group's
    reference to the mm, by a thread of that group, inside a call
    that read the group's word; the reference is taken off the
    group only by its one remaining thread (the last out, or
    exec's), and the record is freed at the count's zero. The
    callers that make that so are trusted C, read
    (proc/INVARIANTS.md, "The mm's count").
  proc_lock, mount_lock, kva_lock, slab_lock, frame_lock, the demo
    lock, the terminal's (static): never freed.
  The others BY READING, not proved, and the reading delegated and
  not re-read line by line (PLAN.md, G8s, 2026-11-16):
  the descriptor table's and the filesystem context's (files/
    fd_alloc.c, fscontext_alloc.c): reached only through the
    caller's own process; freed at an atomic count's zero
    (fdtable_put, fscontext_put), put by the group's last thread.
  an open file's position lock and epoll's (files/vfs.c,
    epoll_alloc.c): every user holds fd_lookup's counted reference
    to the file across the lock; freed from file_put at zero.
  the fuse node table's (files/fuse_mount.c): freed at unmount,
    after the mount is unpublished and its busy test has passed.
    Inferred, not traced: that every walk holds a counted vnode
    reference.
  tmpfs's (files/tmpfs.c): the mount's is never freed once
    published; a node's is freed at the vnode's count of zero, and
    its users hold the vnode.
  an address space's (vm/space.c): the group's reference; exec puts
    the old space only as sole thread; space_destroy frees after
    its own release.
  Owed: each of these as the pipe has it, a theorem of the client's
  program, where the client has one. Lending's walk reads a lock's
  class and chain from another thread's record; what keeps that
  lock's memory is the walk's protocol (PLAN.md, G8s and G8t), not
  this line, which is of a thread's own calls.

The adaptive lock's contract. What a caller of adaptive_acquire(l)
and adaptive_release(l) holds before, what it has after, and what is
said elsewhere (PLAN.md, "x-calls-by-contract", "x-seal-lock"). In
Lean: concurrency/adaptive_spec.lean, the abstract bodies and the
lock's own names; concurrency/adaptive_contract.lean, `Caller`,
`Callee`, `Sections`, `Behind`; and, in the one module where the
abstract bodies meet the real ones, concurrency/adaptive_call.lean,
`lockContract` (the two calls, each with the body a client's proof
sees, the body that runs and the map of the second onto the first;
the lock's own words and locals) and its one check of the bodies,
`lockContract_ok`.
  SEALED (the owner, 2026-11-26), three checks of every `make`.
  (1) adaptive_spec.lean, adaptive_outlive.lean and
  adaptive_contract.lean import nothing of either pair of real
  bodies, the kernel's (concurrency/lendlock2.lean) or the previous
  ones (concurrency/adaptive.lean; THE KERNEL'S BODIES, below): a
  client that imports them cannot name an instruction of a real
  acquire or release. Every module that does import real bodies, by
  any path, is of the lending lock's own family by its name or is
  named in tools/sealcheck.allow, in the part of the pair it
  reaches, with what it reads of them (tools/sealcheck.py). (2) So a
  change of a real body builds again its module and that list, and
  no client's invariant.
  (3) The contract's statements are recorded as they elaborated,
  each theorem with the axioms it rests on, in
  concurrency/adaptive_contract.pin, and the build fails when one is
  not what is recorded (tools/contractpin.py): a statement changes
  by a decision, the bodies behind it freely.
  THE KERNEL'S BODIES SINCE THE LENDING SWITCH (Linear PEB-1099,
  piece S5, 2026-12-04; the owner, that day: "Lending now, ahead of
  the hand-off lock"). The kernel links concurrency/lendlock2.c:
  THE LENDING BODIES (below), with the turnstile by priority level
  and the walk that lends, emitted from lendlock2.lean. The two
  bodies of concurrency/adaptive.lean and turnstile.lean's
  first-in-first-out turnstile, which it linked until then, emit
  nothing since (adaptive.c, turnstile.c, their generators and
  adaptive_prims.h are gone). They are the PREVIOUS bodies here and
  in tools/sealcheck.py, and stay as models because theorems this
  file and the clients' cite are of them and of nothing the kernel
  runs. Where a paragraph written before the switch says "the
  present bodies", "the real bodies" or `lockContract`, it means
  those, unless it has been restated below. This page's BEFORE and
  AFTER, the frame and the sections are of the abstract bodies and
  hold of any pair that is `Behind`: the switch changes none of
  them, and concurrency/adaptive_contract.pin is as recorded.
  WHAT THE SWITCH KEEPS, each of the kernel's lock.
  - `lending_behind`, `lending_callee`: the lending bodies stand
    behind the contract (THE LENDING BODIES, below).
  - Every client's theorems under sequential consistency, restated
    of the program with the lending bodies inlined (the counter in
    adaptive_lending.lean; the `*_lend` module beside each other
    client: the frame allocator, the slab, the kernel map, a
    space, copy-on-write and its link to the TLB machine, the mm
    and its calls, the terminal, the context, the descriptor table
    and its calls, the vnode count, a tmpfs's count; seventeen
    modules), each by one pass over the
    client's abstract program (`respects lendKeep`) and
    `lending_client` or `lending_frame`. Each has its
    `test_inline_lend` (or `client_inline_lend`): the program the
    theorems are of is the client's test written with the lending
    bodies as they enter the contract. Guarantees.lean cites these
    forms.
  - The tie of text to proof. lendlock2.c's ten functions are each
    a stretch of lendlock2.lean's `prog` (tools/bodycheck.py); the
    bodies the contract has are those renamed apart, in lockstep
    with `prog` (lendlock2_equiv.lean).
  - "No lock above the core is touched masked" of the two bodies
    (`lending_acquire_unmasked`, `lending_release_unmasked`).
  WHAT THE SWITCH WEAKENS: statements that were of the kernel's
  lock on 3 December and are not since. Each is said again where
  it stood.
  (1) THE CLIENTS UNDER x86-TSO (PEB-1125, part 2). Every x86-TSO
      theorem of a program with the lock's bodies inlined is of the
      PREVIOUS bodies: frame_tso, slab_tso, kva_tso, kva_walk_tso,
      space_tso, space_walk_tso, cow_ref_tso, ldisc_tso,
      fscontext_tso, fdg_tso (with fdg_tso_key, fdg_ctab and
      fdg_thm's x86-TSO forms) and calls_fdg_tso (with
      calls_fdg_ctab), and the lemmas under sequential consistency
      that serve only them. Of the kernel's lock the clients'
      theorems are sequential consistency only. The lending bodies
      store plainly (the turnstile's lists, the thread's words), so
      storeFree does not carry them; what would is a footprint taken
      from the abstract listing and the lock's own check, which is
      not made. A client over the lock's SPECIFICATION (the mm, a
      tmpfs's names, pages and count, the vnodes) keeps its x86-TSO
      theorems: they never had a body in them.
  (2) THE LOCK UNDER x86-TSO (PEB-1140). The previous lock's
      safety and bounds had x86-TSO forms (adaptive_tso.lean,
      turnstile_tso.lean). The lending lock's theorems, safety and
      bounds, are of sequential-consistency runs only.
  (3) THE BOUND ON AN ACQUIRE (PEB-1141). The previous lock's was
      ACQ_MAX S D = S + D + 38 + 4 * CHAIN, of any number of CPUs
      and locks. The lending lock's is ACQ_CHAIN_MAX n S D
      (`taken`, below), exponential in the classes, proved for at
      most 8 threads, NLOCKS = 3 locks and NCLASS = 3 classes. THE
      KERNEL HAS SIXTEEN CLASSES: the listing's ADAPTIVE_CHAIN_END
      is 4 (NCLASS + 1) and the C's is 17 (lendlock2.h; the census
      names the difference, tools/census.allow). No number of the
      model's is a bound of the sixteen-class kernel, and none is
      cited as one.
  (4) THE FIRST-IN-FIRST-OUT TURNSTILE'S THEOREMS ("Turnstile",
      above: fifos, ownership, active_named, wake_takes_one,
      queued_in_block, wake_order, and their x86-TSO forms) are of
      the previous turnstile. Of the kernel's, by level, what
      stands is the lending family's, under sequential consistency
      on at most 8 CPUs: queue_lists, wake_finds_blocked
      (lendlock2_lists.lean), popped, sleep_st, asleep_above
      (lendlock2_sleep.lean), pop_first, wake_order,
      wake_order_level, enrol_last (lendlock2_fifo.lean),
      waiters_flagged, flag_while_lends (lendlock2_flag.lean). The
      order is the best level first and first in first out within
      a level, not first in first out. threads/INVARIANTS.md
      Relies on the wake's shape and says so there.
  WHAT THE SWITCH BRINGS, AND ON WHAT IT RESTS.
  - `LendingOwes.lent` ("Priority is lent"; WHAT THE LENDING FAMILY
    GUARANTEES): of the lock's own program, the scheduler not in
    it, in the scope of (3).
  - THE JOIN TO THE SCHEDULER IS ASSUMED (PEB-1142; NOT KEPT, OR
    NOT YET, below): `lending_joined` follows from `JoinAssumes`,
    (H1) to (H4), which is not derived, and the requeue's stretch
    (sched_relevel, the kernel's lend_changed) is in neither side.
  - THE LOCK BARGES. `taken` is of some thread, not of the waiter:
    no waiter has a bound, with lending as without. The hand-off
    lock (PEB-1144, the gate word) is what that is for; its seven
    pieces stand as models and it is paused.
  - THE COUNT OF LOANS TAKEN BACK in one wait is not proved for
    this lock. Since PEB-1099's S6 (2026-12-04) the kernel COUNTS
    what stands nearest to it at the run queue: the loans taken
    back from a thread in one stay on a run queue (the requeue's
    moves of it to a worse level; t->qback, under the queue's
    lock), with a panic past LEND_BACK_MAX and a reporter's line
    (scheduler/INVARIANTS.md, "A stay on a run queue counts its
    loans taken back"). It is a count per stay, not per wait on a
    lock, and of queued threads only: a loan taken back from a
    RUNNING or a sleeping thread is in no count. LEND_BACK_MAX is
    1 since 2026-12-09 (the owner's figure, per wait for a CPU): a
    second loan taken back in one stay is a panic. For this lock
    that is a measurement with a margin of one, 0 being the most
    in every boot of the kernel's own locks measured, and no
    theorem; the theorem is the hand-off lock's (gatelock2_waive,
    backs_once) and becomes the kernel's when that lock is.
  - A WAIVE CAN FALL ON A RELEASER (Linear PEB-1169). A walker
    that finds the record lending to a thread which no longer owns
    the lock waives that loan; if the thread is inside its own
    release (owner word cleared, loan not yet given back) it then
    returns nothing itself and marks no CPU. Counted in the
    simulator (lendlock2_sim.py, waive_rel: 109 of 120 waives in
    40 runs, 19 008 acquisitions; a rate of that schedule only).
    What the scheduler does about it is its own text
    (scheduler/INVARIANTS.md: the tick judges a runner by its
    level now; sched_relevel looks at the CPU of a thread it
    finds on no queue). No theorem of this directory is about it:
    `lent`'s clauses are of sleepers and owners.
  - A LOCK DIES BY READING. In the model a lock is retired by the
    test program's own step, and then has no owner and no
    turnstile, nobody asleep on it and no CPU in a call or a walk
    at it; and a thread's record is recycled on no list and in no
    waker's or walker's hand (lendlock2_lists.lean:
    retire_clean_queue, dead_untouched, recycle_clean_rest). In
    the kernel a lock dies when the record
    that holds it is freed (an mm, a pipe, a file, a tmpfs node
    ...): that no thread is then inside a call of it is "A lock
    outlives its calls", per client; that no walker of ANOTHER
    lock's chain is at it follows from that only by reading (a
    walker reaches a lock through a thread asleep on it, under the
    chain lock that thread enrolled under).
  - EVERY LOCK IS BORN BY ADAPTIVE_INIT, lending to nobody:
    checked of the source by every build (tools/adaptiveinit.py),
    which does not show that the construction runs before the
    first acquire.
  - The model's threads and locks are indexes and the kernel's are
    pointers. A thread's five lending words are zero at birth; at
    recycling four are zeroed and the enrolment count `ep` is KEPT
    across the record's lives, as lendlock2.lean's `recycle` keeps
    it (threads/thread_alloc_unit.c, thread_unit_reset, trusted:
    the walk's comparison of two readings of that count is unsound
    if it begins again, the fault G8s found, which the model's
    simulator shows with its variant `zero`). The same function
    panics on a thread that exits enrolled or lent a level. The
    count is 64 bits and is assumed not to wrap.
  ONLY RUN, not proved, of the kernel that lends: the gate's boot
  and differential tests; the judge of the inversion PEB-1157 found
  (test/boot/run.sh, "selftest=inversion": a level-2 holder kept
  off every CPU by level-1 yielders, a level-1 waiter that must
  get the lock; one lock, no chain); the requeue exercise as a
  lender's ("Core locks", RQ_UNDER_LENT).
  BEFORE, the caller's side.
  (a) It is a thread: its CPU's `current` is not THREAD_NONE
      (`Caller.thread`; "Adaptive lock", above, has why).
  (b) It is not in interrupt context and not masked, the boot CPU
      before its first unmask excepted; it holds no core lock; and
      the lock's class comes after every adaptive class it holds
      ("Who holds what", "Rank order").
  (c) The lock is alive from before the call's first step until
      after its last (`Caller.alive`: "A lock outlives its calls").
  (d) At a release, its thread is the lock's owner
      (`Caller.holder`).
  (e) Its locals and words are not the bodies': no instruction of
      its own reads a word or a local that is the lock's
      (`Caller.own`, stated with the lock's own names alone,
      `lockKeep`: adaptive_spec.lean's privateWords and
      privateLocals; `l`, `me`, `self` and `old` are the abstract
      bodies' and are kept), and none writes an owner word
      (`Caller.sites`). So it reaches the lock only by the two
      calls.
  (a), (c), (d) and (e) are statements of the model, a client's to
  prove of its program over the abstract bodies (the counter has
  them: `counter_caller`). (b) is not a clause of a client's
  refinement. Its first part is the Guarantee "No lock above the
  core is touched masked", below: proved of the emitted programs
  (files/unmasked.lean, `never_masks`), checked of the stubs'
  call graph and asserted at every acquire and release. Its order
  is checked on every acquire in the kernel that runs
  (concurrency/lockorder.c, "Rank order").
  AFTER, the lock's side. Said as ONE ATOMIC STEP of the abstract
  program for each call, and not as a postcondition over a body:
  other CPUs run between any two instructions of an acquire, and
  the only assertion about the owner word that survives them is
  made by the instruction that writes it.
  - acquire is the compare-and-swap that finds the lock free
    (`acquire_step`): the owner word is the caller's thread, no
    other word changes, and the call returns; on a held lock no
    word changes and it does not return.
  - release is the exchange (`release_step`): the lock is free.
  - `owner_step`: every change of an owner word is one of those
    two steps. `Caller.held`: a held lock's owner word is changed
    by no step of a CPU whose thread is not the owner.
  From those steps, a postcondition a client USES, proved once and
  not in each client: after acquire(l) returns the owner word of
  `l` is the caller's thread, and it is until the caller's
  release(l); so at most one CPU is between an acquire's return
  and its release of one lock (`Sections.owns`, `Sections.mutex`).
  The client declares its sections: for each acquire, the pcs from
  its return to the releases that end it, and the lock's name
  there (the local `l` where one lock is held at a time; where
  sections nest, the local or constant the lock was taken from,
  `l` being assigned again for the inner call). One check of its
  abstract program's text says the declaration is the program's
  shape (`Sections.ok`): a section is entered only by its
  acquire's return and left only by one of its releases, no
  instruction inside it assigns a local the lock's name reads,
  every release ends some section, and (e). Sections nest: for a
  CPU in two the theorem gives each section's clause separately,
  and that their locks are two locks; it says nothing of the
  order they were taken in, which is LOCKORDER's and the
  checker's ("Rank order"). Corollaries, each client's own proof
  of the same left standing: the counter's exclusion
  (`counter_mutex`), the frame allocator's
  (page_alloc/frame_call.lean, `mutex_call`), and the mm's lock
  around the space's (concurrency/adaptive_nest.lean, over
  proc/mm_calls.lean: `mutex_mm_call`, `mutex_sp_call`, `both`).
  Outside the theorem, with its own invariant as before: a client
  whose holding of a lock is not a set of pcs (files/pipe2.lean
  takes its call mutex only when a flag says so, and again in a
  loop after a sleep), and one that reads or writes an owner word
  itself or releases a lock another CPU took. Locks are a family
  indexed by the name's value; (c) is not used here, the model's
  store being total: it is the separate clause that the index
  names live memory.
  THE ONE HYPOTHESIS ABOUT STATES in that theorem is the thread
  convention: at an acquire's compare-and-swap, `self` is the
  CPU's index and one (`hT`; the abstract acquire reads it from
  `current`, which adaptive.lean's initCpu stores once). In the
  model it makes two CPUs two threads and is assumed, a client
  showing it from two clauses about its locals. In the kernel it
  stands for two facts, neither joined to the lock's theorems by
  a proof. That `self` is the calling thread: adaptive_acquire
  takes it from thread_self(), two loads under one mask
  (threads/thread_prims.h, trusted, by reading; "The agent is a
  CPU in the models and a thread in the C", above;
  threads/INVARIANTS.md, "Reading the CPU's block"). And that two
  CPUs inside sections run two threads: a thread is running on at
  most one CPU (scheduler/INVARIANTS.md, "Conservation", proved
  of the run queue's program, runqueue3_thm.lean). A holder is
  preemptible and may come back on another CPU inside its
  section; the model's CPU is then the thread, not the processor
  (adaptive.lean's `offCpu` is the holder off its CPU), and the
  owner word names the thread throughout.
  What the bodies touched: the lock's own words and locals, and
  the owner word at those two instructions. This one is a
  precondition and a postcondition, honestly, because it is of
  states and not of an interval: with (e), every state the caller
  reaches with the real bodies projects to a state it reaches with
  the abstract ones, its kept words and locals equal and its pc
  the map's (`Callee.frame`). Whatever a client proves of its
  abstract program's reachable states, exclusion included, it has
  of the program with the real bodies. The frame is one theorem
  for every client (model/Call.lean, `Contract.simOK_inline`),
  from `lockContract_ok`, a check of the two bodies alone, and
  (e), a pass over the client's ABSTRACT program; the pc map is
  constructed from the client's statement. A client moved to it
  runs no check of its program with the bodies inlined; every
  client of the lock is so carried since x-seal-lock (the counter
  in adaptive_call.lean; the frame allocator, the kernel map, a
  space, the slab, copy-on-write, the mm and its calls, the
  terminal, the context, the descriptor table and its calls, the
  vnode count, a tmpfs's count), each in a module of its own or at
  the end of one, apart from its invariant.
  A SECTION ON TOP OF IT (HACKING.md, recipe 13; model/Seq.lean
  and SeqRegion.lean). Exclusion is what makes a section
  sequential: with at most one CPU in the sections of a lock, the
  code between an acquire's return and its release is a function
  from the entry state to the exit state over the words the lock
  protects, proved as a triple and carried to the flat program by
  SeqRegion.lean's theorem that a closed region reads nothing
  another CPU writes. For that to be checked and not read, a
  client declares, beside its sections, WHICH WORDS THE LOCK
  PROTECTS, and a pass over its text says every instruction that
  reads or writes one of them stands at a pc of a section of that
  lock. The frame allocator's x86-TSO module makes that
  declaration and that pass today, for the footprint theorem
  (frame_tso.lean: `protW`, and `Hc`, the sections seen through
  the pc map); recipe 13's clients state it as the region's
  closure. One declaration serving both, with `Sections.mutex` as
  the region's hypothesis, is the next step and is not built.
  NOT IN THE SAFETY CONTRACT, and where it is.
  - That an acquire returns: "An adaptive lock that is wanted is
    taken" (ACQ_MAX; adaptive_contract.lean's `Live`,
    `present_live`) and "No lost wakeups" (the wake theorems).
    They are of the lock's own program: refinement carries no
    liveness, a body that never returns being a stutter.
  - A bound on a thread's wait: none, the lock barges. A bound on
    the holder's stretch off its CPU, the D those bounds assume:
    for the present bodies, none; it is assumed. For the lending
    bodies, `LendingOwes.lent`, proved of the lock's own program
    only, the scheduler not in it (THE LENDING BODIES, below).
  WHAT STAYS ON THE FLAT PROGRAM, the listing with the real bodies
  inlined, and is not had through the contract.
  - A bound counted in instructions (INTR_OFF_MAX, CORE_MAX, a
    section S that contains a call): of concrete listings.
  - x86-TSO. A client with no plain store has it by storeFree of
    its inlined listing, the lock's bodies having none
    (adaptive_tso.lean). A client that stores plainly under the
    lock has its own footprint module over the inlined listing
    (model/DRF.lean; frame_tso.lean, kva_tso.lean), the lock's
    section read there through the constructed map.
  - Emission: "X matches Y" compares printed text, and a call
    prints its text, never its body (so the generators pass the
    abstract bodies).
  - The inlined listing or its map WRITTEN OUT as a literal, and a
    check cut in chunks by the listing's length: the descriptor
    table's and the joined calls' x86-TSO checks (files/
    fdg_ctab.lean, fdg_tso_key.lean, calls_fdg_ctab.lean,
    calls_fdg_tso.lean; tools/sealcheck.allow, kind `table`).
    They are of the present bodies and are written again when a
    body changes, until the footprint is taken from the abstract
    listing and the lock's own check (PLAN.md, "x-seal-lock", THE
    LIMIT (2)).
  NO STATEMENT NAMES A PC OF THE INLINED LISTING BY ITS NUMBER
  (the owner, 2026-11-27; PLAN.md, "x-seal-lock-2, piece 1").
  Where a client's theorem at the real bodies says where a CPU
  is, it says it through the contract's map. As a hypothesis or a
  negation, by the image: `rmap.φ pc = a`, a section or a window
  as the pcs whose image is in the abstract one, "inside a call of
  the lock" as `S.inCall (rmap.φ pc)`. The map is not one to one:
  a real release's instructions after its exchange stand at the
  abstract release's end and so have the image of the client's
  instruction after the call. "At a pc whose image is a" is
  therefore the client's own pc and, where a follows a release,
  that release's tail as well, and the theorem is the stronger
  for it. As a conclusion, where a CPU is said to be at or to get
  to a pc, by the forward map: `pc = lockContract.psi sA a`
  (model/CallAt.lean), the one pc the client's own instruction
  stands at. Measured, three changes of the bodies behind the
  unchanged contract (an instruction more at the acquire's head,
  in the release after its exchange, in the middle of the
  acquire's loop) build every module of kind `carry` as it
  stands, 28 of them, and fail only the two modules that hold a
  listing written out.
  - Liveness, above.
  OTHER BODIES BEHIND IT. `Behind` is what a pair of bodies owes to
  stand in the present ones' place: the same two abstract bodies,
  refined, checked of the bodies alone, with maps of the present
  shape and the present private names still private, and neither
  body writing the interrupt flag (`Behind.unmasked`, so that "No
  lock above the core is touched masked" is asked of any bodies
  that come; adaptive_present.lean's `present_behind` is the
  present bodies'). A client then
  costs one pass over its abstract program for the names the new
  bodies add (`Behind.client`), and nothing of its invariant or its
  theorems is proved again. For the lending bodies that, the
  present bound kept and the new one are `LendingOwes`, three
  fields, taken in three stages (Linear PEB-1098).
  THE LENDING BODIES, WHAT THEY MEET (stage one, 2026-11-28;
  concurrency/adaptive_lending.lean). `lending_behind`: `Behind`
  of concurrency/lendlock2.lean's acquire and release, 229 and
  115 instructions, which is `LendingOwes.behind`. They refine the
  same absAcquire and absRelease by maps of the present shape. The
  owner word is written at three instructions and no other, the
  acquire's two compare-and-swaps and the release's exchange (the
  walk reads it). Everything else, the chain's function and its
  lock, the turnstile's queue by level, the enrolment count, the
  loans, the walk through sleeping holders, the block and the
  wake, is a stutter over the lock's own names, and neither body
  writes the interrupt flag. So a client is carried to the lending
  bodies as to the present ones: one pass over its abstract
  program for the names they add (`lending_client`, by `respects
  lendKeep`), its invariant and its theorems untouched. The
  counter is (`counter_lending`, `mutual_exclusion_lending`).
  They enter RENAMED APART (lendlock2_apart.lean). The model has
  one namespace of locals a CPU and one of words a machine, and
  lendlock2's bodies use 28 locals and 18 words beyond the present
  private ones, clients' names among them (`c`, `o`, `h`, `n`,
  `x`; the word `cnt`): each is `ll_<name>` in the contract, on
  the lock's side, once. And the turnstile's block and wake begin
  by reading the current thread into `self`, which is the abstract
  acquire's local and kept by the contract: as they stand in
  lendlock2.lean the two bodies FAIL the check at that one
  instruction each and at no other (`as_they_stand`). In the
  contract that `self` is the turnstile's own local, as it is in
  the C.
  WHAT THE LENDING FAMILY GUARANTEES (stages two and three,
  2026-11-28 to 2026-11-30; Linear PEB-1098). `lending_owes :
  LendingOwes (lendingLock n)` (adaptive_lending.lean), all three
  fields; no sorry, no axiom beyond the standard three, and
  concurrency/adaptive_contract.pin unchanged. Every statement below
  is of the test program, under sequential consistency, on n <=
  MAX_CPUS = 8 CPUs, NLOCKS = 3 locks and NCLASS = 3 classes, from
  any state reached from `init n` (`lendSound`), in steps of the
  CPUs waited on as model/Progress.lean counts them.
  The program is the bodies' (`lending_prog_bodies`;
  lendlock2_equiv.lean, `equiv_reach_fwd`, `equiv_reach_bwd`,
  `equiv_awaited`, `equiv_live`). `lendProg`, Apart.progApart, 412
  instructions, holds `compile lendAcquire 15` at pcs 15 to 243 and
  `compile lendRelease 256` at pcs 256 to 370, and steps in lockstep,
  one to one, with lendlock2.lean's `prog`, so a bound proved of
  `prog` is a bound of `lendProg`, the same expression.
  `behind`: `lending_behind`, above.
  `taken`: `lending_taken` (adaptive_lending.lean), from
  `acquire_chain_bounded` (lendlock2_chain.lean; PEB-1139): while
  lock l is wanted (`WantN`), the CPUs waited on (`NAw S D l`) take
  at most ACQ_CHAIN_MAX n S D = NCLASS * (ACQ_MAX n S D + 8) steps
  between them, where ACQ_MAX n S D = PHASE_B_MAX n + (NCLASS - 1) *
  (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D is the bound for a
  lock whose holder waits on none (`lending_taken_unnested`, from
  lendlock2_progress.lean's `acquire_bounded_from`, kept). The
  holder of l may itself be inside an acquire of a second lock, that
  one's holder of a third: a chain (`Hop`), of at most NCLASS locks
  since locks are taken upward in class. The CPU waited on is the
  one `AAw` names for the chain's LAST lock: its holder, or the CPU
  its release or wake waits on, or the candidate nearest its
  compare-and-swap. The bound runs across the chain holders' own
  takings and unwindings. `WantN s l` is four clauses, each a
  hypothesis of the bound, and there is no other:
  - `lock`: l is a lock (1 to NLOCKS).
  - `some`: some CPU is in an acquire of l.
  - `good`, `GoodOp`: a CPU that holds a lock chooses "release" at
    the test's two choice points. It stands for the client's promise
    that a holder's section is bounded, the S of the bound; without
    it a holder could go round the test's loop, or stay off its CPU,
    for ever. It is unchanged, and says nothing of a holder already
    inside an acquire, so nested holders are reached with it true.
  - `fresh`, `Fresh`: no compare-and-swap has just taken l or a lock
    further down l's chain. This is in the place of the old clause
    "no compare-and-swap has taken l"; the old `NoNest` (l's holder
    is in no nested acquire) is gone.
  What ends the count early (`lending_want_exit`): a
  compare-and-swap that takes l, or one that takes a lock further
  down the chain while a chain holder still waits for it, which is
  a BARGE (`Barge`): a CPU that is not that lock's waiter took it,
  between its release and its waiter's wake.
  NOT PROMISED, and false of this lock: that l is taken within a
  bound whatever the other CPUs do, when its holder waits on
  another lock. After each barge on the chain the count begins
  again, and nothing bounds the barges: a CPU holding nothing can
  take, release and retake the chain's last lock for ever while the
  woken holder never wins. With no barge the bound is of the whole
  wait: `nobarge_bounded` (lendlock2_chain.lean), along any run that
  keeps `GoodOp` and on which no state has a `Barge` on l's chain
  (`NoBargeRun l`), up to the taking of l, the CPUs waited on take
  at most ACQ_CHAIN_MAX n S D steps in all.
  "Taken" here, in the old `Want`, and in the PRESENT lock's bound
  (adaptive_progress.lean, `Want`, `acq`) is a compare-and-swap of
  ANY CPU: no bound of either lock is of a particular waiter while
  others may barge. That was so before the chain; the chain is
  where it first costs the statement something, because there the
  goal needs one particular thread, the holder, to take a lock.
  Witnesses: `lending_acq_awaited` (a wanted lock has a CPU waited
  on), `lending_asleep_want` (on 2 CPUs a thread asleep on a wanted
  lock is reached) and `lending_nest_want` (on 3 CPUs a reached
  state where CPU 0 sleeps on lock 1, its holder CPU 1 sleeps on
  lock 2 and CPU 2 holds lock 2: `WantN` holds of lock 1 and the
  old `Want` does not).
  `lent`: `lending_lent`, from `lent_bounded`
  (lendlock2_lent.lean): while lock l has a thread enrolled on it
  and a holder h off its CPU (`HolderOff`: h at pc 382, RUNNABLE,
  the owner word naming it), the CPUs waited on (`LAwD R T l`) take
  at most lendD n R T = LEND_BOOST_MAX n + 1 steps. What that
  counts: until l lends to h at a level at least as good as every
  thread queued on l (`LendBoosted`), only the CPU of the lending
  protocol's active phase is waited on (a releaser of l, a walker
  carrying a stale owner, a thread holding a stale loan in transit,
  the holder of l's chain inside a window), never h; then h, whose
  own one step at pc 382 makes it RUNNING. `LendBoosted.epri`: h's
  effective priority read off its counts is then at least as good
  as every queued sleeper's level. The scheduler is not in this
  model: R and T are parameters no term of the bound reads (`LAwD
  _R _T`, `lendD n _R _T`), and pc 382 is one exchange of h's own
  CPU, where a theorem of the scheduler's loop would be composed
  in. `GoodOp` and `NoNest` are not hypotheses of it. Witnesses:
  `lending_lent_awaited` and `lending_holderOff_reached` (on 2
  CPUs).
  Beneath them, lendlock.lean's family proved again of lendlock2's
  412 instructions, where locks die and thread records are
  recycled: the view and lists (lendlock2_view, _view_step,
  _lists: view_reach, queue_lists), the flag, the sleeper, the
  queue's order and the wake (_flag, _sleep, _fifo, _wake:
  waiters_flagged, pop_first, wake_order), whom a record lends to
  and the order (_cand, _order), the ranks and their bounds (_rank,
  _bound: tenure_bounded, wait_bounded, pop_bounded, wake_bounded,
  with LEND_SECTION_MAX n b = LEND_OWN * (2n + 1)^(NCLASS - b)), and
  the cover (_cover, _count, _none, _busy, _level, _whole:
  hop_lends, lends_counted, epri_covers, counts_exact,
  lends_or_busy, quiet_lends, level_covers, pop_takes_best,
  cover_whole, and cover_owner: a held lock with sleepers, no chain
  lock held on it and no thread in transit, lends to its owner at a
  level at least as good as every sleeper's).
  THE GATE-WORD LOCK (Linear PEB-1144; decided 2026-12-02 and
  2026-12-03; piece one, 2026-12-03). The lock that is to be
  switched in hands itself to a waiter that has LOST: one that
  slept on the lock and, woken, found it taken, or that spun
  ADAPTIVE_SPIN_MAX times. A release that wrote the next owner
  into the owner word could not stand behind this contract
  (`owner_step`, `Behind.rel_tail`, and model/Refine.lean's check
  has no rule for a value read from the lock's own words), so the
  hand-off is on a word of the lock's own, the GATE
  (concurrency/gatelock.lean, a model beside lendlock2.lean,
  emitting nothing). A thread takes the gate, by a compare-and-swap
  or by being handed it, before it goes to the owner word; a
  release clears the owner word first, then frees the gate, or,
  under the chain lock, writes into it the sleeper it pops if that
  one has lost. The owner word is the gate's shadow.
  PROVED of it (concurrency/adaptive_gate.lean): `gate_behind`,
  `Behind` of its acquire and release renamed apart, by one
  evaluation of the two bodies (244 and 131 instructions), axioms
  [propext]; the owner word is written at the acquire's one
  compare-and-swap and at the release's first instruction
  (`gate_owner_writes`); every client by one pass over its
  abstract program (`gate_client`), the counter carried
  (`mutual_exclusion_gate`). No pinned statement changed.
  ONLY RUN (concurrency/gatelock_sim.py, `selftest`): every check
  of lendlock2_sim.py that knows no pc, the holder read from the
  gate; that the owner word is free or the gate's holder and its
  compare-and-swap never fails (GZ); the mutants that must fail;
  and the starving schedule of `barging_starves`, on which thread 2
  has the lock within every 20,000 steps where lendlock2's never
  has it.
  PROVED of its reachable states, on any number of CPUs under SC
  (piece two, 2026-12-03), in two layers.
  The first invariant (concurrency/gatelock_inv.lean, proved by
  concurrency/gatelock_step.lean; lendlock2's, ported by
  concurrency/gatelock_renum.py, its clauses as data by
  concurrency/gatelock_regen.py) reads NO gate word, and treats the
  acquire's one compare-and-swap of the owner word (pc 254) as one
  that may lose. Of the gate listing it gives lendlock2_step.lean's
  theorems: `mutual_exclusion`, `release_by_owner`,
  `owner_on_stack`, `chain_exclusive`, `two_chains`,
  `no_self_wait`, `lock_order`, `chain_asked`, `flag_under_chain`,
  `used_alive`, `release_reads_alive`, `retired_unused`,
  `class_read_alive`, `count_kept`, `count_not_back`,
  `own_chain_named`.
  The gate layer over it (concurrency/gatelock_gate.lean):
  `gate_shadow`, a lock that has an owner has that thread at its
  gate; `gate_held` and `gate_exclusive`, a CPU that holds a gate
  (`GateHeld`: from the gate won or handed to the owner word won,
  and in a release from the owner word cleared to the gate freed
  or handed on) finds the gate word its thread's and the owner
  word free, and no two CPUs hold one lock's gate;
  `owner_cas_wins`, the compare-and-swap of the owner word finds
  the word free, so it never loses and the acquire's outer loop,
  kept for the contract's shape, runs once.
  Both layers' clauses are also run at every step
  (gatelock_sim.py, `inv`).
  The queue (piece three, 2026-12-03), on at most MAX_CPUS = 8
  CPUs, lendlock2's layers at this listing's pcs:
  concurrency/gatelock_view.lean and gatelock_view_step.lean, every
  reachable state seen as a reachable state of turnstile2.lean's
  program, with the joining line's invariant (`vinv_reach`); the
  gate's instructions are stutters of that view, and the invariant
  gains `gateB`, a gate names a thread or none, the thread written
  at the hand-off being the one the release just popped, a real
  thread. gatelock_lists.lean: `wake_finds_blocked`, `queue_lists`,
  `joining_line`, `on_real`, `retire_clean_queue`,
  `dead_untouched`, `recycle_clean_rest`. gatelock_flag.lean:
  `waiters_flagged`, `flag_while_lends`. gatelock_sleep.lean:
  `woke`, `sleep_st`, `st_on`, `asleep_above`, `popped`.
  gatelock_fifo.lean: `pop_first`, `wake_order`,
  `wake_order_level`, `leaves_by`, `enrol_last`, `move_last`.
  gatelock_wake.lean: `flight_keep`, `releases_le`, `woken_within`
  (while on level q at place p, releases begun are at most
  p + better + 1 + a + n), the release redone: a release that reads
  the flag set does not take the fast path.
  The joining line is also run by pc (gatelock_sim.py, `inv`, K:).
  Whom a gate names (piece four, 2026-12-03;
  concurrency/gatelock_hold.lean), the converse of the gate layer:
  `gate_back`, a gate word that names a thread names its lock's
  owner, or a thread whose lock it is and that stands where a
  holder stands (the end of an acquire, the sleep loop where a
  release hands the gate, a release before the gate is let go);
  `gate_alive`, such a lock is alive; `handed_asleep`, the hand-off
  writes the thread the release has just popped, another thread,
  in its sleep loop on this lock, off `on`, BLOCKED.
  Lending (piece four), lendlock2's layers with two definitions
  read off the gate instead of the owner word. The CANDIDATE of a
  loan (gatelock_cand.lean, `Cand`) is the thread at the gate, or a
  release past its fast path's free of the gate and not yet through
  its second look or its `lend_return`, or a thread in its acquire
  or woken from its sleep: `owner_pinned`, `lends_to_cand`,
  `retire_clean_inh`, `cand_step_pin`. A release is CLEARING
  (gatelock_busy.lean) from its fast path's free of the gate, not
  from its clear of the owner word; lendlock2's argument at the
  release's one read of the flag stands at the SECOND look.
  gatelock_cover.lean: `hop_lends`, `own_lent`.
  gatelock_order.lean: `two_chains_ascend`, `ord_reach`, the stale
  hop's four. gatelock_none.lean: `none_at`, `lts_gone`,
  `scan_finds`. gatelock_count.lean: `lends_counted`,
  `counts_exact`, `epri_covers`, `recycle_clean_loans`.
  gatelock_busy.lean: `lends_or_busy`, `quiet_lends`.
  gatelock_level.lean: `level_covers`, `level_quiet`,
  `pop_takes_best`. gatelock_whole.lean: `cover_whole`, a lock with
  a sleeper, no chain lock held on its chain and no release
  clearing lends, at a level at least as good as the sleeper's;
  `cover_gate`, and with no thread in transit it lends to the
  thread at its GATE; `cover_owner`, and with no release between
  its clear of the owner word and its free of the gate (pcs 272 to
  275, a hypothesis lendlock2's theorem has not) that thread is the
  owner; `cover_owner_nonvacuous`, a reachable state where all of
  it holds.
  Whom a gate names and whom a record may lend to are also run by
  pc (gatelock_sim.py, `inv`, H: and C2:).
  The ranks and their bounds (piece five, 2026-12-03), lendlock2's
  at the gate listing's pcs (gatelock_rank, gatelock_bound:
  rank_step, tenure_bounded, wait_bounded, pop_bounded,
  wake_bounded, move_bounded, woken_within_best). The static rank
  tables are computed afresh for the 443 instructions and checked
  by the kernel's decide. The gate lock has its own constants:
  LEND_OWN is 1530 here (lendlock2: 1529), the block path being
  one store longer; LEND_HOP is 256 in both; LEND_POP is 198 + 2 *
  LEND_SCAN here (lendlock2: 192 + 2 * LEND_SCAN), the release's
  hand of the gate being longer than one wake. They are names
  wherever a bound is stated; lendlock2's are not changed.
  wake_bounded runs from after the clear of the owner word through
  the wake, so through the free or the hand of the gate.
  That a wanted lock is taken (piece six, 2026-12-03;
  gatelock_progress.lean): `acquire_bounded_from`, the contract's
  `Live` of the gate listing with the bound ACQ_MAX n S D, under
  lendlock2's `Want` (GoodOp, NoNest) read at the gate listing's
  pcs. TAKEN is the compare-and-swap of the owner word at 254,
  which only the thread the gate names runs. The measure has three
  phases where lendlock2's has two: the lock held (the holder's
  rank to its clear of the owner word, as lendlock2); the owner
  word clear and the gate naming a thread (`gate_step`, new: the
  release that has not yet freed or handed the gate, a thread
  between the gate won and the owner word, at most GA_MAX steps
  of its own, or a sleeper handed the gate, for whom the handing
  release is awaited until it has woken it); both clear (the
  least-ranked candidate, as lendlock2's free phase with the
  gate's compare-and-swap for the owner word's). PHASE_B_MAX n
  bounds the second and third together and is larger than
  lendlock2's by GA_MAX and one slow release. Two invariants are
  new with the gate: `no_owe_reach`, a release on its
  empty-turnstile exit (308..310), where it frees a gate it still
  holds, finds the lock owing no wake, because no thread enrols
  under the release's chain; and `hand_pend_reach`, a sleeper its
  lock's gate names is WAKING or the release that handed it the
  gate stands between the hand (388) and its wake (392). No lost
  wake-up (`cov_reach`) reads the gate where lendlock2 reads the
  owner word. Witness: `asleep_want`, 2 CPUs, one asleep on a
  lock the other holds off its CPU.
  `Live` is that SOME thread takes the lock: a thread that has
  not lost may still be passed, and NoNest is still a hypothesis.
  The waiter's bound (piece seven, 2026-12-04; gatelock_waiter.lean):
  the hand of the gate is exact. `hand_enters`: a release's hand
  (388) leaves the gate naming the thread it has just popped, the
  owner word clear. `handed_lost`: at 388 that thread's `lost`
  word is set, so the hand is only to a thread that has LOST (the
  word is stored at enrolment from `lo`, set where a woken thread
  goes round again and where a thread has spun ADAPTIVE_SPIN_MAX
  times). `handed_takes`: from the hand the awaited CPUs (the
  handing release to its wake, then the handed thread) take at
  most GA_MAX steps between them before the handed thread has
  taken the lock; `handed_exit`: nothing passes it, the one step
  that ends the handed state being its own compare-and-swap of the
  owner word, which wins.
  It is a bound in STEPS from the hand and NOT a COUNT of passes,
  and there is NO theorem from a waiter's loss to the hand. The
  one way that stretch fails for a thread that has lost and is
  enrolled: a release already past a first look that read the flag
  clear when the waiter enrolled. It has freed the gate; its second
  look sees the flag and wakes the waiter WITHOUT the gate, and the
  waiter races and can lose again. Every release whose first look
  comes after the enrolment keeps the gate and hands it. Measured,
  not proved (gatelock_sim.py, 2026-12-04, 3,000,000 steps each,
  one level): of the wakes of sleepers that had lost, 20 of 1520
  were without the gate on 4 CPUs and 7 of 1116 on 8. A variant of
  the release that holds the gate at every pop is under decision
  (PEB-1144) and is not in this listing. Also measured
  (2026-12-02, 2026-12-03), the most takings by others after a
  woken waiter's loss: one level, 4 on 4 CPUs and 5 on 8
  (lendlock2: 6 and 21); mixed levels, 12.
  NOT PROVED YET, of the gate lock: `lent` and its three clauses,
  the count of loans taken back in one wait, and the tie of the
  renamed bodies to the program: the family's later pieces.
  The kernel's lock is lendlock2.c since the lending switch
  (PEB-1099), and barges; the gate lock is a model.
  THE GATE-WORD LOCK WITH THE GATE AT EVERY POP (Linear PEB-1144;
  decided 2026-12-04; concurrency/gatelock2.lean, a twin beside
  gatelock.lean, emitting nothing; in flight). The change that
  closes the stretch from a waiter's loss to the hand: the wake,
  after it gives its loan back, takes the gate back by one
  compare-and-swap if the fast path freed it. With the gate it pops
  and hands as before. Without it (the retake lost) it pops NOBODY:
  if the lock has a turnstile it walks the chain from the lock, as
  an enroller does, so that the gate's thread when the walk reads
  the gate is lent the sleepers' level, and it leaves the flag set.
  598 instructions (the acquire 244, unchanged; the release 286,
  the walk written out a second time in it); nothing is added to
  the uncontended acquire and release. Two tests of `hg` on the
  pop's side are dead and kept so that the family ports by a map of
  pcs (concurrency/gatelock2_renum.py, checked against the two
  listings at every `make`).
  PROVED of it (concurrency/adaptive_gate2.lean): `gate2_behind`,
  `Behind` of its acquire and release renamed apart (244 and 286
  instructions), axioms [propext]; `gate2_owner_writes`;
  `gate2_client`, `mutual_exclusion_gate2`. No pinned statement
  changed.
  ONLY RUN (concurrency/gatelock2_sim.py, `selftest`): every check
  of gatelock_sim.py that knows no pc; HW, a sleeper whose `lost`
  word is set is woken only with the gate, and that a pop is made
  only by the gate's holder; the mutants that must fail (`popfree`,
  gatelock.lean's release, on random runs; `nowalk`, on the directed
  schedule `lostretake`, where the lock is left with a sleeper and
  lending to nobody); the starving schedule.
  PROVED of its reachable states, on any number of CPUs under SC
  (2026-12-05), the two layers of gatelock.lean's piece two at
  this listing's pcs. The first invariant
  (concurrency/gatelock2_inv.lean, gatelock2_step.lean; clauses as
  data by gatelock2_regen.py): `mutual_exclusion`,
  `release_by_owner`, `owner_on_stack`, `chain_exclusive`,
  `no_self_wait`, `lock_order`, `chain_asked`, `flag_under_chain`,
  `used_alive`, `release_reads_alive`, `retired_unused`,
  `class_read_alive`, `count_kept`, `count_not_back`,
  `own_chain_named`, each with the walk's second copy (318 to 459)
  where it speaks of the walk; and `two_chains`, CHANGED: a CPU
  that holds two chains is in the block path or in the losing
  release's walk. The gate layer (gatelock2_gate.lean):
  `gate_shadow`, `gate_held`, `gate_exclusive`, `owner_cas_wins`,
  `GateHeld` gaining the retake won; and, new, `pop_holds_gate`: a
  CPU on the pop's side of the wake, to its free or hand of the
  gate, holds the gate, so EVERY POP IS MADE WITH THE GATE IN HAND;
  `hg_tests_dead`: `hg` is not 0 there, so the two tests kept for
  the port always go one way. Both layers' clauses are also run at
  every step (gatelock2_sim.py, `inv`).
  PROVED of its reachable states, on at most MAX_CPUS = 8 CPUs
  under SC (2026-12-05), the view and the joining line of
  gatelock.lean's piece three at this listing's pcs
  (concurrency/gatelock2_view.lean, gatelock2_view_step.lean,
  gatelock2_scan.lean; `vinv_reach`): every state is seen as a
  reachable state of concurrency/turnstile2.lean's program, two
  agents to a CPU, and keeps the joining line (`Claim`). The
  losing release's walk is a second run of turnstile2's mover; the
  release that lost its retake never enters turnstile2's wake. New
  with it, `Scan`: IN THE LOSING RELEASE'S WALK THE LEVEL LENT IS
  A LEVEL (`p < NPRIO` from its first scan's answer on), which the
  first invariant could not say; it holds because the release
  keeps its lock's chain from its read of the turnstile word, so
  the sleeper that word stood for stays enrolled at its level
  until the scan finds it. Both are also run at every step
  (gatelock2_sim.py, `inv`: K:, S:).
  The queue's read-outs, PROVED of it (gatelock2_lists.lean,
  gatelock2_flag.lean, gatelock2_sleep.lean, gatelock2_fifo.lean,
  gatelock2_wake.lean), the statements of gatelock.lean's piece
  three at this listing's pcs with the losing release's walk:
  `queue_lists`, `joining_line`, `retire_clean_queue`,
  `dead_untouched`, `recycle_clean_rest`, `wake_finds_blocked`;
  `waiters_flagged`, `flag_while_lends`; `woke`, `sleep_st`,
  `st_on`, `asleep_above`, `popl_reach`, `popped`; `pop_first`,
  `place_step`, `wake_order`, `wake_order_level`, `leaves_by`,
  `enrol_last`, `move_last`; `flight_keep`, `releases_le`,
  `woken_within`. Where they differ from gatelock.lean's:
  - either walk's re-check, mover and hops are named (the lists,
    the flag, `linkM` and `unlinkM` of the order).
  - THE FLAG IN THE LOSING RELEASE'S WALK is set because the
    release found its lock's turnstile under the lock's chain, not
    because it set it; it leaves with `more = 1` and clears none.
    Its walk leaves the local `ts` at the last lock it lent at, so
    the read of `inh[ts]` at the wake's end (548) is of that
    lock's record there, and decides nothing.
    FOR THE EMISSION STEP: the printer makes the walk a callee
    whose locals are its own (model/Print.lean prints a `call` as
    its text and collects none of the callee's locals), so C's
    `ts` at the wake's end is still the lock's and C reads
    `inh[l]` there, where the model, one frame, reads the record
    of the last lock lent at. THE TWO READ DIFFERENT RECORDS on
    the losing release's path. Harmless in both: `more` is 1
    before the walk is called and the read can only set it to 1.
  - A RELEASE IN FLIGHT is one with the gate still in hand. The
    release that frees the gate on the fast path, finds the flag
    set on its second look and loses the retake pops nothing, and
    is not in flight; no release begun while a thread is queued is
    such a one. `woken_within` is word for word gatelock.lean's:
    while a thread is on level q at place p, releases begun are at
    most p + better + 1 + a + n, a the links into better levels
    (`linksAt`, which counts a walk's relink of any thread).
  `flight_keep` and `woken_within` are also run at every step
  (gatelock2_sim.py, `fl`), and fail read as gatelock.lean's
  (`fllit`) and without the slack (`fllow`).
  Whom a gate names, PROVED of it (gatelock2_hold.lean:
  `gate_back`, `gate_alive`, `handed_asleep`): a gate word that
  names a thread finds the lock owned by it, or the thread's CPU
  on that lock at the end of an acquire (21 to 25, 49 to 53),
  asleep or just woken (246 to 254), or in a release with the gate
  not yet let go (272 to 275, 282 to 312, and the pop's side to 543
  or 545). NEVER IN THE LOSING RELEASE'S WALK. A release that wins
  its retake has the gate with `hg` still 0 for two lines (308,
  309). Run at every step (gatelock2_sim.py, `inv`: N:; `holdlit`
  fails).
  The waiter that has lost, the first three statements PROVED
  (gatelock2_handed.lean, each ending `: X n` for the `X` of
  gatelock2_ws.lean): `waiter_handed`, a sleeper whose `lost` word
  is set and that is off the queue has the gate, or the release
  that popped it holds the gate and has it in hand;
  `waiter_wakes`, it leaves its sleep only handed; `waiter_exit`,
  its wait ends only by its own compare-and-swap of the owner
  word, which wins. NOT SAID by them: that it is ever popped, or
  how long it waits.
  Whom a record may lend to, PROVED of it (gatelock2_cand.lean:
  `owner_pinned`, `lends_to_cand`, `retire_clean_inh`,
  `cand_step_pin`): gatelock.lean's statements with a walker pinned
  in either walk. A record lends only to a candidate of its lock:
  the thread its gate names, a release that has freed the gate and
  not yet returned its loan, or a thread in its acquire of the lock
  or woken from its sleep on it. THE LOSING RELEASE DOES NOT LEND
  ITS OWN LOCK'S RECORD TO ITSELF (`twin_not_self`). Run at every
  step (gatelock2_sim.py, `inv`: C2:; `candlit` fails).
  The lock order and the walk's ascent, PROVED of it
  (gatelock2_order.lean: `two_chains_ascend`, `ord_reach`, and the
  stale hop of each walk, `hop_ascends_at_189`,
  `staleHop_step_self`, `staleHop_step_other`, `staleHop_at_204`
  and, of the losing release's walk, `hop_ascends_at_408`,
  `staleHop2_step_self`, `staleHop2_step_other`,
  `staleHop2_at_423`): of two chains one CPU holds the lower is its
  own lock's, held by the block path OR BY THE LOSING RELEASE IN
  ITS WALK; a walker that read a lock from `on[o]` saw a strictly
  higher chain while `o` stays in that enrolment; at the hop's
  assignment the hop ascends or is stale, and a stale hop fails
  its re-check.
  What a walk and a release leave lent, PROVED of it
  (gatelock2_cover.lean: `lcov_reach`, `hop_lends`,
  `second_inherit_accepts`, `own_lent`, `release_lends`): done
  with lend_inherit at the lock it stands at, EITHER walk leaves
  that lock's record lending to the thread it read there at the
  level it carries or better, and its second lend_inherit after a
  waive is not refused. `own_lent`, the caller's own lock lent to
  its sleep at its own level, is of the enroller alone: the losing
  release does not sleep. Of the losing release, without the
  level (`own_lent2`): once its walk has lent at its own lock, that
  lock's record lends to somebody while it walks on and when it
  leaves, if it walked and did not leave its own lock having found
  nobody to lend to. NOT SAID here: what holds of its lock in that
  last case; the busy layer's to say.
  When a release leaves nobody enrolled, and the counts, PROVED
  of it (gatelock2_none.lean: `enrolled_queued`, `einv_reach`,
  `scan_finds`; gatelock2_count.lean: `cnt_reach`,
  `lends_counted`, `counts_exact`, `epri_covers`, `hop_covers`,
  `recycle_clean_loans`): gatelock.lean's statements. A record
  that lends is counted at its thread and level; the counts are
  exact where no chain lock is held; the effective priority
  computed from them covers every record lending to the thread.
  The losing release's walk adds to the counts as the enroller's
  does. The first two of the counts' statements are run at every
  step (gatelock2_sim.py, C:, C=:).
  A lock with a thread enrolled lends or is being worked on,
  PROVED of it (gatelock2_busy.lean: `lends_or_busy`,
  `quiet_lends`, `hop_arrives`): gatelock.lean's statements, the
  window of a walk that stands at a lock and has not lent said of
  EITHER walk (`unWin`). With no chain lock held on a lock's chain
  and no release of it clearing, a thread enrolled on it means its
  record lends. Of the losing release, by clauses of the invariant
  and not by a statement: WHILE A THREAD IS ENROLLED ON ITS LOCK
  the gate names a thread or a release of the lock is clearing
  (`busyR`); with nobody enrolled NOTHING IS SAID OF THE GATE (the
  flag may be clear, and the thread that frees the gate then
  leaves on its second look). Where it leaves its walk for the
  wake's end (460) nobody is enrolled on its lock, or its walk
  left the lock's record lending, or a release of the lock is
  clearing; from there on the statement is kept with no clause of
  that release. `lends_or_busy` is run at every step
  (gatelock2_sim.py, `busy`: B:; `busylit`, the release on its way
  left out, fails). NOT SAID by them: the level a record lends at
  (the level layer's).
  The level a record lends at, PROVED of it
  (gatelock2_level.lean: `lvl_reach`, `level_covers`,
  `level_quiet`, `pop_takes_best`, `walk_scanned`,
  `walk_scanned2`, `release_scanned`): gatelock.lean's
  statements. With no chain lock held on a lock's chain, a record
  that lends, lends at least the level of every thread enrolled
  on the lock and past the store of its level; a release pops the
  best sleeper. `level_covers` says the same with no window open
  on the lock, and its two windows (a walk that has not finished
  lending where it stands; a walk that has raised a sleeper and
  does not yet stand at the sleeper's lock) are said of EITHER
  walk: the losing release raises the gate's thread when it hops.
  Run at every step (gatelock2_sim.py, `level`: L:; `levlit`,
  without the losing walk's windows, fails on the schedule
  `losthop` and on no random run made; `poplit`, `scanlit`,
  `quietlit` fail).
  The cover with no chain lock held, whole, PROVED of it
  (gatelock2_whole.lean: `cover_lent`, `cover_of_level`,
  `cover_whole`, `cover_gate`, `cover_owner`,
  `cover_owner_nonvacuous`): gatelock.lean's statements, word for
  word. A lock with a sleeper, no chain lock held on its chain and
  no release clearing lends, to a thread whose effective priority
  is at least as good as the sleeper's level; with no thread in
  transit that thread is the one at its gate; with no release
  between its clear of the owner word and its free of the gate
  (272 to 275) it is the owner; and a reachable state has all of
  it. `cover_whole` is run at every step (gatelock2_sim.py, Q:;
  on the schedule `lostretake` a losing release that does not
  walk, `nowalk`, fails it).
  A CPU's rank, and what each of the 598 instructions does to
  it, PROVED of it (gatelock2_rank.lean: `step_facts`,
  `ple_reach`): gatelock_rank.lean's, and not a copy. A release
  that loses its retake walks, so a release's rank carries the
  hop terms a blocker's does from its clear of the owner word to
  the end of its walk. The tables are computed afresh; the
  largest own rank (244) and hop rank (139) are what they were,
  so LEND_OWN and LEND_HOP keep their definitions. This is the
  ground for the bounds and bounds nothing by itself.
  The chain locks' bounds, PROVED of it (gatelock2_bound.lean:
  `rank_step`, `rank_le`, `tickets_held`, `awaited_exists`,
  `tenure_bounded`, `wait_bounded`, `pop_bounded`, `pop_awaits`,
  `move_bounded`, `move_bounded2`, `woken_within_best`). While a
  CPU serves chain b those it awaits take at most
  LEND_SECTION_MAX n b = LEND_OWN * (2n+1)^(NCLASS - b) steps;
  while it waits unserved for it, at most LEND_WAIT n b. These
  are gatelock.lean's word for word, with LEND_OWN and LEND_HOP
  the numbers they were. WHAT CHANGES IN KIND: there a release
  under its lock's chain pops in LEND_POP steps, all its own; HERE
  A RELEASE THAT LOSES ITS RETAKE WALKS, and is bounded as any
  holder of that chain is (`tenure_bounded`), since it may wait
  once for the chain of each higher class it hops to.
  `pop_bounded` and `pop_awaits` are said of the pop's side only
  (461 to 555, entered only with the gate in hand), with
  LEND_POP = 205 + 2 * LEND_SCAN.
  A release from its clear of the owner word, PROVED of it in two
  theorems where gatelock.lean has one. `wake_bounded`: a release
  that keeps or retakes the gate makes its wake within
  LEND_WAIT n (cls[b] + 1) + LEND_POP awaited steps, gatelock's
  bound in form. `release_bounded`: any release, to its chain let
  go, within LEND_WAIT n (cls[b] + 1) + LEND_SECTION_MAX n
  (cls[b] + 1); this is the bound of the release that LOSES its
  retake, which makes no wake (the thread it lost to makes it, at
  its own release).
  That a wanted lock is taken, PROVED of it
  (gatelock2_progress.lean: `cov_reach`, `no_owe_reach`,
  `hand_pend_reach`, `want_exit`, `acq_awaited`,
  `acquire_bounded_from`, `acquire_noempty_bounded`,
  `acquire_owed_bounded`), and NOT gatelock_progress.lean's proof
  at new pcs. No lost wakeups (`Cover`), with a release that has
  LOST its retake no longer counted on its way to a wake: at its
  loss the gate names another thread. While a lock is wanted
  (`Want`: under GoodOp and NoNest) those awaited take at most
  ACQ_MAX n S D steps between them before it is taken; this is
  gatelock.lean's statement word for word, and ACQ_MAX IS LARGER
  HERE. A release that freed the gate and then saw the flag takes
  the gate BACK before it pops, and may free it again; the proof
  pays for that with a count of the releases that may yet retake
  (at most n), each charged once. With the owner word clear
  gatelock's phases came to GREL n + 4; here to
  n * (PHASE_FREE_MAX n + LEND_POP + 26) + GREL n + 4, and, while
  no release of the lock stands at the free of the gate on its
  empty-turnstile exit (`NoEmptyFree`; so while the lock owes a
  wake, by `NoOwe`), to n * (LEND_POP + 36) + GREL n + 4
  (ACQ_OWED_MAX, the bound meant for W5). THE FACTOR n IS THE
  PROOF'S AND IS NOT SHOWN TO BE THE LOCK'S: two runs of
  12,000,000 random steps on 8 CPUs saw 23 and 15 retakes won; 36
  of the 38 ended in a hand of the gate to a sleeper, one in the
  gate freed before the wake of a thread that had not lost, one
  in the gate freed at an empty turnstile, and no lock saw two
  such frees between two takings; a sharper statement is NOT
  PROVED. A
  holder's release of a lock nested above the wanted one may lose
  its retake and walk, so REL_TAIL n = LEND_WAIT n 1 +
  LEND_SECTION_MAX n 2 + 10. GREL, PHASE_FREE_MAX, ACQ_SLOW,
  GA_MAX and HOLD_STEP are gatelock's in text. `Cover`, `NoOwe`
  and `HandPend` are run at every step (gatelock2_sim.py, `cover`:
  CV:, NO:, HP:; `covlit`, `owelit`, `hplit` fail); the bounds are
  not run. A RELEASE THAT HAS LOST ITS RETAKE CAN BE AWAITED, but
  only as the holder of a chain lock that an awaited thread waits
  for: it walks under its lock's chain, and the thread it lost to
  may release in its turn and wait for that chain. The measure
  never ranks it (`loser_not_named`, `loser_not_candidate`); its
  tenure is `release_bounded`'s (gatelock2_sim.py, the schedule
  `loserwait`, is that state). NOT SAID: a bound for a particular
  waiter. NOT PROVED: that a losing release does not hop while its
  lock is wanted; nothing proved here needs it.
  W4, PROVED of it (gatelock2_passed.lean: `waiter_passed`,
  `owner_step_any_choice`), a new proof: while a waiter that has
  lost waits, others take the lock at most R + A + 2 times, R the
  threads ahead of it and A the budget of arrivals ahead, on every
  schedule the budget allows; and the owner word after a step does
  not depend on the choice the step reads. The measure is the
  threads ahead, the budget, and 1 while some other thread could
  take the lock with no further pop: every taking spends that 1,
  and it comes back only at a pop, which spends one of the threads
  ahead (`quiet_step`, `ahead_pop`, `ahead_step`). The 2 is the
  statement's; that 1 would do is NOT PROVED. Under it:
  `level_step`, what any step does to any list of a turnstile,
  also where a walk has a sleeper unlinked; `moveUp_reach`, a walk
  moves a sleeper only to a BETTER level; `on_placed`, an enrolled
  thread past its link is on a list, in a walk's hand or in a
  release's. Run first (gatelock2_sim.py): W4 at every step (`w4`;
  `w4lit` and the schedule `w4hop` fail), the measure (`w4pot`;
  `w4potlit` fails), `MoveUp` (`moveup`; `moveuplit` fails).
  W5, PROVED of it (gatelock2_bounded.lean: `waiter_bounded`), a
  new proof: while a waiter that has lost waits, GoodOp and NoNest
  holding, those awaited (whom the taking of the lock awaits, and
  a taker for its one step past its compare-and-swap) take at most
  WAITER_MAX (ACQ_OWED_MAX n S D) R A = (R + A + 2) *
  (ACQ_OWED_MAX n S D + 1) steps between them, on every schedule
  the budget allows. The measure is W4's, less one, each unit
  worth a whole taking and the step past it, and the rank of the
  taking in progress; through the wait no release leaves at an
  empty turnstile (`waits_no_empty`), so the taking is ranked by
  ACQ_OWED_MAX and not ACQ_MAX. Steps of CPUs not awaited are not
  counted. No new invariant; the bound is not run.
  W5', PROVED of it (gatelock2_lost.lean: `lost_bounded`), a new
  proof, OF THE STATEMENT AS CORRECTED WITH IT: from the step that
  sets a thread's `lo` to its taking of the lock, GoodOp and NoNest
  holding, those awaited take at most LOSS_OWN + SLOW +
  WAITER_MAX (ACQ_OWED_MAX n S D) R A steps between them, SLOW =
  LEND_WAIT n 1 + LEND_SECTION_MAX n 1, R the lock's whole queue at
  the state, A the budget (every link into the queue by another
  until the thread is linked, then W5's). On the way to the queue
  the awaited set is the chain ranking's: the thread itself unless
  it waits unserved for a chain lock, then that chain's holder.
  W5' WAS FALSE AS FIRST WRITTEN: it counted the thread itself
  awaited throughout, and its spin for its chain lock while the
  holder is not scheduled is a cycle of four of its own steps
  (gatelock2_sim.py, `sched=lossspin` with `w5plit`). The
  corrected form does NOT count the waiter's own spin steps while
  it waits unserved. NOT SAID: HOW OFTEN THE LOCK IS TAKEN PAST
  THE THREAD BETWEEN ITS LOSS AND ITS LINK, which has no bound
  (threads that find the gate free never queue); anything of a
  thread that wins the gate with the owner word set, which by the
  statement's definitions no longer waits. The measure: the rank
  of the way (own steps by pc, then the chain ranking) and a whole
  W5 from the queue as it may stand at the link; the queue grows
  only by links the budget counts (`len_step`, `links_any`). Run
  first: the awaited steps of every stretch from a loss to the
  link, on random runs, against LOSS_OWN + SLOW (`w5p`:
  15,000,000 steps on 8 CPUs, a fifth each plain, one lock fought
  over, nested, with losing releases that hop made common, and
  thin; 9,324 stretches, at most 585 awaited steps in one). No new
  invariant.
  C1, PROVED of it (gatelock2_waive.lean: `backs_once`), a new
  proof: along any run in which a thread takes no step, the other
  CPUs take a loan back from it (the walk's waive, 153, 372) at
  most once; no hypothesis but that the state is reached, locks
  dying and records recycled among the others' steps. A record
  names a thread at a lock whose gate is not its own only at the
  one lock of that thread's own acquire or release
  (gatelock2_cand.lean, `lends_to_cand`), and a waive is never of
  the gate's thread: a release bound for the fast free of its gate
  read the flag clear, so its lock's record is empty or its own and
  a walk pinned there read it (`WInv`); so a walk that finds the
  record naming another than the thread it read finds the gate
  still that thread's, through its clear of the record and its
  waive (`XInv`). After a waive of a thread by another nothing of
  that thread's can be taken back, and no step of another changes
  that (`waive_clean`, `clean_step`). NOT SAID: the thread's own
  returns; two stretches; that a release loses at most one loan
  over its whole length. Run (gatelock2_sim.py): C1 judged at every
  step (`counts`; `c1lit` fails; `sched=backs` is built to break
  it); the two invariants (`c1inv`; `c1invlit=r1`, `c1invlit=wv`
  fail), on a copy before the proof and widely after it compiled
  (18,000,000 steps on 8 CPUs in six modes: 271,831 states of a
  release bound for the fast free, 47,545 of a walk pinned against
  another's record, 25,213 in a refusal or a waive, all held).
  C3, PROVED of it (gatelock2_lends.lean: `lends_bounded`), a new
  proof: along any run in which a thread takes no step, the other
  CPUs add to its `lent` counts at most NCLASS * NPRIO times; no
  hypothesis but that the state is reached. THE BOUND IS BY THE
  MODEL'S THREE LOCKS, NCLASS STANDING FOR NLOCKS, AND THAT A
  THREAD IS LENT TO THROUGH AT MOST NCLASS LOCKS IN A KERNEL WITH
  MORE LOCKS THAN CLASSES IS NOT PROVED (it would need the lock
  order to bound the gates held). The proof is a room of NPRIO at
  each lock (`room`): the level a lend_inherit past its add is
  storing; else the level the record lends the thread at; else
  NPRIO while the thread can still be lent to afresh there (the
  gate is its own, it sleeps there, a pinned walk read it, a
  release has it in hand); else none. An add lowers the room at
  its lock (afresh from NPRIO to a level; bettering, to a level
  below the record's: `raise_lt`), and no step of another raises
  it (`room_step`; a waive of the thread by another leaves it
  nothing to be lent there, `waive_unlend`, on C1's `waive_at`).
  NOT SAID: two stretches; calls that add nothing; that twelve is
  not reached (on 8 CPUs the schedules built for it reach 7; not a
  theorem, and not needed). Run first (gatelock2_sim.py): C3
  judged at every step (`counts`; `c3lit` fails on `sched=lends2`);
  the room (`c3pot`; `c3potlit=pin` fails on `sched=backs`), on the
  schedules, with threads held still (`freeze=N`), and widely on 8
  CPUs: 27,000,000 steps in nine modes, 189,000,000 judgements of
  a thread's rooms across another's step, 19,568 adds by others,
  the largest sum of three rooms at a start 12, all held. The
  proof was written while the last modes ran and landed after.
  gatelock2_all.lean imports the whole family, so that two of its
  files declaring one name fail to build.
  C2, PROVED of it (gatelock2_wacq.lean: `backs_acquire`), a new
  proof: while a thread stays in one acquire of a lock, its own
  steps among the run's, the walk's waive of its loan is made at
  most once, by any CPU. In the acquire's first pass (`lo` still
  0) no loan of the thread can be taken back (`AInv`): at its head
  it is in no candidate window, and its own steps to the block
  write no record. So a waive finds it past that pass: it has lost,
  or is a sleeper popped without the gate. After the waive every
  pop of it hands it the gate, since a linked thread's `lost` word
  is its `lo` (`LInv`), and the pop's loan is made under the
  lock's chain, held to the hand, so no walk can waive it there
  (`Post`, `post_step`). NOT SAID: two acquires; a release.
  Run before the proof on a copy of gatelock2_sim.py and kept
  there (`c2inv`, A:; `c2invlit` fails on `sched=backsacq`).
  Piece seven above is of
  gatelock.lean's listing and says nothing of this one.
  STATED (concurrency/gatelock2_ws.lean), all proved,
  `WaiterBounded`, `LostBounded`, `BacksOnce`, `BacksAcquire` and
  `LendsBounded` proved as above: a sleeper that
  has lost leaves
  the queue and its sleep only holding the gate (`WaiterHanded`,
  `WaiterWakes`, `WaiterExit`); while it waits others take the
  lock at most
  R + A + 2 times, R the threads ahead and A a budget of arrivals
  at better levels, a hypothesis (`WaiterPassed`); its wait in
  awaited steps from the queue and from the loss, under GoodOp and
  NoNest (`WaiterBounded`, `LostBounded`); at most one loan is
  taken back from a thread by others while it takes no step, and
  in one acquire (`BacksOnce`, `BacksAcquire`); adds to its `lent`
  counts in such a stretch at most NCLASS * NPRIO
  (`LendsBounded`). Decided there of the listing's text alone:
  where the walk's waive stands and where `lend_changed` is called
  (`waive_pcs`, `call_pcs`). The three counts were first run
  (gatelock2_sim.py with its scheduler as corrected on
  2026-12-07, 12,000,000 steps on 8 CPUs with locks dying and
  records recycled, a quarter each plain, one lock fought over,
  nested, and with losing releases that hop made common: at most
  1 and 1, and 3 adds; the 30,000,000 steps quoted here before
  were under the earlier, thinner scheduler and gave the same).
  NOT KEPT, OR NOT YET.
  - The join (PEB-1138): JOINED UNDER A STATED INTERFACE, which is
    ASSUMED. `lent` alone ends at the holder's own step, R and T in
    no term of it; that a RUNNABLE holder is then picked is the
    scheduler's `prio_bounded` (scheduler/INVARIANTS.md, "A thread
    is popped within a bound of its level and better").
    adaptive_lending_join.lean's `lending_joined` is the two as one
    statement: over a joint run of the lending bodies' program and
    the loop the kernel runs (model/Join.lean), in which the
    holder's return (the step of pc 382, `lendRet`) is taken only
    together with the scheduler's pop of the holder's thread, the
    lending protocol's awaited steps and the awaited steps of the
    CPUs d waits on, while a lock has a sleeper and a holder off
    its CPU, are together at most
      lendJoinD n p R T A = LEND_BOOST_MAX n + 1
                            + (R + A + 2) * (LIVE_MAX p T + 1),
    R the threads ahead of the holder's thread at its level or
    better, T the tick, A the arrivals at better levels still
    allowed. `lending_ret_ends`: the joined step ends the wait.
    The bound follows from the interface; the interface is not
    derived. ASSUMED, all of it the fields of one structure,
    `JoinAssumes`:
      (H1) `run`: the holder's return IS the pop of its thread
           (ctx_switch, trusted asm);
      (H2) `queued`: when the lock's side waits for the holder, its
           thread is on the FIFO (qOf d pin, lvl)
           (sched_requeue_lent; runqueue3_thm.lean, requeue_moves).
           Used for "someone is awaited"
           (`lending_joined_someone`), not for the bound;
      (H3) `level`: lvl is at least as good as the holder's
           effective priority (lend_epri read by the enqueue and
           the requeue). With `LendBoosted.level` it makes R count
           no thread below the best sleeper, and for a stealable
           thread it does not: `ahead` counts all of d's pinned
           queue, lower levels included, so "no thread below the
           sleeper is counted" holds for pin = true only
           (`lending_joined_pinned`);
      (H4) `paced`, `entered`: the scheduler's state is reached
           under the tick T by any past, and when the thread is
           found queued at most A arrivals at better levels remain
           allowed and at most R threads are ahead
           (`prio_bounded_from`: the budget REMAINING, where
           `prio_bounded` asked the boot budget at both ends).
           SINCE PEB-1137'S FIX THE KERNEL NEEDS MORE than the
           model: its tick asks for a pass only for a strictly
           better queued level, or at a slice's end, so the bound
           is the kernel's only while no thread of a strictly
           better level than lvl is RUNNING on d. That is a
           hypothesis on the kernel's side: no field in Lean, and
           not counted in A.
    Reached: `lending_joined_reached` (both sides' states, the
    structure built of them, someone awaited).
    NOT IN THE JOIN: the requeue's stretch, from the lender's store
    of the loan (the lending counts, lendlock2's walk) to the
    holder's thread standing on the FIFO of the level lent. In the
    kernel sched_requeue_lent does it (runqueue3.c, emitted from
    runqueue3.lean; requeue_moves, requeue_section_bounded), a
    third program that neither side contains. (H2) and (H3) assume
    its result. Closing it takes that program as a third side of
    the joint run, a second joined step (the walk's call of the
    requeue), and its section's bound as a third term. Nor does
    the witness show the lock's reached state already waiting for
    the holder (`Handed`). The contract's text of `lent` still
    says more of R and T than the instance proves; `lending_joined`
    is where they are used.
  - The nested holder (PEB-1139): `taken` now holds through a chain
    of blocked holders, but of "somebody takes a lock on the chain",
    not of the waiter: the lock barges and nothing bounds the barges
    (`taken`, above, NOT PROMISED). A bound for the waiter needs a
    release that hands the lock to a waiter, a change of the lock.
  - x86-TSO (PEB-1140): both bounds are of SC runs only. The present
    bodies' bounds have their x86-TSO count (adaptive_tso.lean); the
    lending bodies store plainly, so they need a footprint argument
    that is not made.
  - The walk's section with lend_changed's body (PEB-1187):
    tenure_bounded and LEND_SECTION_MAX count lend_changed as one
    step of the walk, a primitive at pcs 58, 135, 146, 164, 284
    and 358 of lendlock2.lean's listing. In the kernel that step
    is sched_relevel: a call of sched_requeue_lent, which waits
    for and holds a run queue's lock, and for a thread found on no
    queue the look at the CPU it runs on (scheduler/INVARIANTS.md,
    "WHAT THE LOOK'S CALLER HOLDS"). So no bound here is of how
    long a walker holds its chain locks in the kernel; it is of
    the listing's steps. The requeue's call alone has a bound
    beside the scheduler's loop (scheduler/whole4_jq.lean,
    LEND_CALL_MAX_OF; PEB-1165); the weighted count that puts it
    and the look's loads into the section is owed, and no figure
    for it is written before its theorem.
  - The bound's size (PEB-1141): LEND_SECTION_MAX is exponential in
    the classes. At n = 4, NCLASS = 3, ACQ_MAX 4 S D is about 2.1
    million steps plus 3 * (S + D), and ACQ_CHAIN_MAX about three
    times that, where the present lock's is
    S + D + 38 + 4 * CHAIN. The kernel has 16 adaptive classes, and
    the exponent is the number of classes less one.
  - The switch (PEB-1099): DONE, 2026-12-04, on the owner's word,
    ahead of PEB-1125's second part, PEB-1140, PEB-1141 and
    PEB-1142, each of which is therefore a statement the kernel's
    lock does not have (THE KERNEL'S BODIES SINCE THE LENDING
    SWITCH, above, says which). No bound of this page is cited of
    the kernel as a number.
  tools/sealcheck.py keeps lendlock2, its bodies renamed and this
  leaf from importing the previous real bodies, which they do not
  stand on.

Priority is lent. A thread's effective priority is its base priority
or the highest effective priority among the threads asleep on the
turnstiles it inherits from, whichever is higher. A turnstile's
inheritor is the owner of its lock as a blocker read it under the
chain lock; the blocker lends as it enrols, through a holder that is
itself asleep to the holder of the lock that one waits for, and so on
(transitively; lock order bounds a chain by the number of adaptive
classes); a releaser gives back what it inherited through the lock
it releases, in the section in which it wakes. The lock barges, so
the holder of a lock is not at every instant the inheritor of its
turnstile: a thread that takes a lock by the fast path while others
sleep on it has had no code run on their behalf. What holds at every
instant has the shape of "No lost wakeups", with priorities: for
every thread asleep on a lock, the lock's holder inherits at least
that thread's effective priority; or a releaser of the lock is
between its clear of the owner and its wake; or a thread of at least
that priority is on its way to the lock's fast path, where it takes
the lock or, finding its holder off a CPU, blocks and lends. The
third is why a wake takes the sleeper of highest effective priority,
the oldest at that level. Time spent running above base priority is
charged to the thread's own share for the scheduler's fairness
guarantee. Lending bounds how long a holder is kept off a CPU by
threads of lower priority than one that waits for its lock; it does
not bound how often a waiter is overtaken (above). Decided and
built (PLAN.md, "Lending", after the Solaris turnstile): the
scheduler's run queue is entered by the effective priority, read
from the lending counts under the queue's lock (scheduler/
INVARIANTS.md, "Queued at the level lent"), the record of what is
lent is proved and emitted ("Lending record", above), and SINCE
THE LENDING SWITCH (PEB-1099, 2026-12-04) the kernel's lock calls
it: a blocker lends as it enrols, a releaser gives back, and each
change of a thread's counts requeues it (lend_changed,
sched_relevel). WHAT IS PROVED OF THAT IS OF THE LOCK'S OWN
PROGRAM, lendlock2.lean, the scheduler outside it, under
sequential consistency, for at most 8 threads, 3 locks and 3
classes ("The adaptive lock's contract", WHAT THE LENDING FAMILY
GUARANTEES, with what it leaves open, and THE KERNEL'S BODIES
SINCE THE LENDING SWITCH, with what the switch weakens and what
is assumed: the join to the scheduler, (H1) to (H4), above all).
So this Guarantee is kept by the kernel's code and backed in
part: the paragraph above is the design's statement; no theorem
has the kernel's sixteen classes, its scheduler and its lock in
one program. EMITTED AND LINKED (concurrency/lendlock2.c, by
lendlock2_gen.lean, from
lendlock2.lean's own statements): the lock's two bodies
(adaptive_acquire, adaptive_release: `acquire` and `release`, 229
and 115 instructions at pcs 15 and 256 of `prog`, the stretches
`lending_prog_bodies` names); a lock's chain as its three callers
ask it (adaptive_chain, adaptive_chain_of, adaptive_chain_asleep);
the blocker's walk (lend_walk); and the turnstile's queue by level
(turnstile_best, turnstile_change_pri, and turnstile_block and
turnstile_wakeone with the lending record's calls in them). Each
printed body is a stretch of lendlock2.lean's `prog`, the program
the lending family's theorems are of (tools/bodycheck.py); it
took adaptive.c's and turnstile.c's place at the switch. The walk
takes a second chain lock only
ABOVE its own lock's: adaptive_chain_asleep answers a chain only
if it is above the walker's (`mc < sc`), and the walk lets the
hop's lock go before it asks for the next, so it holds its own
chain's lock and at most one more, in ascending index. WHAT THAT
TEST COSTS THE PROMISE: nothing on a live chain, by the rank order.
A walk ends at a hop whose thread's record names no chain above
the walker's own. In the model a thread asleep on a lock while it
holds another took the second at a later class (the test program
asks only upward; `lock_order`, lendlock2_step.lean: a ticket is
drawn only for a chain above every chain held), so along a chain of
blocked holders every hop's chain is above the walker's and the
walk goes on: `hop_lends` and the cover (`cover_whole`,
`cover_owner`) are of all such chains, and LendingOwes's `lent` is
of a holder off its CPU however long the chain to it. In the kernel
the same order is the checker's ("Rank order": a lock of an earlier
or the same class taken while one is held panics), so a descending
or level chain of blocked holders is a kernel that has already
panicked, not a state lending must serve; its sixteen classes make
a chain at most sixteen locks long where the model's three make it
three. What does fail the test is a stale record (the thread woke;
its record names another chain or none): the walk ends there, and
that thread's own walk lends onward when it next enrols. NOT
PROVED of the kernel: that its callers keep the rank order is the
checker's panic, run, and the per-client readings above; the
model's proof is of its own test. The requeue of a thread whose
level changes is sched_relevel (scheduler/runqueue3.c, emitted;
its stretch is in no bound of the lock's: NOT IN THE JOIN, above).
The first listing with all of these in it is a model, emitting
nothing: concurrency/lendlock.lean,
the lock, the queue by level, the record and the walk as one
program, its listing proved (`prog_eq`, `prog_storeKinds`) and its
executions checked (lendlock_sim.py), its invariants proved in part
("Turnstile", above) and the rest owed (PLAN.md, G8a). turnstile.c was printed from it for an evening (dbc22b7) and
from turnstile.lean again (G8r) until the lending switch, when
lendlock2.c, printed from lendlock2.lean, replaced it. The walk
was first proved as a model (the kernel's is lendlock2.lean's,
emitted and called since the switch; concurrency/lend_walk2.lean: the
blocker's walk and the release that wakes one, the turnstile's queue
a scan of the threads; a word per thread counts its enrolments, and
a walker raises the thread it lent to only if that count is as it
read it before it let go of the first chain lock: `prog`. The
per-pc proofs are of the walk without the count, `prog0`, and are
carried to `prog` by a pc map, concurrency/lend_walk2_view.lean and
lend_walk2_epoch.lean, whose theorems these are, a CPU's pc read
through `seenPc`). Of every reachable state of that program, under
SC and x86-TSO: the level a lock's turnstile lends is at least
as good as the level at which each thread asleep on the lock is
queued, whenever the turnstile lends and neither of two windows is
open on the lock, both inside its chain lock's section (a blocker or
a walker holding the chain that has not finished lending there; a
walker that has raised one of the lock's sleepers and not yet lent
there), so whenever no chain lock is held on it
(level_covers, level_quiet); and
the thread a release pops is queued at least as well as every thread
enrolled on the lock (pop_takes_best). The blocker's scan of its
own counts, inlined in the block path, returns in every run of that
program what lend_epri's does ("Lending record", above:
concurrency/lend_walk2_scan_ep.lean, scan_bounds, scan_covers, by
the scan's own argument over `prog`'s runs, since a run of `prog`
is not, seen, a run of `prog0`). With no chain lock held on a
lock whose turnstile lends, the thread lent to has an effective
priority, by the counts, at least as good as every sleeper's level
(quiet_covers); and a thread that a
turnstile lends to and that is itself asleep on a lock is queued
there at least as well as what it is lent, so the level has gone one
lock up the chain, whenever no walker that lent to that thread at the
first lock is on its way to raise it under the next lock's chain:
between its lend and its raise, the thread still enrolled where the
walker read it and its enrolment count as the walker read it
(lent_queued, hop_travels; the window `hopWit`. A walker whose
thread has enrolled afresh is no excuse: it will not raise). That
window is the walk's shape, hand over hand: on a lock that is not the walker's own it lets go of one
chain lock before it holds the next, and for those instructions the
owner is lent a level it is not yet queued at; "no chain lock held"
does not exclude it (concurrency/lend_walk2_sim.py, `hopquiet`).
And a lock with sleepers lends (concurrency/lend_walk2_lends.lean,
lends_or_busy, quiet_lends): a lock with a thread enrolled on it has
a turnstile that lends, or a releaser of it stands between its clear
of the owner word and the lock's chain lock, or a CPU holding its
chain is in a window (a blocker not yet at its walk, a walk standing
there that has not lent, a releaser that has not lent to the thread
it popped); so with no chain lock held on it and no releaser of it
clearing, sleepers mean the turnstile lends. With quiet_covers that
is the cover with no chain lock held, whole (cover_whole): the
turnstile lends, to a thread whose effective priority is at least as
good as every sleeper's level. The other direction, in the form that is true. That a
thread enrolled on a lock is queued no better than its base or a
level a turnstile lends it now, outside two windows (E1), is FALSE
of the walk, with the count too: a walker's waive (pc 109) acts on
the owner it read at pc 60, the owner word changes without the chain
lock, and the waive can take a loan from the lock's new owner after
that thread has queued on the next lock at the loan's level
(lend_walk2_sim.py, `waive` and `waive=owed`: a schedule of 907
steps, four threads, two locks, every other check holding; found
2026-11-15, PLAN.md, B1's row, w13, and the owner's to rule on).
Proved, under SC and x86-TSO (concurrency/lend_walk2_exact.lean,
e1_run, e1_unwaived): E1 holds of every thread no waive has taken a
loan from since it enrolled, so the waive is the only way a queued
level outruns its warrants. The requeue itself is
proved, of the run queue as emitted
(scheduler/runqueue2_zero.lean, requeue_zero: where it returns 0 it
wrote no word but its queue lock's two; scheduler/
runqueue2_thm.lean, requeue_moves: where it returns 1
the thread stands RUNNABLE on its queue's list at the level asked).
It is correct for any value of its first read: it reads which queue
the thread is on with no lock, to learn which lock to take, and
reads again under that lock before it acts; so the walk may call it
with its own stores pending, and under x86-TSO the first read is a
read of any value (scheduler/runqueue2_h.lean, over
model/Havoc.lean; runqueue2_tso.lean has the theorems of the
program's own TSO runs). Its caller holds no run queue lock and at
most two sleep queue locks, in ascending index (scheduler/
runqueue.h). And the walk's two properties that no theorem of the
lending modules gives: that it ends, and that the chain locks it
takes ascend. Both rest on "Rank order" below, through the order of
the adaptive classes (concurrency/adaptive.h: a thread asleep on a
lock of one class holds only locks of earlier classes, and a lock's
chain index follows its class), so a chain of blocked owners climbs
the classes and has at most one hop for each. In the walk's model
that is an assumption on the chain it is given; in the kernel it is
relied on, of every caller of adaptive_acquire, and not checked at
run time outside a debug build's held-lock stack.

Release wakes one. Releasing a contended adaptive lock clears
ownership and makes runnable one waiter, which then contends again:
since the lending switch (PEB-1099) the waiter of the best
effective level, the oldest at that level. Proved of the kernel's
turnstile, under SC on at most 8 CPUs (lendlock2_fifo.lean:
pop_first, the pop takes the first thread of the best level that
has one; wake_order_level, a sleeper at position p of its level is
taken within p + 1 pops at that level; wake_order, within
p + 1 + the better sleepers + the arrivals at better levels pops
of the lock, which is no bound while better threads keep
arriving). Before the switch it was the oldest
(turnstile_fifo.lean: the wakes of a lock take its sleepers in the
order they enrolled), a theorem of the previous turnstile, and
not of adaptive.lean's program, whose abstract turnstile has no
order (PLAN.md, proof backlog). Of the lending turnstile's bodies
(lendlock.lean, a model) the abstraction is a theorem
(concurrency/lendlock_abs_step.lean, lendlock_abs, on at most
MAX_CPUS CPUs, under SC): every state the listing reaches is
related to a state its own test reaches over adaptive.lean's
abstract block and wake, the owner, flag and state words the same,
the membership word the listing's `on`, and the wake's answer 0 on
one side exactly when it is on the other. A simulation: it carries
no bound. Ownership is not
handed off directly. The release reads the flag after clearing the
owner, the blocker re-tests the owner after setting the flag, and
both writes are read-modify-writes, which is what keeps the pair
sound under TSO (adaptive.lean, the `_tso` theorems).

No lost wakeups. A thread that tests a condition under adaptive lock M
and then waits on condition variable C paired with M is woken by any
signal of C issued by a thread holding M after the test. There is no
window between the test and the wait during which a signal can be
missed. The mechanism is the sleep-queue lock held across the switch:
the waiter takes it, tests, inserts itself and switches without
releasing it, and the thread switched to releases it only after
BLOCKED is published; the signaler takes the same lock to find the
waiter, so it runs either before the test or after the publish. The
test-and-block is therefore atomic against signalers on every CPU,
not only the home CPU, and the thread state word needs no new value.
OF THE KERNEL'S LOCK SINCE THE LENDING SWITCH (PEB-1099) what is
proved is the lending family's, under sequential consistency on at
most 8 CPUs: wake_finds_blocked and queue_lists
(lendlock2_lists.lean), waiters_flagged and flag_while_lends
(lendlock2_flag.lean), popped and sleep_st (lendlock2_sleep.lean),
and woken_within (lendlock2_wake.lean: a sleeper at position p of
its level is woken within p + the better sleepers + 1 + the
arrivals at better levels + n releases of its lock). The rest of
this paragraph, wake_coming, WAKE_MAX and every x86-TSO form in
it, is of the PREVIOUS lock and turnstile and is not the
kernel's. Proved for the previous adaptive lock in
concurrency/adaptive.lean:
wake_finds_blocked (a waker holding the chain lock finds the thread
it pops BLOCKED and asleep), waiters_flagged (the flag a releaser's
fast path reads is set while anyone is enrolled) and blocked_enrolled
(a BLOCKED thread is on its lock's turnstile or being woken), with
the turnstile abstracted to an enrolment word per thread and a waiter
count per lock, the pop to a pick of some enrolled thread, the
wake's answer to the count left or, by a choice, 1 where the count
would say 0 (the lending turnstile's answer while the lock's record
lends, lendlock.lean; the flag then stays set, which every theorem
here admits: PLAN.md, "G8n"), and the scheduler's block path to
"publish BLOCKED, then serve the chain lock". These, wake_coming
and the two bounds are of every number of CPUs up to MAX_CPUS
(adaptive.lean's NTHREADS, 8 since G8n; it was 4). turnstile.lean discharges the turnstile side of that
abstraction: its wake_finds_blocked says the waker at its CAS holds
the popped thread BLOCKED and asleep on its CPU, and fifos that the
pop took the FIFO's head. That a wake happens at all is
concurrency/adaptive_live.lean: while a thread is enrolled on a lock,
the lock is held, or a releaser is between its clear of the owner and
its wake of a thread of that turnstile, or a thread is on its way to
the lock's fast path, where it takes the lock or finds it held
(wake_coming, under SC and x86-TSO). No state has a sleeper and
nothing coming for it; the lock barges, so this is not a promise to
the thread woken. And the wake is bounded
(concurrency/adaptive_bound.lean, wake_bounded_from): while a lock
owes a wake, the CPUs waited on take at most
WAKE_MAX = S + D + 39 + n * CHAIN steps between them before a
releaser's compare-and-swap wakes a thread of its turnstile, on n
CPUs, S being the holder's section (the client's bound), D the
holder's stretch off its CPU and CHAIN = 20 a chain lock's tenure
with its spin's exit. D is assumed, not proved: a holder that is
preempted inside its section is RUNNABLE, the sleepers on its lock
wait for it to run again, and the bound charges that D steps on the
scheduler's word that a RUNNABLE holder is picked within D; lending
("Priority is lent") is what makes that independent of threads below
the best sleeper, and the lock's program does not call it yet. The
hypothesis, as the scheduler would have to prove it for D to be a
theorem (the root liveness guarantee, scheduler/root_live*): a thread
that is RUNNABLE and holds an adaptive lock is claimed, RUNNABLE to
RUNNING by some CPU's pick, within D steps of the CPUs the pick waits
on, D a function of the number of threads RUNNABLE at or above the
holder's effective priority and of the tick T, and of nothing below
that priority. In the lock's model that claim is one exchange of the
holder's own CPU (adaptive.lean, pc 47), which is where a theorem of
the loop's program would be composed in. The nearest such theorem
since 2026-11-30 is scheduler/whole4_prio.lean's `prio_bounded`: a
thread queued at a level of one CPU's queue is popped within
PRIO_MAX n TS R A, R the threads ahead of it at that level or
better, A a budget of arrivals at better levels, no worse level
counted. It is of a thread queued on one CPU's queue, on the tick's
schedules with that budget. It is joined to the lending lock's
`lent` under a stated interface (`lending_joined`, PEB-1138; "The
adaptive lock's contract", NOT KEPT, OR NOT YET); it is not composed
with this bound, of the present bodies, and D stays assumed. Of the
kernel since 2026-12-02 (PEB-1137) it is given only while the CPU's
running thread is not of a strictly better level than the queued
one, which then waits as long as that thread runs
(scheduler/INVARIANTS.md, "Preemption is bounded", the slice's
end). The
CPU waited on is the holder,
then the releaser, or the holder of the chain lock's ticket being
served while the releaser spins behind it, or a thread on its way to
the fast path; with several at once, whichever is nearest the wake.
Some CPU is always waited on (awaited_some), nothing but the wake
ends the wait (pend_exit), and an owner word that is not 0 names a
thread whose CPU holds the lock (owner_held). The count assumes the
pop's pick is good, which is the turnstile's FIFO head (fifos), the
abstract pop retrying a choice; it is of the steps of the CPUs waited
on, under SC, and with the same number of the instructions they
execute along an x86-TSO run, flushes interleaved
(concurrency/adaptive_tso.lean, wake_bounded_tso,
acquire_bounded_tso, chain_tenure_bounded_tso: the program has no
plain store, so nothing is ever buffered). It is proved of every state the invariants admit, and
the test reaches the ones that matter: its holder may be off its CPU
inside its section (RUNNABLE, and still the owner: away_owns), a
spinner that sees it so blocks, and the release wakes it
(concurrency/adaptive_progress.lean, block_reached, sleeper_woken,
asleep_pend: a run to a thread asleep on a held lock with a wake
pending, and on through the wake to its resume).
Condition variables, when they arrive, wait through the same
turnstile.

No lost interrupts (the handoff protocol). A stub sets the pending
flag with a release store, then calls stub wake. The interrupt thread
clears the flag with an acquire exchange, handles, and to block it
masks interrupts, re-reads the flag, and blocks only if it is still
clear; the thread switched to publishes the block before unmasking.
The interrupt thread is pinned to the stub's CPU
(scheduler/INVARIANTS.md), so the stub cannot run between that
re-read and the block. Under this protocol, every stub execution is
followed by at least one handling pass that begins after the stub's
store: proved in time/handoff.lean (the thread is never blocked with
the flag set, blocks only masked with the flag clear, and clears the
flag only by the exchange that precedes a handling pass), emitted as
time/handoff.c. This is the interrupt-context analogue of "no lost
wakeups", and the only way a stub communicates with a thread. A
thread-context waker on another CPU gets the same guarantee from the
sleep-queue lock ("No lost wakeups"); a stub cannot take that lock,
so a stub wakes only pinned interrupt threads, by this protocol.

Wake lists lose nothing. Every push onto a wake list is observed by
exactly one subsequent drain, which makes the thread RUNNABLE in that
pass or leaves it on its CPU's remainder for a later one, and a
thread is on at most one wake list, remainder or drainer's chain.
Proved in scheduler/wakebatch.lean over the exchange protocol above,
for any number of CPUs: the lists, the remainders and the drainers'
private chains are duplicate-free and pairwise disjoint
(chains_separate), a thread is WAKING exactly while it is being
pushed or is on one of them (waking_in_flight), the store that leaves
a remainder is to an empty word (rest_empty), and the drain's
RUNNABLE store is to the head of the drainer's own chain
(drain_pops_head). Under x86-TSO (wakebatch_tso.lean, by
model/Wait.lean) the same holds of the state with the store buffers
drained: the drainer loads a link with its RUNNABLE stores still
buffered, and what it can read stale is PENDING, on which it spins.
And of the machine with one buffer a CPU, a stub's stores and the
interrupted code's in it together (wakebatch_tso_irq.lean, by
model/TSOIrq.lean): a stub returns with its link's store pending, and
no load meets it, because a stub loads nothing and the drain, the
only code that loads, begins with a locked exchange and runs masked
(drainer_alone). Not this guarantee: that a thread left on a
remainder is made RUNNABLE, within PASSES_MAX passes of its CPU, and
that those passes come; that is scheduler/INVARIANTS.md's "Wake lists
are drained" (whole3_pass.lean, unlisted_runnable, passes_bounded;
loop_ipi3.lean, listed_enter_bounded). PASSES_MAX is proved of the
model's batch of 2; the kernel's DRAIN_BATCH is 16, and the count
with 16 is read, not proved. Relies: the drain runs only in
schedule, on its own CPU, masked (scheduler/INVARIANTS.md, "Wake
lists are drained"); ccb.wake_rest is read and written by that
drain alone, and wakelist_rearm is the reschedule interrupt to this
CPU (arch/x86_64/INVARIANTS.md, "The wake list's drain in
batches"); a stub never drains (scheduler/INVARIANTS.md, "Stub wake
is safe and bounded").

Cross-calls (the Solaris discipline). The initiator pushes the request
onto each target's mailbox, sends each target the cross-call IPI,
flushes or otherwise handles its own CPU directly (it is never a
target of its own call), and then waits for the acknowledgement count
to reach the number of targets. While waiting it drains its own
mailbox and runs any handlers found there. Hence two CPUs that
cross-call each other at once both complete, whether or not either is
masked. A cross-call (the emitted program, xcall2.lean, whose wait's
poll is masked) returns within CALL(n) = ISSUE(n) + (n - 1) WAIT(n) + FIN(n) steps of the
agents it awaits, on every schedule of the arrival's discipline
(concurrency/xcall2_call.lean, call_bounded; the discipline is
xcall2_bound.lean's `arrive IPI`): ISSUE(n) = 19 + 14 (n - 1) for the
pushes, WAIT(n) = IPI + 2 H (n - 2) + 21 for each target (the
arrival, its drain of a chain of at most one request per other
initiator, H = 16 a request), FIN(n) = 11 + H (n - 1) for the
initiator's own last poll, since every target is masked only in the
push window or the poll, and a target that is itself waiting polls.
Each masked stretch is bounded alone too (xcall2_masked.lean): the
push window within XCALL_PUSH_MAX = 4 of its CPU's own steps on every
schedule (`push_bounded`), the poll within XCALL_POLL_MAX(n) = 3 + H
(n - 1) (`poll_bounded`) and the stub, from its first instruction to
its return, within XCALL_STUB_MAX(n) = 7 + H (n - 1) (`stub_bounded`)
steps of the agents each awaits, under the same discipline: the level
itself, or, while it spins on a pending link, that request's issuer,
at the link's store in its push window. A handler's run is one step
of those counts, its body beside them. The largest of the three,
XCALL_MASKED_MAX(n), is the stub's.
Read for the kernel, IPI is IPI_MAX with the masked stretch outside
the model that delays the interrupt, INTR_OFF_MAX, and a handler's
run is one step of the model, its own bound the handler's. Every target
runs the handler exactly once per request, and the initiator's wait
returns only after the last of those runs has finished, with
acquire/release ordering so the initiator observes the handlers'
effects. A cross-call is issued holding no core lock. The initiator
waits for each target to take an interrupt or to poll its mailbox,
and a CPU that waits for a core lock with interrupts masked does
neither: were the lock the initiator's, each would wait for the
other. That is every class, not some: sleepq and rq are waited for
inside the scheduler, which runs masked, callout is taken masked, the
console is taken by whoever prints, masked or not, and nothing
declares of kstack and tcache that they never are. The rule's general
form is what the bound above rests on: an initiator holds nothing
that a CPU may wait for while masked, so a target's masked section
does not depend on the call and ends within INTR_OFF_MAX. An adaptive
lock is never waited for masked (it is not taken masked), so a
cross-call may be issued under adaptive locks, as vm's are (kva, a
space's lock, mm above them); and since no adaptive lock is taken
under a core lock, a path that reaches a cross-call through one
holds no core lock by that rule alone. A cross-call may be issued
with preemption off for a per-CPU discipline of the caller's; its
duration then counts against that discipline's bound, CORE_MAX.
Checked by reading the callers, which are few (vm/kva.c and
vm/space_vm.c under their locks, vm/space.c's evict and the boot
exercise under none); an assertion needs a count of core locks held,
which the CCB's preemption depth is not, the disciplines sharing it
(PLAN.md, proof backlog). Realised by concurrency/xcall.c,
emitted from xcall2.lean, where it is proved for any number of agents
(each theorem read back, under its name, by refinement from xcall.lean,
the same program with the poll unmasked, whose two extra primitives
store nothing),
any of which may drain any mailbox at any time (a stub on a CPU that
is itself pushing or draining is one such agent): a handler runs only
where a counted mailbox still owes the request a run, with the
arguments the initiator was called with, and a mailbox is counted
once (run_owed, push_fresh); an initiator outside its call has a
request that no mailbox owes and no drain holds (wait_covers); and a
drain holds a request, from the read of its link to its
acknowledgement, only while the initiator is inside the call
(no_use_after_return): the acknowledgement is the drain's last access,
since it frees the request with the initiator's frame. The push
window is masked. A drain that finds a request whose link is not yet
written waits for that one store, and the drain may be a stub: were
the pusher interruptible there, two CPUs calling each other could
each be interrupted inside the window by the cross-call's own stub,
and each stub would wait for a store that only the code under the
other stub can make. The wait's poll is masked too: its exchange
takes the whole chain off the mailbox, and from there to each
request's acknowledgement only that drain can answer it, so an
interruptible poll could be kept from moving by a stub that a third
CPU's calls keep running, and the initiators whose requests it holds
with it (concurrency/xcall_flood_sim.py, on xcall.lean's program).
xcall2_irq.lean proves the halves on the emitted program under an
interrupt discipline: masked, the awaited CPU is never under a stub
(spin_runnable), and a request off a mailbox and not yet
acknowledged is held by an agent that the discipline lets move
(held_moves); with the push window unmasked the deadlock is reached
and never left (lax_deadlock, dead_forever), which is what the
trusted C that xcall.c replaced did (found 2026-11-10). Not proved:
the handlers (trusted, arch/x86_64/INVARIANTS.md). Under x86-TSO
(xcall2_tso.lean, read back from xcall_tso.lean, by model/Wait.lean)
the same theorems hold of the state with the store
buffers drained, a drain spinning on a pending link counted as not
having read it; and an initiator that counted a mailbox returns with
its store buffer empty (return_drained), so no store to the request
is pending when its frame goes. A stub shares its CPU's buffer with
the code it interrupts, and the same is proved of that machine
(xcall2_tso_irq.lean, read back from xcall_tso_irq.lean, by
model/TSOIrq.lean; return_drained_irq), with
nothing assumed of the hardware at an interrupt: the stub's first
access is its mailbox's locked exchange and its last store is
followed by the acknowledgement's locked add, so no load is ever
forwarded from the other level's store. The
first handler is vm's TLB flush; the stop for panic is a vector of its
own and is never waited for. Exercised at boot (arch/x86_64/boot/
start.c: every CPU runs the counting handler once per call, and the
busy threads cross-call every CPU each round, so CPUs call each other
at once and every wait returns).

No lock above the core is touched masked. An adaptive lock is
acquired and released by a thread, with interrupts unmasked and no
core lock held: never by a stub, never by a cross-call's handler,
never inside a masked stretch. The holder is preemptible and may be
interrupted, and the stub that then runs on its stack takes no lock.
So a section of an adaptive lock, however long, delays that lock's
waiters and no interrupt: INTR_OFF_MAX has no term for any adaptive
lock's section. (A holder may itself mask inside its section for a
bounded window of the core's: a core lock's section, or the
cross-call's push window and poll, as vm's shootdown does under kva
and a space's lock. Those windows are INTR_OFF_MAX's own terms,
whoever's lock is held around them. No emitted program of the file
layer has even that: proved, below.) One exemption, exact: the boot
CPU's bring-up on its idle thread before its first unmask
(arch/x86_64/boot/start.c fills the frame allocator, the slab and
the first arenas under their locks: seven sites of frame, slab and
kva). Until that unmask no
interrupt exists, one CPU runs one thread and every lock is free
where it is taken; the root INVARIANTS.md's "Interrupt latency"
counts from it. What holds the sentence, each part by its kind
(PLAN.md, x-tmpfs-busy; the owner, 2026-11-25: "it should be the
case that the lock isn't held with interrupts disabled. ...
(Please prove and assert this.)"):
  Proved, of emitted programs (files/unmasked.lean, restated in
    Guarantees.lean under "Interrupts are threads" and "Stubs are
    bounded"; no sorry). `never_masks`: a program none of whose
    instructions writes the interrupt flag ends every path of its
    instructions with the flag as it began. Its instances, each
    `Unmasked prog`, a CPU that enters unmasked is unmasked at
    every instruction, so at each acquire, through each section
    and at each release: the lock's own two bodies (the
    kernel's, the lending ones, with the walk and the turnstile
    inside them: concurrency/adaptive_lending.lean,
    lending_acquire_unmasked and lending_release_unmasked; the
    previous ones, concurrency/adaptive_present.lean,
    adaptive_acquire_unmasked
    and adaptive_release_unmasked: the slow path and the block's
    call included; it is a clause of what any bodies owe to stand
    behind the lock's contract, `Behind.unmasked`) and every
    emitted client of
    the files layer (files/INVARIANTS.md, "No file is resolved in
    interrupt context", lists them). And `*_clean`: none of the
    calls and primitives of a stub's program, its callees' bodies
    inlined, names an adaptive lock's, a core lock's or a block's
    operation: the timer's, the reschedule's, the serial port's,
    the keyboard's, the spurious and the network device's stubs
    (the programs STUB_MAX is proved of), the cross-call's drain
    and XCALL_SPACE_LEAVE's emitted handler.
  Checked by every build, NOCHECK=1 too (tools/stubcheck.py, the
    build's last line): in the linked kernel's object code, from
    every function a C file hands to intr_register (the eight
    stubs; the cross-call's handlers through xcall_run's switch)
    and from the scheduler's pass (schedule, sched_irq_exit), the
    call graph reaches no adaptive_acquire or adaptive_release, no
    block (turnstile_block, sleepq_block, sched_block) and no
    function of an object under files/. Indirect calls are
    failures unless a switch's table read from the image or a
    reasoned line of tools/stubcheck.allow: the stubs need none;
    the pass has one cut, panic.
  Asserted at run time, at every acquire and every release of
    every adaptive lock (concurrency/lockorder.c's checked_self and
    __wrap_adaptive_release, permanent since PEB-1129): masked, inside
    an interrupt entry or after the boot CPU's first unmask, panics,
    naming the class, the caller and the thread. Until this grain the
    check was masked AND inside an entry, which let any masked acquire
    outside a stub through at any time. It is in the checker and
    not in the emitted lock: the checker knows the class and the
    caller, and the lock's body is
    inlined by text into every client's proof, so one instruction
    more in adaptive.lean moves every pc of all of them.
  Read, not proved, checked or asserted: that a CPU enters an
    emitted program unmasked (the callers are trusted C; the
    assertion is what watches them); that a trusted primitive an
    emitted program calls returns with the flag as it found it (a
    core lock's section and a block restore it:
    arch/x86_64/hal/masked_ends.lean has their ends); that the
    file layer's trusted C (files/tmpfs.c, calls.c, vfs.c and the
    rest) writes no flag (it calls no intr_ function: read); that
    masked stretches other than the stubs and the scheduler's pass
    (a core lock's section, the cross-call's window and poll)
    take no adaptive lock, which the acquire's own check of core
    locks held and the assertion above watch at run time.

Blocking is honest about its context. Nothing blocks in interrupt
context, while masked, or while holding a core lock. For the
adaptive lock's block this is the Guarantee above; of the stubs and
the scheduler's pass, tools/stubcheck.py finds no block reachable.

Preemption is disabled only by core locks and per-CPU disciplines,
both bounded by CORE_MAX, and re-enabling enters the scheduler if
need-resched was set meanwhile.
