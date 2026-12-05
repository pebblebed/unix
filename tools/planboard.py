# Copyright 2026 Pebblebed Management Company, LLC.
# Writes doc/plan-board.html, the Punix plan board (one HTML page):
#     python3 -I tools/planboard.py
# Its first section is PLAN.md's HANDOFF section, read from PLAN.md,
# which is the record of where things stand. The decisions, the
# built items, the lanes of open work, the calls and the limits
# below it are this file's own tables. The coordinating session
# keeps them: at each landing and each decision of the owner's it
# edits the tables, runs this script and publishes the page again.
# LAST BROUGHT UP TO: 2026-11-27, 23:45 UTC (from 2026-11-16).
# The "Trusted and emitted" table is counted from the tree at each
# run. The answers and calls of 12 to 16 November are kept, word for
# word, in tools/planboard_archive.py and printed folded shut.
import html

import os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'doc', 'plan-board.html')
_plan = open(os.path.join(ROOT, 'PLAN.md')).read()
_a = _plan.index('HANDOFF, ')
HANDOFF = _plan[_a:_plan.index('\nStatus: ', _a)].strip()

ROAD = [
    ("1", "Boot and print", "Multiboot, long mode, serial and VGA", "done"),
    ("2", "Exceptions", "A fault prints a frame and halts", "done"),
    ("3", "One core ticking", "x2APIC timer, the tick stub, idle", "done"),
    ("4", "Scheduling", "Threads, preemption on interrupt return", "done"),
    ("5", "All cores", "Four CPUs, stealing between run queues", "done"),
    ("6", "Handoff and time", "Timer threads, callouts, the reschedule IPI", "done"),
    ("7", "Scheduler loop", "schedule and sched_finish proved, emitted", "done"),
    ("7b", "Loop composed", "Proved of its real run queue and wake list", "done"),
    ("7c", "Adaptive lock", "With turnstiles, under SC and TSO", "done"),
    ("7d", "Procedure specs", "Prove against an abstract body, link by check", "done"),
    ("7e", "Scheduler's bounds", "Proved of the scheduler the kernel runs since 28 November; some terms still counted by hand", "part"),
    ("8", "Memory", "Frame allocator proved, slab over it", "done"),
    ("8b", "Dynamic threads", "Records from the slab, exit, a reaper", "done"),
    ("9", "Virtual memory", "TLB model, shootdown, address spaces, copy-on-write", "part"),
    ("10", "User mode", "Ring 3, syscall entry, copy primitives", "done"),
    ("11", "Processes", "clone, exec, exit, wait, signals", "done"),
    ("12", "Syscall surface", "musl and Go run; 48 judge programs agree with Linux", "part"),
    ("13", "Files and console", "VFS, pipes, the terminal", "done"),
    ("14", "Boot to shell", "busybox ash, a scripted session matches", "done"),
    ("15", "Job control", "Groups, sessions, stop and continue", "done"),
    ("16", "Poll's wait queue", "Event-driven poll", "done"),
    ("17", "Keyboard and display", "PS/2 on IRQ 1, an interactive console", "done"),
    ("18", "Interrupt-off bound", "Masked loops batched, the bound defined; its table has gaps", "part"),
    ("19", "A writable filesystem", "tmpfs: files, directories, links, attributes", "done"),
    ("20", "Mount and unmount", "mount(2) of a tmpfs with options, read-only, busy in constant time", "done"),
    ("21", "FUSE", "A user-space filesystem serves lookups and reads; writes are held", "part"),
    ("22", "Go programs", "epoll, eventfd, timers; a Go hello and a Nebula node run", "done"),
    ("23", "Network by a daemon", "A frame device; TCP, UDP and names through netd; servers are held", "part"),
    ("24", "Local sockets", "Pairs, descriptor passing, abstract names; paths are held", "part"),
    ("25", "One mm a space", "Groups that share an address space share its lock; the count proved", "done"),
    ("26", "One exec a group", "Two threads in execve at once: one wins, the other exits", "done"),
    ("27", "Calls by contract", "A client proved against a callee's contract, not its code", "done"),
    ("28", "The lock sealed", "A change to its code proves no client's invariant again", "part"),
    ("29", "Lending proved", "The priority-lending lock keeps both its promises, with stated limits; not joined to the scheduler; lending is off", "part"),
]

HZ = {
    "lock": "adaptive lock, its clients",
    "sched": "scheduler/, interrupt chain",
    "space": "vm/space family",
    "proc": "proc/",
}

# card: (kind, title, detail, hazard or None, waits-on or None)
LANES = [
    ("Y", "Synchronisation", "The adaptive lock is called by a written contract (PEB-1115) and sealed (PEB-1124, 26 November): a change to its code proves no client's invariant again. Since 28 November it also breaks no hand-written line above the lock, and the real priority-lending lock is proved to fit behind the same contract. By 30 November both of the lending lock's promises were theorems of that same code, each with limits that were filed as their own work. Two of those landed on 2 December: the two halves of the lending promise are joined in one statement, and the acquire bound now covers a holder that is itself waiting for another lock. Lending has been ON in the kernel since 4 December: the lock the kernel links is the lending lock, emitted from its proved model. The question of a newcomer passing a waiter was decided by the owner on 2 to 4 December (the lock hands off, by a gate word, with one change to close a hole); that work is the next large piece and starts in a fresh session. Still open: the bound's size, and x86's memory model.", [
        [("Proof", "Theorems that name a program counter by number, restated through the contract's map (PEB-1125, first piece)",
          "LANDED 28 November. Every statement that named a pc of a client's program by its number is restated through the contract's map. Measured against three changes to the lock's code (the head of acquire, inside its loop, the release): no hand-written line above the lock breaks, and four generated files are rewritten by one command. The contract's pin gained one declaration and changed none.", "lock", None),
         ("Proof", "x86-TSO theorems from the abstract listing (PEB-1125, second piece)",
          "Each client's x86-TSO theorem is checked today by evaluating its whole listing with the lock's code inside it. One statement about the lock's code, proved once, would give every client's. SCOPED 5 December, not started, and larger than the three to four days first written. The eleven theorems are of the old lock, whose code never writes memory plainly; the lending lock now in the kernel does, so no client's proof carries over by renaming. Three pieces: (A) the lending lock's own proof under x86's memory model, for the code the kernel links (PEB-1140; weeks); (B) one theorem that joins a client's proof to the lock's (4 to 6 days once A is stated); (C) each client's proof restated over its short abstract program (10 to 12 days). C needs neither A nor B if done against the old lock's contract, so it can go first and to a separate session. Cost to be said: the carried theorems hold for at most eight CPUs, where today's hold for any number.", "lock", None)],
        [("Proof", "Priority lending, stage 1: the lending lock's code meets the present contract (PEB-1098)",
          "LANDED 28 November. It is a theorem (lending_behind) that the real lending acquire and release, 229 and 115 instructions, do to a caller exactly what the contract says: they change the owner word at three instructions, which are the contract's own, everything else they do touches only state that is the lock's, and they never touch the interrupt flag. As written the model missed by one instruction in each body and shared variable names with every one of the lock's fourteen users; both were mended by renaming on the lock's side, with no change to the contract or its pin. Thirteen users pass the one mechanical check as they are; the fourteenth needs two lines at the switch. The build's seal check now lists 50 modules that can see the present lock's code, where it listed 86. No C changed and the kernel image is identical; lending is still off. Not run: the build of everything above the lock with the lending lock in its place.", "lock", None),
         ("Proof", "Stage 2: the present bound on acquiring is kept",
          "LANDED 29 November, with limits. It is a theorem that a wanted lock is taken within a bound, of the lending lock's real code (twenty new proof modules; a theorem ties the 412-instruction program the bound is about to the bodies stage 1 put behind the contract). No unproved step, no new assumption, the contract's pin unchanged. The limits, each filed: it held only while the lock's holder was not itself blocked waiting for another lock, which was mended on 2 December (PEB-1139, row Y7); it is proved for the simple memory model and not yet for x86's (PEB-1140); and the bound grows exponentially with the number of lock classes: about 2.1 million model steps for a test arrangement of three classes at four CPUs, where the kernel has sixteen (PEB-1141). It also promises that the lock is taken by somebody, not by the thread that wanted it: the lock lets a newcomer take it ahead of a waiter.", "lock", None),
         ("Proof", "Stage 3: a holder that has been lent priority runs within a bound",
          "LANDED 30 November, as two halves, joined on 2 December (next card). The new guarantee is meant to read: while someone sleeps on a lock, its holder is not kept off a CPU by threads of lower priority than the sleeper. The halves: the lock's (the steps the lock itself takes to lend a holder that is off its CPU the best sleeper's priority are bounded) and the scheduler's (a queued thread is popped within a bound that counts only threads at its priority or better).", "lock", None),
         ("Proof", "The join: a lent holder runs within one bound (PEB-1138)",
          "LANDED 2 December. One machine-checked statement where there were two proofs and a paragraph between them: the lock's steps plus the scheduler's steps, until the holder is back on a CPU, are within the lock's bound plus the scheduler's priority bound, with the timer tick and the count of threads ahead appearing in it. The scheduler's bound now also holds from any point of a run, whatever arrived before. Proof only: the kernel image is byte for byte the same, and the contract's pin is unchanged. What it does not do is derive the glue between the two models; that is assumed, in one named list (next card).", "lock", None),
         ("Proof", "The join's assumed interface, derived (PEB-1142)",
          "The join assumes four things, in one structure: that the holder resuming is the same event as the scheduler picking its thread; that the holder's thread was put on a run queue; that it was queued at no worse than the priority lent; and that the tick behaves as modelled. The third is used by no proof yet. The step that moves the holder to its new queue after a loan is outside the joined statement and is the first piece: it is already proved code, to be brought in as a third party to the run. Two further limits: 'nothing below the sleeper's priority delays the holder' is exact only for threads pinned to a CPU, and since the slice-end fix (S4) the kernel gives the bound only while nothing of strictly better priority is running on that CPU. Not started.", "lock", None),
         ("Proof", "The lending bounds under x86's memory model (PEB-1140)",
          "The bounds are proved for the simple memory model only. Carrying them is mechanical once the statements stop moving.", "lock", "the hand-off's route, being measured (Y7), which decides whether the statements change again"),
         ("Proof", "The acquire bound's size (PEB-1141)",
          "Exponential in the number of lock classes; at the kernel's sixteen it says nothing useful. The feasibility report is in (2 December): part of the growth is real, because the lock holds one internal lock while it waits for the next; a tighter count would still not be polynomial, and getting it means rewriting about 3,600 lines of proof. The other way is a change to the lock, letting go of its own internal lock before walking up a chain, which makes the cost grow by addition. That is a change to the lock's code, so it is best made with the hand-off.", "lock", "the hand-off's route, being measured (Y7)"),
         ("Feature", "The lending switch (PEB-1099)",
          "The lending lock's C, emitted from the proved model, replaces today's. The C written by hand on a side branch on 16 November is not what lands. Two things it must carry: the lending walk takes a run-queue lock while holding sleep-queue chain locks, which has to be measured against the lock-order checker's panic of 28 November before lending is on; and the scheduler's bounds take the lock's hold time as a parameter, which lending changes (63 steps where the longest today is 53). The lock's users' x86-TSO proofs are where the switch costs work unless that argument is first moved to the lock's side (Y1's second piece). Since 4 December the switch is also the cure for a fault the test set shows (the priority inversion, PEB-1157), so whether it goes in before the hand-off lock is the owner's decision (see the decisions above). Checked on scratch for that decision: every one of the 12 users of the lock's contract passes its check under the lending lock as it stands, and the tool that prints C from the model prints all seven of the lending lock's functions with no change to the tool. Estimate for the switch now: 7 to 9.5 working days. IN FLIGHT since 4 December, when the owner put it ahead of the hand-off lock, and by the evening of the same day at its last step. It was cut into seven pieces, each behind the whole test set. Landed: the lending record moved into the lock itself; the lending lock's C printed whole from the model and compiled in every build without being linked; the test for the cure, switched off; every theorem about every user of the lock restated and proved over the lending lock (seventeen new proof files, no change to the kernel); and the step that makes a lent priority actually move the borrower in the run queue, with the one new lock-order rule that needs. The whole test set passed here on the last of these. SWITCHED IN on the evening of 4 December: the kernel's lock is now the lending lock, printed from its proved model; the old lock's C is gone. The whole test set passed on it in the working session (and is being run again here). The lock's fast path, the case where nobody else wants it, is the same instructions as before; the kernel grew by one page. The test for the cure now runs in every boot check and passes: the waiting thread gets the lock in about 22 timer ticks where before it never did within 600. On the way the switch found and mended one real fault (a recycled thread record had a count zeroed that the proved model keeps), and its first test run failed once for a reason that was the test's (the cure's test, finishing early now, used up a small boot-time pool of thread records that the network device's thread needs; the test now waits for boot to get past that). Counted since: the thread-storm test hung in 0 boots of 400, against about 10 before, and the cure's test passed 40 boots of 40. The whole test set passed here too. The switch weakens one stated number, and says so: see the interrupts-off bound's card in the Interrupt delivery row (PEB-1165). NEXT, planned, 4 to 5 working days: one change to the proved run queue that does two things. First, the thread that lends its priority moves the borrower with interrupts off, so that short hold has a fixed length; the lock-order checker then tells a lender by a mark the lender sets, not by whether interrupts are on. Second, the count of priorities taken back (the decision above). Both go in one change because the proof owed for the interrupts-off bound is tied to the exact shape of that code and should be written once. After those two, a clean-up. The first half LANDED late on 4 December (interrupts off for the lender, done by a three-line wrapper that a new build check pins to its one caller), and the whole test set passed on it here. The second half, the count, now also carries the second part of the mend for a fault found by reading the same evening (PEB-1169, in the Threads and processes row: the timer judges a running thread by a priority that can be out of date). Both LANDED late on 4 December, behind the whole test set. The count is in the proved run queue; the panic limit ships set to 'none'. Measured so far: on the kernel's real locks no waiting thread lost a lent priority even once in 24 boots, so the boot checks now fail above 16, a margin and not a proof; a hand-made stress test reaches thousands. What is left of the switch: two proofs owed, both in the Interrupt delivery row and both with the same session (that the run queue's lists survive a lender and the scheduler together, PEB-1171, and then the restated interrupts-off bound, PEB-1165), and a clean-up. ALL THREE DONE by 5 December: both proofs are theorems (the interrupts-off bound's new figure is held for your choice), the clean-up landed, and the kernel's bytes did not change through any of it.", "lock", None)],
        [("Proof", "Contracts for vnode_get and vnode_put (PEB-1123)",
          "The owner's first question about modularity. \"The real put refines the decrement loop\" already goes through the contract theorem. \"The loop is one atomic step\" needs a second form of contract, about the size of the first. What a caller needs of the two is written down from a real client, the tmpfs count of uses.", None, None)],
        [("Proof", "A thread's identity, joined to the scheduler (PEB-1123)",
          "The lock's model takes \"CPU c runs thread c + 1\" on trust. The scheduler proves a thread is on one CPU or one queue, which is the fact needed. No theorem joins the two. The scheduler proof port it waited for is done.", None, None)],
        [("Proof", "Locks taken on a condition, and one declaration of a lock's words (PEB-1123)",
          "The pipe and the tmpfs hand-out take a lock only on a condition, inside a loop, so each proves exclusion by its own clause and not by the contract's. Not needed for the seal; two real clients would use it.", None, None)],
        [("Feature", "The lock-order checker has no free class (PEB-1118)",
          "All sixteen classes of sleeping lock are taken. A new lock must share one, as the local sockets' name lock shares the pipe's.", None, None)],
        [("Proof", "A holder that is itself waiting for another lock (PEB-1139)",
          "LANDED 2 December. The acquire bound no longer stops where the holder of a wanted lock is blocked on a second lock: through a chain of such holders (A waits for B's lock, B for C's) the wanted lock is taken within the old bound times the number of lock classes. A three-CPU example of such a chain is checked in the build, so the statement is not empty, and every case the old theorem covered is still covered. Proof only; the kernel image is byte for byte the same. What it does not say, and cannot for this lock: that A itself gets the lock within a bound. The lock lets a newcomer take a just-released lock ahead of the thread woken for it, and nothing bounds how often. With nobody barging the bound covers the whole wait, and that is proved as its own statement. The lock in the kernel today has the same limit and always had.", "lock", None),
         ("Proof", "A bound for the particular waiter (PEB-1144)",
          "In flight since 3 December, when the owner chose the gate word. The owner decided on 2 December: the lock hands off, but only to a waiter that has already lost once, and before the lending switch. Two ways to build it were measured the same day on scratch copies; nothing landed. A true hand-off, where the release writes the next owner into the lock, cannot be built behind the contract at all: the checker that ties real code to the abstract lock has no rule for a release that names the next owner, so the checker, eleven pinned statements, the present lock and about 35 families of proofs above it would all change. Weeks. A reservation, where a waiter that has lost reserves the lock for itself in a private word and other threads that see the reservation stand aside, fits behind the contract unchanged (checked on the scratch code) and passes the lock's simulator on 41 million steps. It promises less: after losing once a waiter can still be passed once by each thread that had already looked before the reservation was written. Eleven to thirteen days. Found for both: the known starving schedule never sleeps, it spins, so 'has lost' must count a thread that spun out. A third way, a private gate word a thread must take before it may try for the lock, was measured the same evening: it fits behind the unchanged contract too, hands off exactly, needs nine to eleven days, and costs two more locked instructions on every uncontended acquire-and-release pair. None of the three makes 'passed at most once' a count; each gives a bound. On 3 December the owner chose the gate word, accepting that cost. It is being built in day-sized pieces beside the lending lock, each behind the whole test set: first the lock's code and the check that it fits the unchanged contract, then the bound for the particular waiter, the wake-up and progress theorems for the new release, and the limit on how often a queued thread can have a lent priority taken back in one wait. The kernel's own lock does not change until the lending switch (Y2). First piece LANDED 3 December: the gate-word lock as a model beside the lending lock (443 model instructions; it emits no C), and the proof that its acquire and release fit the unchanged contract, so every proof above the lock carries over to it without being looked at again; the first of them is carried as a check. The owner word is written at exactly the two places the contract names. Not yet proved: anything about the states the new lock can reach, which is what the remaining seven pieces are (that the gate excludes, that every sleeper is woken, progress, lending, the bound for the particular waiter, the limit on loans taken back). Until then those rest on its simulator, which passes with every planted fault caught and the known starving schedule no longer starving. The whole test set passed in the working session and here. The working session's estimate for all eight pieces is 13 to 16 days. Second piece LANDED the same day: the first facts about every state the new lock can reach, on any number of CPUs. The lending lock's basic invariant carries over to the new code (mutual exclusion, release only by the owner, the order locks are taken in), and over it the gate's own facts are proved: the lock's owner word is always either free or the gate's holder, a gate has one holder, and a thread that holds the gate always wins the lock at its first try. These took hours, because proofs that do not mention the gate carry across mechanically; the next layer (the queue of sleepers) does not, and a revised estimate comes with it. One figure to set beside the measurement: with threads at mixed priorities a waiter that had lost was passed up to 12 times in the simulator, against 5 with all at one priority, because strict priority lets better priorities through. Pieces three to seven LANDED 3 and 4 December, so seven of eight are in. Proved now, of the new lock on any number of CPUs: its queue of sleepers is well formed and every sleeper is woken; a thread the gate is handed to is a real sleeper; priority is lent through the gate as it is through the lock (one of those theorems needs a new assumption, that no release is caught between clearing the lock's owner word and freeing the gate, and the seventh piece must say what that does to the lending promise); a bound for each stretch; and progress: a lock that is wanted is taken by somebody within a stated bound, about one slow release longer than the lending lock's. Remaining: the tie to the lending promise and the limit on loans taken back. ONE OPEN POINT, raised by the working session before the seventh piece. A thread that is handed the gate takes the lock within a fixed number of steps and nobody can get in ahead of it. But between the moment a thread loses and the moment it is handed the gate there is no bound, as the lock is written. The cause is one path in the release: a release that found no sleepers frees the gate, looks again, and if a sleeper has arrived wakes it without the gate, so it can lose again. That stretch is what the design was chosen for. A small change to that path closes it on the simulator and is now the owner's decision (see the decisions above); nothing of it lands on main until he answers. The seventh piece landed on 4 December with what is true either way: the handed thread's bound, and that the hand goes only to a thread that has lost. The working session's whole test set passed on every piece. Here: clean on the third; on the fifth and on the sixth one differential program of 48 failed, a different one each time, on kernel bytes that had passed, and neither is the lock's (PEB-1157, PEB-1159); the seventh's run here follows.", "lock", None)],
    ]),
    ("S", "Scheduling", "Since 17 November the kernel enqueues by a newer run queue than the one its bounds and liveness were proved of. The port that fixes that is done (28 November): safety, the bounds and liveness are theorems of the running program. Of the scheduler's sixteen stated guarantees the build still counts none as fully backed, twelve in part and four not; the re-tally under the owner's rule of 28 November, that a named hardware assumption does not stop a guarantee counting as backed, is queued with what else the port left. On 1 December a new thread began to be placed on the next CPU in turn. On 2 December a priority inversion at the end of a time slice was fixed in the timer tick; the liveness theorems had described the fault faithfully, and the kernel's promise is now strict priority.", [
        [("Proof", "The scheduler proof port (PEB-1095)",
          "DONE 28 November, in six landings. The scheduler program the kernel runs refines the older one, so its safety theorems are carried across one simulation. A whole scheduler pass is bounded by a theorem of the running program, with the lock's hold time a parameter: 9,591 model steps at four CPUs (10,383 before the lock-order checker was made constant-time on 3 December), 4,883 of them the scheduler's own. The timer code's share, the whole interrupt-off chain and liveness followed: a starved thread is picked within 9,993 steps plus a time slice at four CPUs, where the older scheduler's bound was 11,756. The qualifying sentences are out of the documents, and the scheduler's page now says what a layer above may rely on.", "sched", None),
         ("Proof", "A queued thread is popped within a bound that counts only its priority and better (part of PEB-1098)",
          "LANDED 30 November. Of the scheduler the kernel runs: a thread queued at a priority level of one CPU's queue is popped within a bound that counts the threads ahead of it at that level, a budget of arrivals at better levels, and nothing below. Two limits found on review: the theorem also restricts what arrived before the count begins, which the join (PEB-1138) is removing; and its file's heading claims a separate theorem for equals that is not there (it is this one with a budget of nought).", "sched", None),
         ("Proof", "What the port left (PEB-1130)",
          "Starvation freedom among equals is now the priority bound above with no better arrivals, not yet a theorem under its own name; part of the wake lists' drain stays tied to the older scheduler. The scorecard re-tallied against one named list of hardware assumptions. The simulator and the older proof families. An assertion that the preemption count covers held locks. Ready, not started.", "sched", None)],
        [("Feature", "Placement at creation (PEB-724)",
          "LANDED 1 December. A new thread that is not pinned is made runnable on the CPU after its creator's, in turn, so the threads one creator makes in a row spread over the CPUs. Trusted C; nothing of it is proved. A judge program for it is in the differential tests, and two tests that failed now and then under emulation have not failed in the boots measured since.", "sched", None),
         ("Feature", "Pull by level (PEB-726)",
          "An idle or a busy CPU takes a better head from another queue. Since 2 December it also carries the complete form of the slice-end fix (S4): the scheduler's pick limited to the running thread's priority or better, inside the proved program, with the liveness and priority theorems restated once. That is five to eight working days by the measure taken: 72 proof modules read those programs.", "sched", None)],
        [("Measure", "A thread made, or ended, waits a tick before the other side runs",
          "A round of the exec race's judge costs about 85 ms here against 20 ms on the reference kernel. Measured on 25 November and not looked into. Noted on PEB-724.", None, None)],
        [("Finding", "At the end of its time slice a thread gave its CPU to a worse priority (PEB-1137)",
          "LANDED 2 December. The scheduler picks the next thread while the outgoing one is on no queue, so at the end of a slice it saw only what else was queued and took it, whatever its priority. The timer tick now looks first: it interrupts the running thread at once for a better priority waiting on its CPU, at the end of its slice for an equal one, and not at all for a worse one. Measured over 40 boots each way on four CPUs: the share of ticks at which a better-priority thread was left waiting fell from about 23 in a hundred to about 3, and the new test passes 40 of 40 where it failed 40 of 40. The fix is about forty lines of trusted C, so the guarantee is read and measured, not proved. Proved: the longer tick handler still ends within a bound (127 model steps, where it was 43), and the longest interrupts-off stretch did not grow (12,012). The liveness and priority theorems are unchanged and still describe the old, more generous behaviour; the pages say so wherever they cite them. No user program can use strict priority to starve the kernel's own threads: none of those runs at a worse priority than user code. The remaining 3 in a hundred are thought to come from a pass begun by a wake-up, which the next tick mends; closing that is part of pull by level (S2). 243 boot checks now.", "sched", None)],
        [("Finding", "A boot check failed now and then under emulation: the requeue case's two-round margin (PEB-1143)",
          "LANDED 2 December. The boot case that requeues threads from several CPUs at once allowed a test thread to wait at most two rounds. Over 40 boots that check failed in 8 on today's kernel and in 3 on the kernel before the slice-end fix (S4); in longer boots a thread waited as many as 11 rounds and then ran. No thread was ever lost and none was ever at the wrong priority. The cause was not priority: each time the test lends a queued thread a better priority and takes it back, the scheduler puts the thread at the back of its own level's line, about 3,500 times a round, and on one CPU that line also holds three or four of the boot exercise's threads that never give way. The two-round margin was the test's own and no theorem. The check now judges the property itself: after each round comes a quiet stretch where nothing is requeued, and every test thread must run in it. A thread found on no queue and running on no CPU, looked at twice, fails the test as lost; one still queued at the limit is reported as out of time, with where it stands and behind what. The rounds waited stay in the output as a note. Measured: 40 boots of 40 pass, the quiet stretch taking 3 to 19 ticks against a limit of 140; a kernel that drops a thread on purpose fails with the lost line. The whole test set passed here on the landed commit: 245 boot checks now. A follow-up landed the same day: a thread whose record names a queue that does not hold it is also reported as lost, and a kernel made to do that on purpose fails the test. Two findings passed on: going to the back of the line when a loan is returned is a policy question for the lending switch (PEB-1099), and threads piling on one busy CPU is one more case for pull by level (PEB-726). Also landed: a failed boot or differential run names each failed check and keeps its log, and the case can be run alone.", "sched", None),
         ("Finding", "The socket test's frame count was off by two, once (PEB-1146)",
          "Seen once on 2 December in a whole boot run; the same case alone then passed 12 boots of 12 on the same kernel, and four whole runs earlier that day passed. The test counts free memory before and after its rounds and waits for two readings 50 milliseconds apart to agree; two frames were still held. It reads as the test's settling margin and not a leak, and that is a reading, not a finding. To do: reproduce with logs kept, say what holds the frames, and make the check judge a leak directly.", "sched", None),
         ("Finding", "A reference-kernel message can land on a test program's last line (PEB-1151)",
          "Seen once on 3 December in a whole differential run: one program of 48 failed alone, then agreed on all 106 lines when run by itself, and the whole set passed. This kernel's lines were right. The differential test runs each program as the first process on a reference Linux kernel; when the program exits, Linux prints a panic message, and that message landed on the program's last line before its newline. The harness strips this kernel's messages from its own log and not the reference kernel's from the reference log. To do: make the comparison unable to fail on a reference-kernel message, shown by a test that injects one mid-line. Like the card beside it, a fault of the test harness and not of the kernel.", "sched", None),
         ("Finding", "The test set needs a C library from one outside host, and it went down three times in a day (PEB-1154)",
          "The differential tests link against musl 1.2.5, fetched from musl's own site. On 3 December that site refused connections three times, about an hour each; twice a finished piece of work waited on it. No session used another library in its place. Mended that day, on the owner's choice: the build now fetches the release file and requires its exact checksum, falls back to the source repository and requires its exact commit, and refuses to build from source that differs. The library built is byte for byte the one used before. Not mended: the release site and the repository go down together, so a new container started during an outage still has no library and cannot run the tests. A copy on a host that is not musl's closes that. DECIDED by the owner on 4 December: add a copy on GitHub. Prepared the same evening and tested, not yet pushed: the release file kept in the project's own repository and tried first, held to the same checksum; built from it with the network cut off, the library is byte for byte the one the tests use today. It waits on one word from the owner: the repository's copyright notice says it covers every file, and this file is musl's, so the notice needs a sentence saying so.", "sched", None),
         ("Finding", "The futex same-word test hung once on the reference kernel (PEB-1159)",
          "Seen once, 4 December, in the whole gate on the sixth gate-word piece. This kernel's lines were the expected ones; the reference Linux run counted 65 sleepers where there were 66 and never finished. Alone the program then passed 10 runs of 10. The reading, not confirmed by a reproduction: the test parks each sleeper on one word and moves it to another, and on Linux a sleeper whose sleep is restarted (by a signal, or a wake-up meant for nothing) goes back to the first word, where the test never looks again. A fault of the test on the reference side, like the two cards above it. To do: make the test sweep the first word again before it counts, and write down what this kernel does in the same case.", "sched", None),
         ("Finding", "The thread-storm test's memory check fails in about 1 boot in 40, and the fault is the test's (PEB-1160)",
          "LANDED 4 December. A different matter from the hang of the same test. At its end the test checks that every owner of memory holds exactly the frames it held at the start; in 11 boots of 387 it reported that they did not. Measured with a counter added on scratch: in every failing boot the kernel's small-object allocator had exactly the same objects in use, kind for kind, and held one frame more or one frame fewer for them (6 boots more, 5 fewer). Nothing leaked and nothing was lost; the same objects had come to sit in a different number of frames. The test's premise was wrong. Two earlier readings of mine and the working session's were also wrong and are withdrawn; the session tested its own proposed fix on 400 boots before landing it, and it changed nothing. The mend, now landed: the test checks every other owner exactly and checks free memory plus the allocator's as one sum. Measured after: 0 failures of that check in 390 boots, where about 9 would have been expected before. The whole test set passed on it in the working session and here. The exact form, later, has the kernel count objects in use for the test; that, and a side fact (one size of object sits about one to a frame where four fit), are filed as PEB-1162.", "sched", None),
         ("Finding", "A boot check of the user-space filesystem code reads a count before it is written (PEB-1161)",
          "LANDED 4 December. Found while testing the explanation of the hang: with the boot checks' busy threads given the same priority as everyone else, 3 boots in 150 died in this check. The check starts two requests, has them answered in the other order, and then confirms a count the answering thread keeps. That thread adds to the count just after it sends the second answer, and nothing makes the check wait for the add. The filesystem code did the right thing in every failing boot; the check looked too soon. Today's priorities hide the race rather than prevent it, which is the kind of thing the owner wants made loud. Shown both ways on scratch: widening the gap fails 4 boots of 6, and one line that waits for the count passes 10 of 10. That line is the mend, and it is in. The whole test set passed on it in the working session and here.", "sched", None)],
    ]),
    ("I", "Interrupt delivery", "INTR_OFF_MAX is the longest the kernel runs with interrupts off. Since 28 November its theorem is of the program the kernel runs, in the one build the kernel has: 11,113 model steps at four CPUs. Some of its terms are still hand counts, and one of those was found wrong by a factor of three.", [
        [("Proof", "The interrupt-off bound of the kernel as it runs (part of PEB-1095)",
          "A theorem of the running program since 28 November. At four CPUs, in model steps: 11,113 (1,293 before the pass, 9,597 the pass, 223 after). It was 12,012 until the lock-order checker was made constant-time on 3 December; the build with the checker off, and its separate figure, are gone. The pass and the timer lock's wait are theorems; the checker's own steps and the code on the way back to user mode are counted by hand. It is of a kernel that has not panicked, with lending off. Two panics were added to make the pass bound unconditional: a run-queue lock taken above one other lock, and a blocking pass that releases a lock it does not hold alone.", "sched", None),
         ("Proof", "With lending on, the run queue's lists stay well formed when a lender and the scheduler run together (PEB-1171)",
          "DONE and closed on 5 December: proved, the last piece at 05:43 UTC, and the project's pages brought into line at 06:06. The run queue is a set of linked lists of threads waiting for a CPU. The scheduler's proof showed those lists are never damaged, but it was a proof of the scheduler alone. Since the lending switch a second party touches them: a thread that lends its priority moves a waiting thread within the lists. From late 4 December, when this was found by reading, to 5 December nobody had proved the two together, which is what the kernel runs. WHAT IS NOW A THEOREM: in every state the scheduler can reach, with any number of lenders beside it, the lists are well formed, each thread's own record of which list it is on is right outside a few named moments, a lender finds a thread where the record says, a thread about to be queued is on no list, a runnable thread is on a list or in a named hand, and no thread is in two hands at the queues at once. It uses no axiom beyond Lean's three standard ones, and no kernel byte changed. The coordinating session rebuilt each landing on a clean checkout. HOW: the scheduler-with-lenders is matched, state by state, to the small run-queue program whose list invariant was already proved, so that invariant carries over and no list step is proved twice. Each of the scheduler's 284 instructions has its own case. The two places where a fault of the scheduler would have shown (a CPU claiming the right to wake a thread; a CPU putting a thread on another CPU's wake list) both went through. No fault was found. The matching's definition was corrected three times on the way, each time at the first proof that leaned on it; none was a fault of the kernel. ITS LIMITS, said plainly. Size: at most 4 CPUs, 8 worker threads and 4 priority levels, the scheduler model's own limits as for every earlier scheduler proof; the kernel allows 8 CPUs. One instruction: the statement about a CPU having a thread in the middle of queueing it now ends at the last write, not at the release of the lock one instruction later; that was the coordinating session's decision, to match the proof it rests on, and is yours to reverse (see the decisions above). Not this proof's: that a CPU waiting on a half-written wake-list link stops waiting (PEB-1174); and one small path of the kernel that the combined model leaves out, which only sets the flag asking a CPU to reschedule, a flag neither model reads. BEYOND THE QUEUES, proved the same morning (05:22 UTC) and rebuilt by the coordinating session: a thread that is on a wake list, in the hand of a CPU waking it, or held by a CPU (running it, just switched away from it, or just picked it) is in no second place, with every moment of overlap named instruction by instruction; and no CPU ever holds another CPU's idle thread. The statement was written first, read by the coordinating session against the scheduler's listing, and then proved. What this says is NO THREAD IN TWO PLACES. It does not yet say a thread is never in NONE, that is, never lost. Reading the older proofs showed that was never proved for a running thread, even of the scheduler alone before lending. THAT TOO IS NOW PROVED (05:43 UTC, rebuilt): a thread being woken or running is always in at least one place, so never lost; and a blocked thread is in none, which is exactly what a CPU that wins the right to wake it relies on. The session also showed there is no instruction at which a thread is owned but in no named place. A lost thread would be a hang, so this narrows what the hunt for the unexplained stall (PEB-1168) must consider, at four CPUs in the model. So the summary is: at least one place and, except for three named moments of overlap on a single CPU, at most one. Two small facts were left unproved then (PEB-1178): that a thread on a wake list is marked as being woken, and that a thread a CPU holds is marked as running. Both are proved since, with more of the same kind, and that issue was closed on 5 December. The pages that state what is proved now count all of it and name, beside each thing still not proved, the issue that holds it (commit 5d50994, rebuilt by the coordinator: kernel bytes unchanged). TIME: about 3.6 working days, against 6 to 9.5 first estimated. Next: the bound with lending on (the next card), about 6 days.", "sched", None),
         ("Proof", "With lending on, the interrupts-off bound and the scheduler pass's bound restated (PEB-1165)",
          "OWED since the lending switch landed on 4 December (Y2). The interrupts-off bound and the bound on one scheduler pass were both stated on the condition that priority lending is off. With lending on, a thread that lends its priority moves the borrower in the run queue, holding the run queue's lock while it does; a scheduler pass with interrupts off can now wait behind that. The proof that this keeps the order the pass's bound relies on is not written. So the files now say plainly that 11,113 and the pass's figure are numbers of the kernel before the switch. Nothing is known to be wrong; the number is no longer a theorem of the kernel that runs until this lemma is proved and the two bounds are restated with the lender's hold in them (69 steps by the code's count, where the term allowed 53). SIZED 4 December, by reading, and begun the same night: about 6 working days, modelled on an older proof of the same kind that was retired with the old run queue. By hand the bound was put at about 11,800 for 11,113; the proof counts a lender for every CPU, which is more than can be at one queue at once and is said to be an over-count, so the figure will be larger, and the real one comes out of the proof. The piece of the switch this waited for landed late on 4 December, and with it the lender's hold happens with interrupts off. STARTED 5 December, 05:35 UTC, the card before this one being proved. LANDED SO FAR, the same morning: the facts the argument reads (commit 3af548e), and the two main theorems (commit ec31a7b): one scheduler pass, and one enqueue outside a pass, are bounded with lenders running beside the scheduler, with every existing scheduler-alone theorem untouched. On the way the proof corrected a small table already on main: a lender whose turn has come can take 6 more steps to notice, not 5; the 69 below already allowed for 6. Also settled by reading the code: a lender takes the queue's lock through the same checked routine the scheduler uses, so its lock costs in the bound are real. A third theorem followed within the hour (commit 34be858): a lender's own call is bounded too, counting its own steps and those of whoever holds the lock while it waits; two path lengths counted by hand were confirmed by machine-checked tables. The fourth, fairness, landed at 07:10 UTC (commit 04840ca): if every CPU and every lender keeps getting turns, a scheduling pass ends. All four theorems are now on main. WITH YOU NOW, not committed: the figures. At 4 CPUs and 4 lenders the bound on one scheduling pass goes from 9,591 to 20,239 model steps and the longest interrupts-off stretch from 11,113 to 21,761. Of that growth the lock hold going from 53 to 69 steps is real; the rest is the over-count described below (each CPU counted twice). The lender's own masked stretch (a bracket of 26 instructions read from the build, plus a call of at most 1,126 steps) is far below that and does not set the maximum. The lender's lock admission had to be costed at the larger of two figures (231, not 54), because a lender may already hold two sleep-queue locks; the proving session caught that while laying out the constants, before anything was written down as a bound. YOUR DECISION: accept the two-fold over-count now, which both sessions recommend, or first prove the tighter form where a lender is its own CPU (PEB-1188: 3 to 4 days; it would give about 12,169 for the interrupts-off bound, and it leans on reading the interrupt mask off the code, which the loose count does not). ALSO FOUND, by reading for the prose, and filed (PEB-1187, medium): the proved bound on the lending walk counts telling the scheduler that a priority changed as one step, where the kernel makes this whole call there; no scheduling pass waits on it, so none of the figures above depend on it. SINCE THEN, all on main by 08:50 UTC: the prose (commit 1de02b9); the top-level page's row on threads never being lost or duplicated now cites the list proof with lenders, where it had gone on saying nothing was proved with a lender present (7b7180f); stale wording across the lending proof files corrected (ccb2fbf); and four scheduler functions that nothing called are no longer generated into the kernel (277c4a9, behind the whole test set; the kernel image changed and the reference is updated). No stated guarantee lost backing in any of this. LEFT: only the numbers, which wait for your answer; the scheduler's page does not count any of it as proved until the numbers are in. THE PLAN, 6 to 6.5 working days in four pieces: the facts the bound's argument reads, proved for the scheduler with lenders (it reads nothing about the lists themselves; the list proof is used in one place); the argument itself over all parties, every existing scheduler-alone theorem kept word for word; the numbers; and the remaining prose. WHAT WILL CHANGE IN THE STATED BOUNDS, provisional until the theorem exists. First, real: a lender's hold on the queue is 69 steps where the scheduler's longest was 53, which takes the bound on one scheduler pass at four CPUs from 9,591 to about 10,647. Second, an over-count: the model has lenders as separate parties, so each CPU is counted once as a scheduler and once as a lender, though in the kernel it is never both at once. That roughly doubles the figure: about 20,239 for a pass, and about 21,700 for the interrupts-off bound where 11,113 is stated today. The count is sound and the files will say it is an over-count. A model with one party per CPU would give about half; it is a different model, not built and not estimated. THE FIGURES COME TO YOU BEFORE THEY ARE COMMITTED. Not part of this card, each now its own card or issue: lending's scheduler half for the kernel as it runs (PEB-1176), four CPUs against eight (PEB-1177), and the liveness statements with lenders, to be filed when the proving session's table arrives.", "sched", None)],
        [("Finding", "The bound's table leaves out the lock-order checker in three places",
          "Found 27 November and closed on the 28th: the release at the end of a scheduler pass, the timer code's own lock, and two small hand counts each now have their term. A tool lists every core-lock call in the linked kernel (177 calls in 52 functions, ten of them certainly with interrupts off); it is in the build, so a new uncounted site fails it.", "sched", None)],
        [("Finding", "The bound's hand-counted terms: one was wrong by a factor of three (PEB-1128)",
          "The work on the way back to user mode was stated as at most 40 steps and is 122: the old count took each called C function as one step. Corrected. Five or six other terms were counted the same way and have not been read again. To do: re-derive each, and say whether it can become a theorem or a count taken from the built kernel that the build checks. Starts when the port's chain work is in; ready, not started.", "sched", None)],
        [("Proof", "No lock above the core is touched with interrupts off: what is left (PEB-1122)",
          "Proved and asserted on 25 November, with a build check that nothing in interrupt context resolves a file. Left: the theorems do not carry \"from the boot CPU's first unmask\" as a hypothesis, and nothing pins the seven bring-up sites, so a new masked acquire before the first unmask would pass unseen.", None, None)],
        [("Proof", "The lock-order checker made constant-time, and the unchecked build removed (PEB-1129)",
          "LANDED 3 December, by merging pull request 1 on the owner's word. The checker found a run-queue lock's kind by scanning every CPU, and checked a core lock against the held sleeping locks one at a time. Both are now one step: the kind from the lock's address, the check from one precomputed mask. The interrupts-off bound at four CPUs fell from 12,012 model steps to 11,113, and no term of it has the number of lock kinds any more. The build without the checker, which nothing used, is gone, as the owner decided on 28 November. Reviewed before the merge: the mask is the old loop exactly (all sixteen keys compared), and the whole test set passed on the merged tree. Left: no test exercises the new mask or ties its keys to the registry of lock kinds (PEB-1147).", "sched", None)],
    ]),
    ("H", "Hardware assumptions", "Every run before 1 December was under QEMU's emulator. The first run on real virtualised hardware (KVM on an AMD host) found a stated hardware fact that was false on AMD, now corrected, and left the tests short of clean: 228 of 237 boot checks and 42 of 47 judge programs in the one run made. The cloud machines the sessions run on have no KVM, so what is left needs the owner's host.", [
        [("Finding", "The return from a system call left the user's stack segment wrong on AMD (PEB-1131)",
          "LANDED 1 December. The page of hardware assumptions said the instruction that returns to user mode sets the stack segment's privilege; Intel does and AMD does not, and the machine reset. One register's value changed and the assumption was rewritten to what both makers do. A switch chooses the emulator or KVM for every test script; the emulator stays the default.", None, None),
         ("Finding", "A blocked-signal check failed under KVM (PEB-1134)",
          "One boot check. The test itself can race (two sleeps stand in for one side waiting for the other), and timers ran late in the same run, so it may be the test. The child's exit status was not printed; the cause is not known.", "proc", "the owner, who works these from a local machine"),
         ("Finding", "A signal return with bad floating-point state: Linux kills the program, this kernel repairs the state (PEB-1135)",
          "The two agree under the emulator, probably because the emulator does not fault where hardware does. This kernel's repair was deliberate, so that the restore cannot fault in kernel mode; Linux's answer is to kill the program.", None, "the owner, who works these from a local machine"),
         ("Finding", "The other failures under KVM (PEB-1136)",
          "Timers several ticks late (two checks); two self-tests that start later than their checks allow (five checks); one filesystem test sixteen times slower than Linux; three FUSE tests where it is Linux's output that is cut short. Each needs a cause before any limit is changed.", None, "the owner, who works these from a local machine")],
        [("Proof", "The list of hardware assumptions says where each was exercised",
          "The owner's rule of 28 November counts a guarantee as backed when its only gap is a named hardware assumption. One of those was false on AMD and no test under the emulator could have shown it. Each entry of the list should say what has exercised it: the emulator, KVM on AMD, KVM on Intel, or nothing. Part of the scorecard's re-tally (PEB-1130).", None, None)],
    ]),
    ("A", "Address spaces", "One mm a space (25 November) closed a fault on main that could map a frame nobody owned into a process. The mm's reference count is emitted and proved.", [
        [("Feature", "Address-space hardening: two proved functions refuse an entry that names no frame (PEB-1112)",
          "LANDED 28 November. \"Change protection\" and \"unmap a range\" now panic, by name, when handed a reserved, unbacked entry. The test came first: on main as it was, the first returned having mapped a physical frame that is nobody's, writable for user mode, and the second handed that frame to its caller to free. No caller did that since 25 November; it is what one broken lock above would have produced. No instruction of the proved program moved and no caller changed. The kinds of entry are written as exact bit patterns, and the small piece of trusted code that tells them apart has a host test over every combination in the build. Eight new boot checks.", "space", None)],
        [("Proof", "The memory calls emitted from their model (PEB-1111)",
          "The proof that the memory calls never reach a panic is about a model read by hand out of 945 lines of trusted C. Three pieces: emit each call's locking skeleton from the model; model the break and the mmap bookkeeping (one address handed out once a space); prove the x86-TSO form.", "proc", None)],
        [("Proof", "The space-set shrink as a proved step (PEB-730)",
          "Works the same ground as the hardening, so the two are not in flight together.", "space", "the address-space hardening (A1)")],
    ]),
    ("T", "Threads and processes", "One exec a group landed on 25 November (PEB-1114): two threads of a process calling execve at once no longer wait for each other for ever.", [
        [("Finding", "A futex requeue to the same word counts the remaining waiters once (PEB-1127)",
          "DONE. In the final wake batch the kernel walks the locked bucket once. The proof counts matching waiters and bounds the emitted scan at eight instructions per bucket entry plus four. The differential test checks the result with and without a wake and wakes those left on the original word. Landed 2 December from another session; the whole test set here: build clean, 48 differential programs pass, 244 of 245 boot checks (the one failure is the next row's flake, in a test this change does not touch).", "proc", None),
         ("Finding", "The futex fix left the kernel's requeue outside the sleep-queue proofs (PEB-1145)",
          "LANDED 3 December, in three gated pieces from a session of the coordinator's, on the owner's word. Found in review on 2 December: the futex fix emitted a new body for the requeue (a branch that counts when the two words are the same and moves as before when they differ), while the model program that every concurrent sleep-queue theorem is about kept the old body with no branch. So the list invariant, the wake and kick theorems and the x86 memory-model proof were theorems of a requeue the kernel no longer ran, and the build could not see it. Now: the model program calls exactly the requeue that is printed, one Lean term for both, and every sleep-queue theorem is proved of it (363 model instructions, 13 of them new); the emitted C changed only in its header comment. The count is stated in the concurrent model: while the lock is held no other CPU's step changes the list, and what the requeue adds to its answer is the number of waiters on the asked-for word, capped at the caller's limit. Every build now checks that a body a generator prints is a body some program of its module calls: of 318 printed functions 275 are, 43 are listed with a reason each (sequential bodies whose theorem names the printed term, one function printed with different arguments, and one bare write), and none is a second case of this drift. The check says a printed body is in a program; it does not say what is proved of that program. Not done: one theorem that follows the count from its first instruction to its last; the count under the x86 memory model, which is argued and not stated (PEB-1152); the one bare write, an exchange of a process's file-creation mask that no theorem names (PEB-1150); three generators the check does not read (PEB-1153); and the simulator's mutation figures for the sleep queues, struck until rerun (PEB-1149). The whole test set passed in the working session on each piece and here on the three together.", "sched", None),
         ("Finding", "The same-word count runs with preemption off and no bound charges it (PEB-1148)",
          "Found on 3 December while closing the proof gap. The count scans a whole bucket of sleepers under the sleep-queue lock, which holds preemption off and makes other CPUs that want the lock wait. Nothing today bounds how long any such lock is held: the scorecard's entry for it has no backing, and the limits the sleep queues once had were struck when the requeue stopped running with interrupts off. So no stated bound is broken; one is missing, and this scan is now its largest term. It is not an interrupts-off matter: no code that runs with interrupts off takes a sleep-queue lock. To do: a proved symbolic bound on a core lock's tenure that includes the scan, or the scan batched as the move already is.", "sched", None)],
        [("Proof", "The exec wait ends, as a theorem (PEB-1111)",
          "After one thread takes the exec mark every other thread of the group leaves. That is by reading and by the judge today. A proof needs the callers in a model.", "proc", None)],
        [("Feature", "A running program holds no reference to its file (PEB-1121)",
          "The reference kernel refuses to unmount a filesystem a program is running from; this kernel answers 0.", None, None)],
        [("Proof", "No lost wakeup on the process wait channel (PEB-1091)",
          "Then the group, session and controlling-terminal words.", "proc", None)],
        [("Finding", "A parent can collect an exited child before the child's files, directory and memory are released (PEB-1155)",
          "LANDED 4 December, in two gated pieces. Found by the gate on 3 December: a test that unmounts a filesystem right after waiting for a child that was using it got 'busy' where Linux gets success, twice in seven whole runs. An exiting process marks itself collectable and tells its parent before it has let go of its open files, its working directory and its memory, so a quick parent sees the exit while the child still holds them. A new test fails 8 times in 8 on today's kernel. The mend: a second mark, set only after everything is released, and wait collects only a child that has both. The mend was first landed in hand-written, trusted code with the new test, and then its two key lines (the store of the mark, and wait's test of it) were replaced by code emitted from Lean with the order proved: a child is collectable only after its releases, and the mark once set stays. Read and not proved: that the surrounding hand-written exit and wait are the ones the proof is about, and that no wake-up is lost. Written down as not covered: four smaller things an exiting process still does before its releases (what its children see as their parent, a hang-up signal to an orphaned group, the terminal's hang-up, and the release of a parent waiting in vfork). The whole test set passed on both pieces in the working session and here, and the unmount test that found the fault agreed with Linux 20 runs in 20.", "proc", None),
         ("Finding", "A zombie handed to init does not wake an init that is already waiting (PEB-1156)",
          "LANDED 4 December. Found on 3 December beside the fault above. When a process exits its children pass to init. If one of them has already exited and init is asleep waiting for any child, nothing wakes it, and it sleeps on with a child to collect. Linux wakes the new parent and signals it. A 40-line probe shows it: Linux returns the child, this kernel prints nothing. Mended in hand-written, trusted code: at the hand-over init is signalled and woken for a child that has finished its releases; a child caught between exiting and releasing wakes its new parent itself when it is done. A new test, the 50th differential program, forces both cases and hung on the old kernel. Nothing of it is proved. One difference from Linux left as it was everywhere in this kernel: the signal is always SIGCHLD, where Linux lets a process choose another at clone. The whole test set passed in the working session and here.", "proc", None),
         ("Finding", "A priority inversion hangs a program that makes many threads, in about 1 boot in 40 (PEB-1157)",
          "DONE 4 December: found and mended the same day by the lending switch (Y2), which the owner put first. After the switch the test hung in 0 boots of 400 (about 10 before), and the test for the cure, which now runs in every boot check, passed 40 boots of 40, the waiting thread getting the lock in 6 to 25 timer ticks of an allowed 600. That is a count and not a proof. (A different stall, seen once since, is the next card.) What follows is the fault as found. The thread-storm test makes and joins 96 threads over six rounds. In about 1 boot in 40, on a machine doing nothing else, it printed its first line and then nothing more, with no panic. The cause is a priority inversion, the textbook kind. A low-priority kernel thread (one of the busy threads the boot checks run beside everything) is taken off its CPU while it holds the lock of the allocator of memory frames. The test's main thread, of better priority, needs that lock to make a thread, and waits. The threads it has already made, also of better priority, are spinning politely on every CPU until the main thread says go. The scheduler is strict: it never runs a worse priority while a better one wants a CPU. So the holder never runs, never lets go, and go is never said. The standard cure is priority lending: the holder borrows the waiter's priority, runs, and lets go. That is proved here and not yet switched in. Evidence: the state of a hung boot was captured and shows exactly this; the hang first appears on the commit that began spreading new threads across CPUs (0 hangs in 150 boots before it, 8 in 150 after); and with the busy threads given the same priority as everyone else, 0 hangs in 147 boots. No user program can cause it by itself today, because user programs cannot choose a priority; it needs the boot checks' low-priority threads beside it. It becomes anyone's hang the day priorities are reachable from user programs. A test for the cure is written and waiting on scratch: a low-priority holder, yielding threads on every CPU, a better-priority waiter that must get the lock within a bound. It fails 22 boots of 22 on today's kernel and passes when the holder is given the waiter's priority by hand. Until the switch, the whole test set fails on this program about once in 40 runs.", "sched", "the lending switch (Y2)"),
         ("Finding", "A new thread can read its own id as 0, and cannot be signalled by its maker until it has run (PEB-1163)",
          "LANDED 4 December, found the same day by the whole test set here: one program printed one wrong line, once. It was a real fault in the kernel's thread creation, in plain C and not in proved code, and it has two sides. One: when a program makes a thread it names a word where the kernel must write the new thread's id. The kernel let the new thread start running first and wrote the word after. The C library keeps a thread's own id in exactly that word, so a thread that ran at once and sent itself a signal sent it to thread 0, which fails. Measured with a test written for it: wrong in about 22 rounds in 100 when the word is on a page nobody has touched, about 6 in 1,000 otherwise; never on Linux. Two: the kernel finds a thread to signal by an id the new thread writes for itself when it first runs, so the maker's signal to a thread it has just made is answered 'no such thread' about 98 times in 100. That breaks cancelling or signalling a thread straight after creating it. The mend is small and is in: the kernel writes the word, then makes the thread; and the maker writes the id. The new test, the 51st program compared with Linux, is right in 25 boots of 25, five of them on the lending kernel, and the whole test set passed on it in the working session. Also found by measuring Linux rather than assuming: when that word cannot be written, Linux makes the thread anyway and says nothing; this kernel answered an error and made the thread too. Mended the same way. Three small differences are left and written down (PEB-1164), none met by any program here. It went in on top of the lending switch.", "proc", None),
         ("Finding", "About one boot in 1,800, one process ran many times slower than its siblings for its whole life: explained, mended and closed (PEB-1168)",
          "DONE on 5 December: the cause is shown, the mend is on main (commit da246f5), and the issue is closed. What happened: early in boot the first program starts seven copies of itself; each makes the same trivial system call 400,000 times and exits. About once in 1,800 boots on one test machine, one copy ran twenty or more times slower than the rest for its whole life, then finished correctly. Every CPU went on answering interrupts; nothing in the kernel was stuck or wrong. THE CAUSE. The tests run on an emulator that executes the kernel by translating its code. Once it has translated code from a page of memory it treats every later write to that page slowly, until the translated bytes themselves are overwritten. The kernel built each new thread's kernel stack from recycled pages without clearing them, and a thread only writes the top part of its stack. When a stack's top page happened to be a recycled page of an earlier program's code, with that code lying lower in the page than the stack reached, every stack write of that thread was slow, for good. Real hardware has no such cost, so real hardware would never show this. HOW IT IS KNOWN. First, made on demand on a scratch kernel: one instruction planted low in one process's stack page and run once makes the step take 24 seconds instead of 2, five boots of five; twenty planted instructions make it 44 to 50 seconds, the length of the stalls seen in the wild; one write over the instruction, or the same plant one page lower where the stack never writes, and it is healthy. Second, and decisive, a natural stall caught at about 07:00 UTC and read from inside while it lasted: the kernel's own tracking had marked that process's top stack page as a recycled code page handed over unwritten (its six healthy siblings had no such mark); the emulator was found in exactly its slow-write path, at addresses inside that page; and when the page was rewritten from a debugger the process did its remaining sixteen seconds of work in a quarter of a second and exited. THE MEND: the kernel now clears each new kernel stack's pages before using them. One line of hand-written trusted code, behind the whole test set, landed by the coordinator before the natural catch, on the strength of the experiment. A catcher on the mended kernel counted boots as confirmation and stopped at its mark on 5 December: 10,000 with no slow step (the longest took 6 seconds, with other emulators running beside it, where a stall was 24 or more). The old rate was about one in 1,800, so 10,000 clean boots had a chance of about 4 in 1,000 if nothing had changed. The mend is also seen at work: on the instrumented kernel, in about 1 boot in 14 a page that had held program text went to a new kernel stack and was wiped there. HOW IT WAS MISSED FOR A DAY. This cause was struck off on 4 December on a count of pages that had once been mapped as code, which is not the same as pages the emulator still held a translation for. Two early dumps happened to find the slow process in the same place, which fed readings of a deaf CPU and then of a CPU stopped and released; both were wrong. The fifth catch, left to run, showed slow and not stopped, and the struck cause was then put forward again, by the coordinator, without rereading that it had been struck. The hunting session asked that its wrong strike be recorded against its name, and ran the hunt honestly against its own readings throughout. WHAT IS LEFT, each its own card below: one catch on the watchdog build that did look like a deaf CPU and is not explained by this (PEB-1184); the timer check refusing to boot on a badly overloaded test machine (PEB-1185); and other kernel pages that can land on recycled code pages, where a small slowdown but no stall is expected (PEB-1186). Hunting this found five other real faults, each its own card (PEB-1169, mended; PEB-1170; PEB-1172; PEB-1174; PEB-1175, mended).", "proc", None),
         ("Finding", "Seen once, on a kernel built with extra instruments: one CPU heard no interrupt for seconds (PEB-1184)",
          "OPEN, medium, filed 5 December when the stall above was explained and this one catch did not fit it. On 4 December, in one boot of a scratch kernel carrying a watchdog, one CPU took no timer tick for 400 ticks of the others and answered none of the other CPUs' requests; when the watchdog gave up and told every CPU to stop, that CPU heard it. The thread on it looked normal by every word in the kernel, and its stack was not on a recycled code page, so it is not the stall above. Seen once, not again in about 3,200 boots of that build, and never on an ordinary kernel. The watchdog build itself breaks one of the tree's rules (it prints from the timer's interrupt path), so the instruments are a suspect. THE QUESTION is the old one, now asked of this catch alone: was that CPU inside the kernel with interrupts off, was the emulator not running it, or did the instruments do it? One catcher now runs the watchdog kernel rebuilt over the mended main, where the explained stall cannot happen, so anything it catches is this. It rises in priority at a second sighting, and at once if ever seen on an ordinary kernel. By the evening of 5 December: about 16,000 boots of watchdog kernels since the one catch, and no second.", "sched", None),
         ("Finding", "The boot-time timer check refused to boot on a badly overloaded test machine (PEB-1185)",
          "DONE on 5 December (commit 72514f1), seen once that day. Since the mend of PEB-1175 the kernel measures its timer several times at boot and trusts the smallest measurement only when a second one agrees with it; if 32 measurements pass with no two agreeing it stops with a panic rather than run on a timer period nothing vouches for. On a test machine running seven emulators on four processors, about one measurement in 32 was clean, so no two agreed and the boot panicked, though its smallest measurement was in fact right. Two ways out were put: accept the smallest alone after 32 tries, or try for longer. DECIDED by the coordinator, yours to reverse: try for longer and keep the panic, because an unverified timer period weakens every promise stated in ticks for the whole boot, which is the kind of state this project stops on. The limit goes from 32 tries to 256, which such a machine fails about 3 boots in 1,000 instead of 3 in 4, and costs boot time only on a machine that bad. LANDED behind the whole test set (commit 72514f1). NOW MEASURED: the hunting session booted the landed kernel 594 times in ten minutes on a machine loaded the same way. No boot panicked; the most tries any boot needed was 91; under the old limit 96 of them would have panicked. The coordinator's 3 in 1,000 was arithmetic from one event and was wrong: the count is none. The same count found a different fault in the same code, the next card.", "proc", None),
         ("Finding", "On a badly overloaded test machine the boot-time timer check can accept a wrong timer period (PEB-1189)",
          "MENDED on 5 December (commit 1ba4c12, through the whole gate), then counted on the real kernel: it holds, but for 1 boot in 433 under the heaviest overload. One decision is yours; the end of this card says what. Found the same day by the count described in the card above. On a machine running seven emulators on four processors, 79 boots of 594 (13 in 100) went ahead with a timer period more than a tenth too long; the worst were about twice too long; none was too short. WHY. An interruption can only make a measurement too long, so the kernel takes the smallest, and trusts it once a second measurement agrees with it closely. That assumes two interrupted measurements will not agree with each other. On this machine they do: the emulator loses the processor for about the same stretch each time (one turn of the host's scheduler), so interrupted measurements bunch together, and if two of a bunch arrive before any clean one the kernel stops on them. That explanation is the hunting session's reading and has not been checked inside the emulator. HOW MUCH IT MATTERS. It needs more busy emulators than processors: on a machine not overloaded it has never been seen in some 4,400 boots. Real hardware has no host taking turns away. Nothing in the kernel is corrupted; every promise counted in timer ticks still holds in ticks, but each tick is too long, so sleeps and timeslices run long. It is still a boot that goes forward on a figure the kernel believes was checked and was not, which is the kind of thing this project would rather stop on. It comes from the rule written for PEB-1175, not from raising the limit in the card above. MEASURED on 5 December. The hunting session built a kernel, never to land, that takes 128 measurements on every boot and prints them all, ran 517 boots under the same overload, and then replayed each candidate rule on those same recordings, so the comparison is exact. Four in ten single measurements were clean; half were more than a tenth long. The bunching is plainly visible: in one boot's first sixteen measurements, seven lie within half a percent of each other and a fifth too long. WITH THE KERNEL REQUIRED TO TAKE AT LEAST 5 MEASUREMENTS (as now), 37 boots of 517 went ahead on a period that was not clean; at least 16, 11 boots; at least 32, 4 boots; at least 64, none. So 32 does not close it and 64 closed it on this load. Neither is a proof: none in 516 only says rarer than about 1 in 170, and one boot had a single clean measurement in 128, which shows a machine can be bad enough to defeat any such floor. A floor of 64 would cost 0.64 seconds on every boot, real hardware included. WHAT WAS DONE. Two more replays on the same recordings settled a rule that makes the cost depend on what the kernel sees. One fact from them shaped it: the very first measurement of a boot is never clean on the emulator, in any of 637 boots, so it is now made and thrown away. Then: if the next five measurements all agree to within one part in 1,024, the machine is quiet and the kernel stops. If any disagrees, the machine is visibly disturbing the measurement and the kernel takes at least 64, and stops only when the two smallest agree that closely; past 256 it panics, as before. REPLAYED on the 517 overloaded boots: no wrong period taken; one boot, with a single clean measurement recorded, undecided, which on the real kernel means it measures on and panics unless a second clean one comes. On 120 boots of a lightly disturbed machine: no wrong period, and 92 kept the short path. A looser test for quiet (one part in 64) was tried on the recordings and let five bunched measurements pass for a quiet machine in 2 boots of 517, which is why the test is tight. COST: a quiet machine makes six measurements where it made five; a disturbed one about two thirds of a second. WHAT IS NOT PROMISED, and the kernel's page now says so: a host that takes time from the guest often enough, in stretches alike enough, can still make it accept a long period. This is measured, not proved. COUNTED ON THE REAL KERNEL (5 December, the landed commit, the same overload): 433 boots, no panic. 432 took a clean period. One took a period 7 percent too long: of its 64 measurements not one was clean, and its two smallest happened to agree. On a lightly disturbed machine, 141 boots: none wrong, and 111 kept the short path. So wrong acceptances went from about 13 boots in 100 to 1 in 433 under this overload, and none has been seen anywhere else. What is left is the case no test of agreement can see: a sample with nothing clean in it. Taking more measurements does not close it. YOUR DECISION: (1) accept it as a limit of an overloaded test bench, which the kernel's page now states with the count (done for now, and recommended: the gate runs one emulator at a time and has never shown it); or (2) add a second, independent check, measuring over two different lengths of window and panicking unless the two results are in proportion, which is more trusted code, a longer boot and the whole gate again. Your rule of stopping rather than going on in a state not understood is the stricter reading and points at 2, so the issue stays open until you say. The adaptive rule itself was the coordinator's decision and you may reverse it; the alternatives were 64 measurements on every boot, or leaving the old rule. ONE MORE FINDING, the same day: the old rule also went wrong at ordinary load. In 5,000 boots of an unrelated run on a kernel that still carried it, with three emulators and a build on four processors, it accepted a period more than 1 percent too long 5 times. The landed rule has shown none at that load.", "proc", None),
         ("Finding", "On the emulator, other kernel pages that land on recycled code pages can be slow to write (PEB-1186)",
          "CLOSED on 5 December as a known behaviour of the test bench, written into the developer's notes (HACKING.md) with the signs to look for; filed the same day as the leftover of the stall above; no wrong kernel state and nothing real hardware would show. The mend for the stall clears new kernel stacks. Other kernel objects can still land on a recycled page of old program code. How much that costs depends on how often the page is written: a thread's floating-point page is not written by a system call and was measured healthy; a thread's own record is written twice a call, so a small slowdown was expected there, not a stall. MEASURED on 5 December by planting a translation in one thread's record page: the step, about 1.3 seconds on a healthy boot, took 1.4 to 3.7 seconds over seven boots, against healthy boots of 1.4 to 4.2 measured the same way; at most a second or so, and not distinguishable from the machine's noise. So the stack was the only page where a call writes enough to matter. The answer taken, by the coordinator and yours to reverse, is to leave it and note it among the test bench's known behaviours. The general cure, clearing a page once when it leaves a program that had it as code, is a change inside the proved part of the kernel and costs more than it would buy.", "proc", None),
         ("Finding", "The timer judges a running thread by a priority that can be out of date (PEB-1169)",
          "DONE 4 December: found by reading while hunting the fault in the card above, shown by a test built for it, and mended the same night in two parts (the end of this card says how). On each timer tick the kernel decides whether the running thread must give up its CPU. It judges by the priority the thread had when it was last put on a run queue. With lending on, that can go out of date: a thread is lent a high priority, starts running, and then another thread takes the loan back. Nothing tells the CPU it is running on. If the lent priority was the highest, the timer sees every ordinary thread waiting behind it as less urgent and never makes it give way; it runs until it blocks of its own accord. So the promise that no thread keeps a CPU past a bounded time does not hold across a loan. In main since the lending switch. The mend, in order: a test built to show the fault, seen to fail; then the timer judging by the thread's priority as it is now, which is about a day because the timer path's step count is part of the interrupts-off bound and is restated from the code; then the lender telling the borrower's CPU at once, which rides the last change of the lending switch (Y2). SHOWN late on 4 December by the test built for it: on today's kernel the borrower ran on at the stale priority in 22 boots of 24; with the one-line mend, 0 of 12. Both parts LANDED the same night behind the whole test set. First, the timer now judges by the thread's priority as it is. The interrupts-off bound did not move: the timer's path got 40 steps longer, but it was not the longest path in that bound. Second, the thread that takes a loan back now tells the borrower's CPU at once when something more urgent is waiting there. Each part has its own test in every boot check. One limit: the tests set the bad state up by hand; the lock's own route to it, three threads meeting in a window of a few instructions, is known by reading and was counted only on the lock's simulator (about once in 174 lock acquisitions under the simulator's random schedule, which says the window is entered, not how often a real machine enters it).", "sched", None),
         ("Finding", "A thread being woken gives a less urgent waiting thread a turn ahead of the thread that outranks it (PEB-1170)",
          "OPEN, found 4 December by the same test, by reading; not measured. Whenever one thread wakes another, the CPU is asked to choose again who runs. The scheduler makes that choice before it puts the thread that was running back in line, so if the only thread waiting is a less urgent one, it wins: the more urgent thread is not in line to be compared with. This is in the proved scheduler, and the proof is true as stated; it speaks only of threads that are in line. The cost of one such wake is bounded: the next timer tick puts the urgent thread back. But nothing bounds the total, because a wake just after each tick does it again. That is a hole in strict priority, the promise the owner chose on 2 December, with or without lending. Not being patched alone: it is weighed together with the older item about a CPU taking more urgent work from other CPUs' queues, because both change the same proved loop.", "sched", None),
         ("Finding", "An interrupt nobody registered for is printed and never acknowledged, which leaves that CPU deaf to everything of the same or lower priority (PEB-1172)",
          "OPEN, found 5 December by reading the interrupt entry while hunting the fault three cards up; no boot is known to have taken this path. Every interrupt must be acknowledged to the CPU's interrupt controller, or the controller offers that CPU nothing more of the same or lower priority. Each handler the kernel registers does so. The arm for an interrupt number that has no handler prints one line, 'unexpected interrupt', and returns without acknowledging. After one such stray interrupt in the ordinary priority band, that CPU never again takes its timer tick, a request to reschedule, or a device's interrupt; after one in the top band, it takes nothing at all. The kernel would then carry on in a state nobody understands, which the owner's standing rule says it must not: the arm becomes a panic. Half a day, in proved code, behind the whole test set. It is not the fault three cards up: that fault's record has no such line and counts no stray interrupt.", "proc", None),
         ("Finding", "The proof tool silently accepts a misspelt name in a theorem's statement and treats it as 'any value' (PEB-1173)",
          "OPEN, found 5 December by the session proving the run queue's lists, which made the slip and caught it; no wrong theorem is known. This kernel's guarantees are statements checked by the proof tool. The tool has a convenience, on by default: a name it does not recognise in a statement is not an error but becomes a variable standing for anything. So a misspelt constant can leave a statement that is checked, reads right, and says something other than what was meant. The exposure is narrow: a slip in what a theorem concludes makes the proof fail, so it is caught; a slip in what a theorem assumes leaves a true but different statement. The cure is to turn the convenience off for the whole tree and mend whatever then fails to check, each failure being either a harmless shortcut or a real slip to report. One long rebuild and about a day if little breaks. New proof files turn it off for themselves meanwhile.", "sched", None),
         ("Finding", "The kernel measured its timer once at boot, and a bad measurement made every time slice nineteen times too long for that whole boot (PEB-1175)",
          "DONE 5 December: seen once, in a boot kept by the hunt for the deaf CPU, explained, and mended the same night behind the whole test set (commit 2afabc4). At boot the kernel works out how fast its timer counts by letting it run for a hundredth of a second measured on a second, older clock chip. If the CPU is not running for part of that hundredth (on real hardware, firmware borrowing the CPU; on the test bench, the emulator's thread losing the host's CPU), the timer keeps counting but the kernel's wait does not notice, and the answer comes out too large. One boot on a busy test machine got an answer nineteen times the usual one. Nothing checked it, so that boot ran to its end with every time slice and every timeout nineteen times too long: no wrong result, but every promise stated in timer ticks was nineteen times weaker than written. THE FIRST MEND WAS WRONG and was caught before it was committed: it took the smallest of five measurements, on the claim that an interruption can only make one larger. The session hunting the deaf CPU then showed two boots in about 130 whose measurement was too SMALL. The cause, seen here by a direct probe: the kernel told the older chip how long to count and only then started its own timer, relying on the chip's hold input to keep it still in between; real chips obey that input and the test bench's emulated chip does not. THE MEND THAT LANDED: the kernel's timer is started first, so whichever way the chip behaves a measurement can only come out too large; at least five are taken, and the smallest is used only once a second one agrees with it to within a sixty-fourth; if no two of thirty-two agree the boot stops with a panic instead of running on a guess. Six boots after the change on a quiet machine: 625,000 to 625,025; thirteen on the hunting session's busy one: 624,991 to 625,065. The true value is 624,957 (the coordinator first wrote 625,000, which is the figure for a full hundredth of a second; the older chip is asked for a whole number of its own counts, which comes to 9.99931 thousandths, and the kernel's files now say so). Nothing has come in below the true value: 319 boots on the busy machine after the mend ran from 624,980 to 625,118, five measurements each. HOW BAD IT WAS, counted on that machine over 2,665 boots before the mend: 39 boots in every 100 measured more than one part in a hundred wrong, the worst seven times too long and the worst the other way eight times too SHORT. So on a busy test machine, more than a third of all boots of every earlier kernel ran on a wrong clock, and any past test result there that depended on time is suspect for that reason. What remains an assumption, written in the kernel's list of trusted code: that two measurements agreeing that closely were not both disturbed by the same amount. It is not the deaf-CPU fault: no boot counted as a catch of that had a bad measurement. The hunting session is recording a few thousand boots' values on its busy machine as the test of the mend.", "sched", None),
         ("Finding", "Lending's scheduler half is proved for a test system, not for the scheduler as it runs (PEB-1176)",
          "OPEN, medium, filed 5 December from the plan for the bounds; nothing has been seen to go wrong. When a thread lends its priority, the borrower must actually be queued at the lent level, or lending does nothing. That statement, and three beside it, are proved for the run queue's own small test system: CPUs that queue, pick and re-queue threads but are not the scheduler. The list proof of 5 December matched the real scheduler-with-lenders to that system's list invariant, but not to the extra invariant these four statements rest on, so they do not carry over. The code is the same emitted code in both, and every boot exercises lending. What is missing is the theorem for what the kernel runs. Rough size 2 to 3 days. The bounds do not need it.", "sched", None),
         ("Finding", "The scheduler's theorems are for at most 4 CPUs; the kernel is built for up to 8 (PEB-1177)",
          "OPEN, medium, an old limit given an issue on 5 December; nothing is known to be wrong. Every theorem about the scheduler, old and new, is stated for at most four CPUs, the size of the scheduler's model. The kernel is compiled for up to eight, and the tests run at four. On a machine with five to eight CPUs the kernel runs outside what is proved of its scheduler. Noticed because some new files called the limit by the kernel's name for eight; that wording was corrected the same day. Two ways to close it, a choice for you when it is scheduled: prove the scheduler at eight, not yet sized; or make the kernel refuse to bring up more CPUs than the scheduler is proved for, which is small and is the project's rule for states it does not understand.", "sched", None),
         ("Finding", "Five scheduler promises are proved for the scheduler alone and not yet for the scheduler with lending running beside it (PEB-1179 to PEB-1183)",
          "ONE, TWO AND THREE DONE, the rest open; filed 5 December from a table the proving session drew up at the coordinator's request: every bound and liveness theorem the scheduler's page states, and whether the bounds work now in flight (PEB-1165) will carry it to the system the kernel runs. Nothing has been seen to go wrong; these are theorems about a scheduler with no lender, and the kernel has lenders. The bounds work carries the pass's bound, the interrupts-off bound, fairness of a pass and the lock's tenure. It does NOT carry these, in the order they depend on each other. ONE, the timer tick's bounds: a CPU enters the scheduler within a bound of a tick (PEB-1180, medium, 1.5 to 2 days). TWO, root liveness: a waiting thread at the head of the best level is picked within a bound; and with it the bounds for the interrupt one CPU sends another to make it reschedule (PEB-1179, high, 2 to 3 days and then 1). CORRECTED on 5 December: this card said one statement here is not true once a lender can move a thread. That came from counting words in the file, not from reading the statement, and the proving session withdrew it after reading: the theorem itself (the scheduler takes the first thread of the best non-empty list, read under the queue's lock) carries over unchanged. What a lender makes untrue is the description beside it: the first thread of a list is no longer the OLDEST in the queue, and the best list is not always the best thread by lent priority, for the few steps between a lender's bookkeeping and its moving the thread. That description is now corrected in the proof files and in the page's list of what is not covered (commit 2d26e6a). YOUR DECISION: the scheduler's page itself still PROMISES, in two places, that the thread picked is the oldest of the best level. The kernel has not kept that since lending went in. What the kernel promises is yours to change; the proposed wording is: the head of the best non-empty level's list of the queue it is taken from, a thread's place in a level's list being by its last enqueue or requeue there. Until you answer the promise stands as written and the page says beside it that it is not covered. THREE, the by-level bound: how long a thread waits behind better levels (PEB-1181, medium, 2 to 3 days). Its budget of arrivals at better levels means something different when a lender moves threads between levels, and it is where the missing statement that a lent thread is queued at its lent level (PEB-1176) starts to matter. FOUR, two wake-side bounds: the stretch in which a CPU empties its list of threads to wake, and how long a thread being woken waits to be queued (PEB-1183, low, 2 days in all); both rest on the unproved wait of PEB-1174. FIVE, all of the above and the list proof itself are proved under the simple memory model; none is carried to the real processor's model, x86-TSO (PEB-1182, medium, more than a week). Sizes are by reading the files, not the proofs. ONE IS DONE (5 December, commit 8f82e82, PEB-1180 closed): three theorems that the timer tick brings a CPU into the scheduler within a bound with lenders present, read and rebuilt by the coordinator. It was sized at a day and a half and took under an hour, because the bounds work had already built its hard part. TWO IS PROVED (5 December, commits 7b94341 and 033b558, read and rebuilt by the coordinator): with lenders present, a waiting thread at the head of the best list is picked within a bound; the pick takes the head of the best non-empty list; the thread picked is marked running; and the interrupt one CPU sends another brings that CPU into the scheduler within a bound. Eleven theorems. It was sized at three to four days and took a morning, because the existing proofs for the scheduler alone had been written generally enough to reuse, with their inputs now taken from the list proof of PEB-1171. Two things flagged in advance both held: it needed nothing from the other open issues, and the one spot where a borrowed fact is silent was closed without assuming anything about shared memory there. WHAT IS STILL READ OFF THE CODE AND NOT PROVED: that the kernel's timer and interrupt delivery behave as the model's schedules say, and that a lender is one of the CPUs (the model counts lenders as separate parties, which also makes the bounds about twice as loose as they need be). ALSO LANDED on two (commit f38882e, rebuilt by the coordinator): the scheduler's table of guarantees now cites these theorems in four rows (liveness, wakeup latency, wake lists are drained, the tick), and says once, in one place, what is still read off the code for all of them. TWO IS CLOSED: the scheduler's page now counts these fourteen theorems as proved for the scheduler with lending, says beside them what is still read off the code, and says the kernel's stated figures do not yet include the lender (that is the figures decision waiting on you). ALSO DONE the same morning (commit 5f380c3): with lenders present, a CPU emptying its list of threads to wake finishes within a bound (half of PEB-1183; the other half, how long a woken thread waits to be queued, and which threads each emptying takes, is open and low). ALSO DONE that morning (PEB-1176, four commits, about two hours against an estimate of up to two and a half days): with lending running, a queued thread stands on the list for its lent priority. The statement is honest about one gap: from the moment a lender changes a thread's lending counts until it has moved the thread to the right list, the thread can stand on the wrong list. The statement says nothing about that stretch except that each one ends within bounds already proved, and it says plainly that HOW MANY such stretches can follow one another on one thread is not bounded. THREE (the by-level bound) now has its ground and will have to face that; its statement comes to the coordinator before any proof. ALSO DONE (PEB-1178, closed on 5 December, commits e81245e, c8db69c and 8ba8181, each rebuilt by the coordinator): with lenders present, the state word says where a thread is. A thread a CPU holds, an idle thread and a thread a pick has claimed are marked running; a thread being woken is marked waking; and every thread is in a stated place. THREE IS PROVED (PEB-1181, closed on 5 December; commits cdb3156, 6f1269c and adbb6c4, each rebuilt by the coordinator; sized at two to three days and done in under two hours once its statements were agreed, because a lemma saying exactly what one step does to the lists made the counting small). What it says: with lending running, for one stay of a thread on one priority level's list, the processors and lenders it is waiting on take at most a stated number of steps before the stay ends. The number depends on how many threads are ahead of it and on how many more arrivals at better levels are allowed; that allowance is an assumption, as it was before lending. A stay ends when the scheduler picks the thread or when a lender moves it to another level's list. WHAT IT DOES NOT SAY, in capitals in the files and filed as its own issue (PEB-1190, medium): any bound on a thread's WHOLE wait. Lenders can move a thread from list to list, each time to the back, any number of times; each stay is bounded and the number of stays is not. Nothing is known to be wrong, and no test has shown a thread starved this way. The row of the scheduler's guarantees that promises freedom from starvation among threads of equal priority now cites these theorems and states this limit beside them; its status is unchanged (backed in part) and its promise text was not touched. ALSO DONE (commit f0a3556, rebuilt by the coordinator): the first piece of that issue. It is now a theorem, where before it was read off the code, that a lender never puts a thread back on the list it took it from. And one more (commit 72cd717, rebuilt by the coordinator): a thread a lender has moved is on its new list until the lender lets go of the queue's lock. What would bound the NUMBER of moves has two halves, neither proved: on the scheduler's side, that lenders move a thread no more often than they add to its lending counts (about a day); on the lock's side, how many such adds one thread can receive in one stay, which is the hand-off lock's count of loans. The kernel already counts loans TAKEN BACK and can panic past a limit (its value is your open choice); boosts are counted by nothing yet. NEXT, in the order you set on 4 December: the lending switch's clean-up is DONE (5 December; the kernel's bytes unchanged, the week's lessons in the developer's notes). The hand-off lock with the change you decided STARTED the same day in a fresh session, from a written handover. It read and planned before proving: the changed lock rebuilt and run on a simulator (no sleeper that has lost is woken without the gate any more, against 14 in 1,520 before), and an estimate of 6 to 9.5 working days in ten pieces. The first three are approved: the changed lock's model, the statements, and the riskiest proof, which tests the estimate by the end of its second day. The first two LANDED the same evening and were rebuilt by the coordinator (kernel bytes unchanged): the model, proved to stand behind the lock's unchanged contract, and the statements of what is to be proved, read line by line and accepted. Later the same evening the first layer of proof LANDED and was rebuilt here: the changed lock keeps mutual exclusion and its lock order, and, new and the point of the change, EVERY SLEEPER IS TAKEN OFF THE QUEUE BY A RELEASE THAT HOLDS THE GATE, as a theorem and no longer a simulator count. By 19:10 UTC the riskiest proof had LANDED too and was rebuilt here: every state the changed lock can reach is seen as a state of the sleep queue's own proved program, so the queue's theorems apply to it. The changed lock's shape held; the fallback was not needed. Not yet proved: the queue's read-outs, the wake, lending, the bounds, and the waiter's promise itself. CHECKPOINT: the session puts what remains at 4 to 7 working days, inside its first estimate. The remaining proof pieces are HELD for your word on pacing, as promised; meanwhile it does only small simulator runs that test two provisional claims. Nothing of it is switched into the kernel without a separate decision. FOUND by that session's reading and confirmed in the kernel's C (PEB-1192, high, open): the theorems about the scheduler 'with lenders' are about a lender that changes one of a thread's lending counts exactly once and then asks the scheduler to re-place the thread. The kernel's lock sometimes changes two counts before asking, and sometimes asks having changed none. Nothing is known to be wrong, and there is an argument that the theorems still describe the kernel; it is an argument and not a proof, and the scheduler's page now says so. SIZED BY READING and not scheduled: the lending walk's bound (PEB-1187), 1.5 to 3 days; the unproved wait under the wake list's emptying (PEB-1174), 2 to 4 days to state it, or, to remove it, 3 to 5 days if it can be done outside the numbered program and 1 to 2 weeks if not. FOUR's remaining half and FIVE are not scheduled.", "sched", None),
         ("Finding", "A CPU emptying its list of threads to wake can wait, with interrupts off, on another CPU that still has interrupts on (PEB-1174)",
          "OPEN, low, found 5 December by reading; nothing has been seen to go wrong. When one CPU wakes a thread that belongs to another, it pushes a note onto that CPU's list in two steps, and the other CPU may catch the note between them, in which case it waits a moment, with interrupts off, for the second step. The same pattern exists in the path CPUs use to ask each other to do something at once, and there the pusher turns its own interrupts off for those two steps, so the wait is a few instructions. Here the pusher only forbids being switched out: an interrupt can still land on it between the two steps, and the waiting CPU then waits for that whole interrupt. The proof of the interrupts-off bound does model this wait, but assumes the interrupt that lands is one particular short kind. THE QUESTION: does the bound pay for the longest interrupt that can land there, or only for that kind? No deadlock is possible by reading: nothing that can run in that gap waits on the waiting CPU. Two ways to close it: restate the bound over every kind of interrupt, or turn interrupts off for the two steps as the other path does (a change to proved code).", "sched", None)],
    ]),
    ("G", "Signals", "The sends, the take, the frame check and the mask's writes are emitted. Nothing of signals is in flight.", [
        [("Proof", "Each send met by one take or one cancel, as a theorem (PEB-1086)",
          "", "proc", None),
         ("Proof", "The take under x86-TSO (PEB-1087)",
          "", "proc", None)],
    ]),
    ("F", "The file abstraction", "A tmpfs file is two nodes, the storage node and the vnode in use (the owner's design, 25 November). The count of uses behind unmount's busy answer is emitted and proved (PEB-1120), and nothing was found against the C it replaced.", [
        [("Proof", "The count of uses: the limits of its theorems (PEB-1122)",
          "They are for three nodes and one mount at a time. One mount is argued enough from three facts read in the C; the simulator has not been run with two. vnode_put is copied into the model, with no theorem joining it to the emitted text.", None, None)],
        [("Proof", "The directory's program, the vnode's and the count of uses as one (PEB-1123)",
          "Each is proved over its own words. Joining them is the same question as a contract for vnode_get and vnode_put.", None, "contracts for vnode_get and vnode_put (Y3)")],
        [("Feature", "A writev to the console is written whole (PEB-1116)",
          "It is written one piece at a time today, so two writers' lines can be split.", None, None)],
        [("Proof", "The descriptor, vnode and context modules as one program (PEB-1078)",
          "They are joined pairwise today.", None, "the lending switch (Y2)")],
    ]),
    ("X", "Above the core (held until the core is nailed)", "The owner's word of 25 November: no new work above the core until he says so. Everything here is filed and waits.", [
        [("Feature", "tmpfs rename (PEB-1060)",
          "rename, renameat and renameat2.", None, "the core")],
        [("Feature", "Local sockets at paths, and named datagram sockets (PEB-1117)",
          "", None, "the core")],
        [("Feature", "What the tmpfs left (PEB-1103 to PEB-1107, PEB-1109, PEB-1119)",
          "Remount; a link racing a node's last unlink; four small differences from Linux; the option parser's answer as a theorem; the mount-expiry mark; getcwd under a mount made above the cwd; a stress test that once reported frames lost.", None, "the core")],
        [("Feature", "The network through the daemon (PEB-1113, PEB-1064, PEB-1065)",
          "What UDP left; Go's net/http client; servers: listen and accept.", None, "the core")],
        [("Feature", "FUSE writes, directory changes and unmount proper (PEB-1057 to PEB-1059)",
          "", None, "the core")],
    ]),
]

# (title, answer or suggestion, [(row code, what waits)], [options], paragraph)
# An entry whose second field starts "DECIDED" is an answer; one that
# starts "EXPECTED" is coming to the owner and is not yet a decision;
# any other is open.
DECISIONS = [
    ("The proof that the run queue's lists stay sound with lending on (PEB-1171) says one instruction less than first written. Keep it so, or spend one to two days to say it?",
     "keep it. The coordinating session approved the narrowing on 5 December so the proof could land, and reverses it on your word",
     [("I1", "whether its first card is closed as it stands")],
     ["Keep the narrowing: the statement that a CPU has a thread in the middle of queueing it ends at the last write to the thread and the list, as the run queue's own proved invariant defines it. Given up: at the one instruction that releases the queue's lock, the statements do not say that no other CPU or lender has the same thread. The machine excludes it, since the lock is still held and the thread is on the list; that is read, not proved. Nothing in the repository uses the wider form.",
      "Say it: extend the run queue's own invariant to its release instruction, one to two working days inside the run-queue proofs, after which the wider statement is a theorem. The bound's proof (PEB-1165) starts that much later."],
     "The question this card held before, which of the two owed proofs comes first, is settled by events: the lists went first, as set, and their proof landed on 5 December after about 3.3 working days where 6 to 9.5 were estimated. The bound follows. When the six statements were read off the closing theorem, five and a half read off as written. The half that did not was one instruction wide: the statements had been written one instruction wider than the proved definition they stand on, which the coordinating session missed when it accepted them."),
    ("Lending is switched in. When a thread waiting for a CPU has its lent priority taken back too often, should the kernel panic at a measured limit, or only count? And is 'too often' counted over one stay on a run queue, as I read your 3 December decision? (PEB-1099)",
     "a counter the boot checks read and fail on, until the hand-off lock brings a proved limit; then the panic you decided on 3 December",
     [("Y2", "nothing waits on this: the count and the panic are both built and landed, with the limit set to 'none'. Measured so far: 0 in 24 boots on the kernel's real locks; thousands on a hand-made stress test, which a low limit would stop unless its threads are set apart. Your answer is the value of one constant")],
     ["A counter for now: each wait counts how often its lent priority was taken back; the boot checks read the worst count and fail above a set figure. Nothing stops a running kernel. The panic arrives with the hand-off lock, which proves the limit.",
      "A panic now, at a generous measured limit: closest to your rule that the kernel should stop rather than run on in a state nobody understands. The limit would be a measurement with a margin, not a theorem, so it could in principle stop a healthy kernel under a load nobody has measured."],
     "On 3 December you decided that a thread whose lent priority is taken back rejoins the back of its line, with a proved limit on how often that can happen in one wait and a panic past the limit. The limit is being proved as part of the hand-off lock, which now comes second. For the lending lock that goes in first it is not proved. Measured on the lock's simulator: 683 such cases in 24 million steps, none twice in one wait. So a panic at, say, a handful per wait would very likely never fire on a healthy kernel, but nothing proves it. This is the only piece of your earlier decisions that the new order touches. Since 4 December evening the next piece of the switch is planned to build both forms at once: each thread counts how often a lent priority was taken back from it during one stay on a run queue (from being queued to being picked), the kernel compares that with a limit and panics past it, and the boot checks read the worst count seen. With the limit set to 'none' that is the counter form; with a figure it is the panic form. So your answer changes one constant and no proof. One thing to confirm: I read your decision as being about a thread waiting for a CPU, so the count is per stay on a run queue. If you meant per wait on a lock, that is a different count, in the lock's own proof, and a separate piece. One part is read and not proved: the line that sets the count back to zero when a thread is queued is plain C, because proving it would mean re-proving the scheduler loop."),
    ("The kernel has a real priority inversion today, and only priority lending cures it. Switch lending in now, ahead of the hand-off lock? (PEB-1099, PEB-1157)",
     "DECIDED by the owner, 4 December: \"Lending now, ahead of the hand-off lock.\" Started the same day: the session that built the hand-off lock does the switch, 7 to 9.5 working days in day-sized pieces. One part is still open and is the card below: the panic or the counter",
     [("T5", "the hang is cured in 7 to 9.5 working days, not three weeks or more"),
      ("Y2", "the switch goes in first, with what it assumes written down"),
      ("Y7", "paused meanwhile; its seven landed pieces stand; about a day of the switch's work is redone when it replaces the lending lock")],
     ["Lending first. The lending lock, proved since 2 December, is emitted and replaces today's lock. 7 to 9.5 working days. The inversion is cured and its test goes into the boot checks. What is weaker until later work catches up, each to be written in the kernel's statement of guarantees: the lock's users keep their proofs under the simple memory model, but their proofs under the real x86 memory model are of the old lock until carried over (PEB-1125); the tie between the lock's proof and the scheduler's rests on four stated assumptions (PEB-1142); the lock still lets a newcomer pass a waiter, which is what the hand-off lock is for; and one decision of yours is revised for the interim, below.",
      "Hand-off lock first, as planned until now. Finish the gate-word lock, with or without its second-look change, then switch. The kernel gets the better lock in one step and nothing is done twice. Three weeks or more, and the test set keeps failing on the hang about once in 40 runs meanwhile.",
      "A stopgap: give the boot checks' busy threads the same priority as everything else, one line, so the hang stops showing. Not recommended alone: the fault stays in the kernel and the only test that shows it goes blind."],
     "Until 4 December the lending switch was to wait for the hand-off lock, on the view that nothing was broken meanwhile. The thread-storm hang (PEB-1157) changes that: it is a priority inversion, found by capturing a hung boot and confirmed by a control (see its card under Threads and processes). A low-priority thread holding a lock is kept off every CPU by better-priority threads that are themselves waiting, directly or not, for that lock. Lending is the cure and nothing else in the kernel is. Asked for this decision, the session building the hand-off lock checked the cost on scratch: all 12 users of the lock's contract pass under the lending lock with no work on them, and the C prints from the model as it stands. Much is already in the kernel: the lending bookkeeping and the scheduler's side of it were emitted in November and are simply not called. Not yet emitted: the lock's two functions, a queue of sleepers ordered by priority (today's is first come, first served), and the walk that passes a loan along a chain of locks. One mismatch to settle: the model keeps a lock's lending record with the lock, the emitted code keeps it with the queue of sleepers; the cheap fix adds two words to every lock. THE REVISED DECISION. On 3 December you chose a panic if a waiting thread has a lent priority taken back more often than a proved limit. That limit is proved as part of the hand-off lock and is not proved for the lending lock. A panic without a proved limit could stop a healthy kernel, so for the interim the proposal is a counter per wait that the boot checks read and fail on, and the panic when the hand-off lock brings the limit. If you would rather have the panic now at a generous measured limit, say so; that is in the spirit of your rule and costs nothing more. Both the working session and the coordinator recommend lending first. The second-look change to the hand-off lock (next card) is unaffected and is judged on its own merits after."),
    ("The hand-off's promise to a waiting thread has a hole. Close it by a change to the lock, for 10 to 11.5 working days?",
     "DECIDED by the owner, 4 December: \"Let's fix the hand-off lock to honor the bound.\" The change is made after the lending switch's remaining pieces and the two faults that were ahead of them (PEB-1168, PEB-1169). STARTED 5 December in a fresh session; its own estimate, after reading everything and rebuilding the changed lock, is 6 to 9.5 working days (it was 10 to 11.5)",
     [("Y7", "the promise to a waiter holds with no assumption; started 5 December; the fresh session's estimate is 6 to 9.5 working days"),
      ("Y2", "lending is switched in first (decided 4 December), so the switch does not wait on this")],
     ["Yes: on its second look the release takes the gate back before it wakes anybody, and wakes nobody if it cannot. Every sleeper that has lost is then handed the gate when its turn comes. A release that fails to take the gate back passes the sleepers' priority to the gate's new holder, along the chain of locks if that holder is itself waiting. 10 to 11.5 working days: 3 to 4 to carry the seven landed pieces over, 3 for the lending fix, 2 to 3 for the new bound, the rest for the re-lend's place in the proofs.",
      "No: keep the lock as written. The theorem for a waiter then carries an assumption (no release is caught in that window when the waiter joins the queue) that fails about once in a hundred wakes and that nothing can prove. It is recorded as an open qualification and the work ends that much sooner."],
     "The gate-word lock hands the lock to a waiter that has lost once (the owner's decisions of 2 and 3 December). Six of its eight pieces are proved. Writing the sixth, the working session found that one stretch has no bound. Proved: once a thread is handed the gate it takes the lock within a fixed number of steps, and nobody gets in first. Not provable of the lock as written: that a thread which has lost is ever handed the gate. One path is the cause. A release looks for sleepers, finds none, and frees the gate; a waiter joins the queue at that instant; the release looks again, sees it, and wakes it without the gate; the woken thread races and can lose again. Measured on the simulator: 20 of 1,520 wakes of sleepers that had lost went this way on 4 CPUs, 7 of 1,116 on 8. With the change: none, in every configuration tried, with every check passing; nothing added to the common, uncontended path; the lock's model grows from 443 to 450 instructions; the contract's pinned text is unchanged. How often a waiter is passed in practice hardly moves, because most passing happens before a thread joins the queue and behind better priorities, which is as agreed. What the change buys is the theorem without an assumption. Built and compared on scratch since, all of it simulator evidence and none of it proved. The gap the change opens in lending is real: when the release fails to take the gate back, the lock has sleepers and nobody is lent their priority. Two ways to close it were run. In the first, the release passes the loan to the gate's new holder and on along the chain of locks, reusing the walk a thread already does when it joins a queue: sound on every run, nothing added to the common path, and its code passes every check of the unchanged contract. In the second, the thread that takes a free gate checks for sleepers and lends to itself: broken, because between taking the lock and lending to itself it runs at its own priority with nobody's loan, and a middle-priority thread can hold it there for ever, which is the very thing lending exists to prevent. Random runs did not find that; a schedule driven by hand did. So the recommendation is the first shape. In the lock's model it is 596 instructions against 443 today, because the model writes the walk out twice; in the kernel's C it is one more call of a function that is already there. What it would then prove: a thread that has lost and joined the queue leaves the queue holding the gate, with no assumption; and its wait is bounded by the holds of those ahead of it at its level and of better priorities, under the two assumptions the lock's progress theorem already has (every holder lets go in bounded time; no thread waits for one lock while holding another). Not promised: a thread sleeping for the first time, which has not yet lost, is still woken once without the gate, by design."),
    ("The C library the tests need comes from one outside machine. Keep a copy somewhere else?",
     "DECIDED by the owner, 4 December: add the GitHub copy, so that test runs depend on as little as possible. Prepared the same evening, not yet pushed: the release file kept in the project's own repository, tried first, held to the same checksum. It waits on your word for one sentence in the copyright notice, which today claims every file in the repository",
     [("S5", "a new container can build the tests while musl's own site is down")],
     ["Yes, a copy on GitHub: one small repository or release of ours holding the 1 MB release file; the build tries musl's site, then musl's repository, then ours, and accepts only the pinned checksum from any of them.",
      "No, accept the gap: an outage stops new containers from running the differential tests until the site returns; containers that already have the library are not affected."],
     "The differential tests link against musl 1.2.5. Since 3 December the build pins it: the release file by checksum, or the source repository by commit, and it refuses anything else (PEB-1154, the owner's choice that day). What is left: the release site and the repository went down together three times on 3 December, about an hour each, so they are probably one machine. A container started during an outage has no library and cannot run 48 of the gate's tests; twice that day finished work waited on it. A copy on a host that is not musl's closes that. It needs a place to put the file, which is the owner's to name: the coordinator may write only to this repository, and a 1 MB binary does not belong in it."),
    ("May the contract's pinned description of the lending promise be corrected?",
     "DECIDED by the owner, 2 December: correct it. The statement does not change; the two sentences of its description that were untrue are rewritten, landed the same day",
     [("Y2", "done: the description names the proof and says the promise is the lock's half, joined to the scheduler's")],
     ["Yes: correct the two sentences; the statement they describe is untouched.",
      "No: leave the pinned text as it is and say the same in a note beside it."],
     "The pin is a file holding the exact text of the lock's contract, description included; the build fails if the two differ, and a pinned statement changes only on the owner's word. The description of the lending promise says that nothing proves it of the lending lock's code. Since 30 November something does. It also describes the second promise in terms of a quantity the proof turned out not to use."),
    ("The failures under KVM on the AMD host: how are they to be worked?",
     "DECIDED by the owner, 2 December: the owner works them from a local machine. The cloud sessions do not start on these three",
     [("H1", "three issues wait for a machine with KVM")],
     ["A session attached to the AMD host through Remote Control.",
      "The owner runs the two test scripts there with logs kept, and attaches the logs to the issues.",
      "Leave them until the core items in flight have landed."],
     "The cloud machines the sessions run on have no KVM. Nine boot checks and five judge programs failed in the one run made on 1 December; one is a known difference from Linux, the rest have no known cause, and some may be the tests' own races."),
    ("A waiter can be passed without limit: should the lock's release hand the lock to a waiter? (PEB-1144)",
     "DECIDED by the owner, 2 December: yes, hand off only to a waiter that has already lost once, before the lending switch. How to build it is the question below",
     [("Y7", "a bound for the particular waiter waits for this"), ("Y2", "the bound's size and the x86 carry wait for it too")],
     ["Keep barging: the promise stays 'taken by somebody'; a per-waiter bound holds only if the lock's users promise not to barge.",
      "Always hand off when a thread is waiting: simplest to prove and strictly fair, at a cost in throughput under contention.",
      "Hand off only to a waiter that has already been passed once: barging stays on the common path, and a waiter is passed at most once."],
     "Every bound proved of the kernel's sleeping lock, today's and the lending version, says a wanted lock is taken by somebody within a number of steps, never by the thread that wanted it: a newcomer may take a just-released lock ahead of the thread that was woken for it. Priority lending exists to bound how long a high-priority thread waits, so the promise it supports is weaker than the one the feature is for. Any hand-off changes a pinned statement of the lock's contract (every change of the owner word is an acquire from free or a release to free; a release that names the next owner is neither), and the proofs of the wake-up and of progress are redone for the new release. The uncontended paths cost the same. Doing it after the lending switch means proving the release twice, and the bound's size wants a change to the lock's code as well."),
    ("Which way should the hand-off be built? (PEB-1144)",
     "DECIDED by the owner, 3 December: the gate word. The two extra locked instructions on every uncontended acquire-and-release pair are accepted. Building began the same day",
     [("Y7", "the per-waiter bound is built on the route chosen"), ("Y2", "the lending switch waits for it")],
     ["The gate word: a private word a thread must take before it may try for the lock; a release hands it straight to the waiter. Nine to eleven days, the contract untouched, the simplest theorem. Price: four locked instructions per uncontended acquire-and-release, against two today.",
      "The reservation: a waiter that has lost reserves the lock for itself; others that see it stand aside. Ten to eleven days, the contract untouched, no extra locked instruction (one extra read). A weaker bound: it counts every thread that had already looked, which is threads and not CPUs unless preemption is turned off on the fast path, and that costs about what the gate word does.",
      "The true hand-off: the release writes the next owner into the lock itself. Weeks: the refinement checker, eleven pinned statements, today's lock and about 35 families of proofs above it all change. It buys nothing the gate word does not."],
     "You decided on 2 December that the lock hands off to a waiter that has lost once. All three ways were measured that day on scratch copies; nothing landed. Two findings hold for every route. First, 'passed at most once' cannot be a count: between a waiter's loss and its joining the sleepers the lock still looks uncontended, and others come and go (worst seen on 8 CPUs: 21 passes today, 11 with the reservation, 5 with the gate word). What each route gives is a bound in steps for the particular waiter. Second, the known starving schedule spins and never sleeps, so 'has lost' must count a thread that spun out; the spin limit then sets how much barging survives under contention. On that schedule the starved thread took the lock 0 times in 4,874 today, 812 against 2,560 with the reservation, 496 against 1,308 with the gate word. The gate word also nearly removes the cases where a queued thread has a lent priority taken back by another (25 in 82 million steps, against 683 in 24 million today), which is what the scheduler join and the back-of-the-line question below have to deal with. Until the lending switch, today's lock is unchanged under either cheap route and can still starve a thread."),
    ("When a lent priority is taken back from a thread that is waiting for a CPU, where does it rejoin its line? (PEB-1099)",
     "DECIDED by the owner, 3 December: the back of the line, as now, with a proved limit on how often it can happen in one wait, and a panic if the limit is passed. The limit is proved as a piece of the hand-off's work; the panic is wired in at the lending switch",
     [("Y2", "the lending switch should not go in before this is settled")],
     ["The back of its own priority's line, as now: simplest, and fair enough if it can happen only a bounded number of times per wait.",
      "The front: what Linux and POSIX do for a thread whose priority is lowered; it lets a just-woken thread pass peers that have waited longer.",
      "Its exact old place: the thread stays in its own priority's line while it is lent a better one. Exactly fair, and a large rework of the proved run queue."],
     "Found on 2 December while chasing a boot test (PEB-1143). The scheduler moves a queued thread to the back of a line whenever its priority changes. A test that lent and took back a priority thousands of times a round kept its threads at the back indefinitely. The hand-off measurement then counted who actually loses a loan this way in the lending lock (683 cases in 24 million simulated steps), and corrected my first reading. In 85 of 100 it is a thread that has just released the lock and not yet given back its own loan: it no longer holds the lock, and the back of its own line is plainly where it belongs. In 15 of 100 it is a waiter woken for the lock and passed by a newcomer; today that can happen more than once in a wait (twice was seen), and the hand-off is what bounds it: once under an exact hand-off, a few times under the reservation. Twice in 683 it was the lock's present holder, by a stale read, a known exception. None of this runs in the kernel today; it starts at the lending switch. If lock waits ever become abandonable (timeouts, kills) this changes, and keeping the exact place becomes the right structure."),
    ("The priority-lending proof, stage two: go?",
     "DECIDED in the doing: stages two and three were run from another coordinating session and landed on 29 and 30 November, each with limits now filed as PEB-1138 to PEB-1141",
     [("Y2", "landed, and joined on 2 December")],
     ["Go now, as one line of work beside the queued core items.",
      "Go in the plan's order, after the three queued core items.",
      "Hold: stage one stands by itself and changes nothing in the kernel."],
     "Stage one landed on 28 November: the real lending lock fits behind the present contract, so the lock's users need not be proved again. Stage two keeps the present promise, that a wanted lock is taken within a bound, and is the large one: the session that did stage one estimates two to three weeks of sessions as one line of work, perhaps one week if the mechanical part is spread over several sessions once the hard middle is done. Stage three, the new promise, is about a week after that middle and needs two things of the scheduler first. Each stage ends with a report; this is the report after the first."),
    ("Did \"1095 should panic\" mean the address-space hardening?",
     "DECIDED by the owner, 2026-11-28: yes, the address-space case is the one that should panic. Landed the same day (PEB-1112)",
     [("A1", "landed 28 November, as a panic")],
     ["Yes: nothing to do.",
      "No: say which thing should panic."],
     "On 27 November the open question was whether the two address-space functions should panic or return an error when they find an entry that names no frame. The answer came with the number of a different issue."),
    ("One commit on main does not build: squash it into its successor, or leave it? (PEB-812)",
     "DECIDED by the owner, 2026-11-28: \"Leave the broken build point in main history.\" Closed (PEB-812)",
     [],
     ["Leave it: the commit after it is whole, and the plan's handoff says which one does not build.",
      "Squash: main's history is rewritten once, by the owner or on his word."],
     "Commit 17a1079 of 24 November holds only three deletions of the \"one kernel\" work; its other paths were left unstaged by a failed add. The next commit is the rest. Filed on 24 November and never answered."),
    ("The interrupt-off bound will come out near twice the documented figure",
     "EXPECTED: it is now a theorem of the running program (28 November): 12,012 model steps at four CPUs then, 11,113 since the lock-order checker was made constant-time (3 December), where the theorem for the older scheduler, without the checker, said 6,924. Some of its terms are still counted by hand (PEB-1128)",
     [("S1", "proved the pass's bound"), ("I1", "the whole chain followed it")],
     ["Accept the larger figure, with the checker's share stated beside it.",
      "Make the lock-order checker cheaper inside a scheduler pass.",
      "Bound the build without the checker instead, if it is kept."],
     "Most of the growth is the lock-order checker: before each of a pass's 22 queue operations it scans what the CPU already holds, and that scan is bounded for a CPU holding fifteen locks. If a CPU in the pass provably holds nothing or one lock there, the bound falls by thousands."),
    ("Does a guarantee that holds given named hardware assumptions count as backed?",
     "DECIDED by the owner, 2026-11-28: yes, hardware assumptions count as backed. The scheduler's scorecard is to be re-tallied against one named list of them",
     [("S1", "the re-tally is part of what the port left (PEB-1130)")],
     ["Yes: a row is backed when its only gaps are assumptions from a short named list.",
      "No: keep \"backed\" for rows with no assumption at all, and accept that the scheduler's tally stays at zero."],
     "After the scheduler proof port, five of the scheduler's sixteen guarantees will rest only on the running program. Each still keeps one last gap that is not a theorem about the program: a hardware assumption or a line read by hand. Four have no theorem at all: fairness, the poll wait queue, bounded preemption, and interrupt threads preempting. Not urgent."),
    ("Is the kernel built without the lock-order checker a second kernel?",
     "DECIDED by the owner, 2026-11-28: \"Make the lock-order checker cheap and live with it.\" It is a permanent part of the kernel; its lookup is to be made constant-time and the unchecked build, which nothing uses, removed (PEB-1129, ready, not started)",
     [("I2", "the audit lists every site the checker wraps")],
     ["Remove the unchecked build: the checker is part of the kernel and of its bounds.",
      "Keep it as a measurement only, built by no test and shipped by nothing."],
     "The checker is linked around every core-lock call in the default build and is absent when the build is run with it switched off. You chose the default, checked build as the one whose bounds are proved."),
    ("A kernel state that is not understood: panic, or carry on with an error?",
     "DECIDED by the owner, 2026-11-27: panic. \"More broadly, we'd prefer to panic/assert than to try to forge boldly forward into misunderstood kernel states.\" Recorded in the plan and in the working rules. Beside it, as before: what a user program can cause is an error to that program and never a panic",
     [("A1", "the first use of the rule")], [], ""),
    ("The priority-lending proof: go, and how?",
     "DECIDED by the owner, 2026-11-27: go, as planned. Three stages with a report after each: the lending code meets the present contract; the present bound is kept; a holder lent priority runs within a bound. The C that lands is emitted from the proved model",
     [("Y2", "all three stages landed by 30 November, with limits")], [], ""),
    ("May the pinned contract of the lock gain declarations without asking?",
     "DECIDED by the owner, 2026-11-27: yes. An addition needs no further word; a pinned statement that changes still needs his",
     [("Y1", "adds a forward map beside the existing one")], [],
     "The pin is a file holding the exact text of the lock's contract. Every build regenerates that text and compares; if they differ the build fails."),
    ("Whose is the scheduler proof port?",
     "DECIDED by the owner, 2026-11-27: \"The scheduler proof port is yours, not mine. Please plan accordingly.\" Taken up the same day",
     [("S1", "done 28 November")], [], ""),
    ("Restate the theorems that name a program counter by number?",
     "DECIDED by the owner, 2026-11-27: \"Let's do 1.\" The meaning of each statement is kept; its text changes form",
     [("Y1", "in flight")], [], ""),
    ("Seal the adaptive lock?",
     "DECIDED by the owner, 2026-11-26: \"Please seal the adaptive lock.\" Done the same day: three tests the build runs",
     [("Y1", "what the seal left")], [],
     "No proof above the lock looks at its instructions; a change to its code rebuilds the lock and a short named list; the contract's statements are pinned."),
    ("What comes first: the core, or more of the system above it?",
     "DECIDED by the owner, 2026-11-25: the core. \"Let's mentally define a core set of primitives (synch, scheduling, interrupt delivery) and a UNIX core (address spaces, threads, processes, signals, the file abstraction distinct from real filesystems), and try to *really* nail them before opening wide into the universe of higher level things opened up by UDP, tmpfs, etc.\"",
     [("X1", "and every row of that lane: held")], [], ""),
    ("Should the kernel's basic sleeping lock lend priority, and how should its users be proved?",
     "DECIDED by the owner, 2026-11-25: \"yes, we need to have that be a priority-lending lock. Further, lock acquisition seems like one of the strongest possible examples of something where we need \"calls\" of the primitive to reuse proven results, instead of inlining.\" The lock became the first callee proved against by contract",
     [("Y2", "the lending proof")], [],
     "With it, on modularity: \"modularity is at least as important for the theory as for the code. There *must* be end-to-end preconditions and postconditions that vnode_get and vnode_put satisfy that would allow whatever proofs they are being inlined into to work, no?\""),
    ("A tmpfs file in use: one node or two?",
     "DECIDED by the owner, 2026-11-25: two. \"There really are two nodes here just as for an on-disk file system: the \"storage\" node (which happens to reside in RAM and be represented with a vnode-like layout) and in regular, in-memory vnode that represents a file in active use. This is the logically parsimonious design.\"",
     [("F1", "its count of uses is emitted and proved")], [], ""),
    ("Unmount's busy check walked every node under a lock",
     "DECIDED by the owner, 2026-11-25: \"it should be the case that the lock isn't held with interrupts disabled. Nobody should be resolving files from the \"top half\" of the interrupt handlers. (Please prove and assert this.) Then, make it constant time by counting references from outside the filesystem.\" Both done",
     [("I3", "what the first half left")], [], ""),
    ("May agents write to Linear without asking?",
     "DECIDED by the owner, 2026-11-25: yes. \"You have full command of our Linear instance; write with authority and gusto.\"",
     [], [], ""),
    ("Does a piece of work that has passed the gate wait for a word before it lands?",
     "DECIDED by the owner, 2026-11-24: no. It is committed and pushed to main",
     [], [], ""),
]

# (title, paragraph): calls the coordinating session made on its own
CALLS = [
    ("A thread keeps its CPU at its slice's end unless its own priority or better is queued",
     "Landed 2 December, and agreed by the owner the same day. Decided for the slice-end priority inversion (PEB-1137), because any real fix needs it: the scheduler's written guarantee of liveness said 'regardless of priority', and that sentence was true only because a worse-priority thread could take the CPU from a better one. For the kernel it now reads as strict priority: a queued thread of worse priority than the CPU's running thread waits for it. The page already said, of starvation, that lower priority may be starved by design. The theorems are unchanged and keep their own sentence. The owner may overrule; the alternative that keeps the old sentence displaces the better thread at every slice and costs a week."),
    ("The generated C stays checked in, marked as generated",
     "Asked by the owner on 1 December. Kept for now: the build's check that the Lean still emits exactly the C in the tree is what lets the kernel be built and read without Lean, and it shows a change to emitted C in review. The files are now marked as generated, so a diff tool folds them. To be looked at again when the emitted share is large enough that the check costs more than it gives."),
    ("Build defaults follow the machine",
     "The Lean thread count and the memory guard were raised on 1 December to suit one 32-core machine and made a four-core session unusable by default. They are now derived from the cores and memory of the machine the build runs on."),
    ("The tmpfs busy count stayed on main after it landed against a hold",
     "On 25 November the constant-time busy answer was pushed as hand-written C while a hold asked that it wait for its proof; the session had not read its messages. It was gated and judged, so it was kept, and a fresh session emitted and proved it on top the next day. Nothing was found against the C. Reverting was one commit and was offered to the owner."),
    ("The form of a restated theorem depends on where its set of pcs sits",
     "The contract's map is not one-to-one after a release: the release's tail has the same image as the client's next instruction. So \"the pcs whose image is a\" can be the old pc plus that tail. In a hypothesis that makes the theorem stronger and is accepted. In a conclusion (\"the run reaches the exit\") it would be weaker, so those use a forward map that gives the one exact pc. A third option, exposing each body's extent in the contract, was rejected."),
    ("The scheduler proof port was left alone for a week",
     "Its last commits carried the owner's name, and the coordinating session recorded it as his own work. It was not. Corrected on 27 November, and a session started the same hour."),
    ("An audit of every core-lock site before the interrupt-off bound is restated",
     "The port found three places where the bound's table leaves out the lock-order checker. It was told to list every site from the linked kernel before going on, with the term that covers each, and to say whether that list belongs in the build so that a new uncounted site fails it."),
    ("What a user program can cause is an error, never a panic",
     "Written beside the owner's rule of 27 November when it was recorded. A panic is for what only a fault of the kernel's own can reach. It matches what the project already did; it is the coordinating session's wording, not his."),
    ("Sessions report before the large edits",
     "Each brief now asks for a first report within the hour: the statements as they are and as they will be changed, or the proof's plan as a sum of named terms. A restated theorem that would have been weaker than the one it replaced was caught that way on 27 November."),
]

FLYING = {"Y2", "T5"}
e = html.escape
# directory, emitted files, emitted lines, trusted lines, Lean lines, largest trusted, what retires them
import subprocess, collections, os
_desc = {
    "arch": ("arch/x86_64", "start.c (the boot exercise), mmu.c, user.c, entry.S", "Hardware facts stay axioms."),
    "concurrency": ("concurrency", "headers, the lock and cross-call primitives, xcall_handlers.c, lockorder.c (the run-time order check)", "I2: the lock-order checker's cost in the bounds. The rest is emitted but for primitives and the handlers."),
    "threads": ("threads", "thread_alloc.c (the cache); exit and the reaper are emitted", "No open row."),
    "scheduler": ("scheduler", "sched.c (glue around the loop), pollwait.c", "S1 for the proofs. No row for sched.c."),
    "time": ("time", "callout_glue.c and headers; callout.c and tick.c are emitted", "I2 (the timer lock under the checker)"),
    "memory_management": ("memory_management", "boot_map.c, the tables, headers; the slab and the boot allocator are emitted", "No open row."),
    "vm": ("vm", "space.c, kstack.c; the region allocator is emitted", "A1 to A3"),
    "syscall": ("syscall", "syscall.h, dispatch_prims.h", "No open row."),
    "files": ("files", "vfs.c (the path's text, the mount table), calls.c, tmpfs.c, fuse.c, sock.c, epoll.c; the pipe, the counts and the name pools are emitted", "F1, F2 and F4; the call layer is PEB-1083 in Linear"),
    "proc": ("proc", "proc.c, sys.c, exec.c, signal.c; the mm's count is emitted", "A2, T1, T3, G1"),
    "devices": ("devices", "tty.c, printk.c; tty_write and console_write are emitted", "F3 for the console; the terminal is PEB-714 in Linear"),
    "lib": ("lib", "strstr.c, panic.c; string.c's five functions are emitted", "No row."),
}
_files = subprocess.run(['git', '-C', ROOT, 'ls-files'], capture_output=True, text=True).stdout.split()
_tab = collections.OrderedDict((d, [[], 0, 0, 0]) for d in _desc)
for f in _files:
    d = f.split('/')[0]
    if d not in _tab: continue
    n = sum(1 for _ in open(os.path.join(ROOT, f), errors='replace'))
    if f.endswith('.lean'): _tab[d][3] += n; continue
    if not f.endswith(('.c', '.S', '.h', '.ld')): continue
    head = open(os.path.join(ROOT, f), errors='replace').read(600)
    if 'Generated from' in head:
        _tab[d][0].append(os.path.basename(f)); _tab[d][1] += n
    else:
        _tab[d][2] += n
TRUST = [(_desc[d][0], ", ".join(sorted(v[0])), v[1], v[2], v[3], _desc[d][1], _desc[d][2]) for d, v in _tab.items()]
t_emit = sum(r[2] for r in TRUST)
t_trust = sum(r[3] for r in TRUST)
t_lean = sum(r[4] for r in TRUST)
trows = []
for d, files, em, tr, lean, big, retire in TRUST:
    share = f"{round(100 * em / (em + tr))}%"
    trows.append(
        f'<tr><th scope="row"><code>{e(d)}</code></th>'
        f'<td class="n">{em:,}</td><td class="n">{tr:,}</td><td class="n">{share}</td>'
        f'<td class="n">{lean:,}</td>'
        f'<td>{e(files) if files else "none yet"}</td><td>{e(big)}</td><td>{e(retire)}</td></tr>')

e = html.escape
rows_total = sum(len(l[3]) for l in LANES)
cards_total = sum(len(r) for l in LANES for r in l[3])
groups = {}
for code, _, _, rows in LANES:
    for i, r in enumerate(rows, 1):
        for c in r:
            if c[3]:
                groups.setdefault(c[3], set()).add(f"{code}{i}")
turns = sum(len(v) - 1 for v in groups.values())
side = rows_total - turns

road = []
for num, name, what, st in ROAD:
    label = "built" if st == "done" else "built, with open parts"
    road.append(f'<li class="tile {st}"><span class="num">{e(num)}</span>'
                f'<span class="tname">{e(name)}</span><span class="twhat">{e(what)}</span>'
                f'<span class="sr">{label}</span></li>')

decs = []
soon_decs = []
done_decs = []
def _shown(rec):
    # the label says what kind of line it is, so the word is not said twice
    for lead in ("EXPECTED: ", "EXPECTED ", "Taken as "):
        if rec.startswith(lead):
            rec = rec[len(lead):]
            return rec[:1].upper() + rec[1:]
    return rec
for title, rec, rows_, opts, para in DECISIONS:
    holds = "".join(f'<li><a href="#row-{e(c)}">{e(c)}</a> {e(w)}</li>' for c, w in rows_)
    optl = "".join(f"<li>{e(o)}</li>" for o in opts)
    decs.append(
        f'<details class="dec"><summary><span class="dtitle">{e(title)}</span>'
        f'<span class="drec"><b>{"Answer:" if rec.startswith("DECIDED") else "Coming:" if rec.startswith("EXPECTED") else "Taken as:" if rec.startswith("Taken") else "Suggested:"}</b> {e(_shown(rec))}</span>'
        f'<ul class="dholds" aria-label="Rows that wait on this">{holds}</ul>'
        f'<span class="dmore">Explain</span></summary>'
        f'<div class="dbody">{f"<p>{e(para)}</p>" if para else ""}{f"""<ul class="dopts">{optl}</ul>""" if opts else ""}'
        f'{"" if para or opts else "<p>Nothing more to explain: the answer above is the whole of it.</p>"}</div></details>')
    if rec.startswith("DECIDED"):
        done_decs.append(decs.pop())
    elif rec.startswith("EXPECTED"):
        soon_decs.append(decs.pop())
import importlib.util, sys
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location('planboard_archive', os.path.join(ROOT, 'tools', 'planboard_archive.py'))
_arch = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(_arch)
old_items = []
for title, rec, rows_, opts, para in _arch.OLD_DECISIONS:
    # the row codes are that day's rows: shown as text, not as links
    holds = "".join(f'<li><span class="oldcode">{e(c)}</span> {e(w)}</li>' for c, w in rows_)
    optl = "".join(f"<li>{e(o)}</li>" for o in opts)
    old_items.append(
        f'<details class="dec call"><summary><span class="dtitle">{e(title)}</span>'
        f'<span class="drec"><b>Answer:</b> {e(rec)}</span>'
        f'<ul class="dholds" aria-label="Rows of that day">{holds}</ul>'
        f'<span class="dmore">Explain</span></summary>'
        f'<div class="dbody">{f"<p>{e(para)}</p>" if para else ""}<ul class="dopts">{optl}</ul></div></details>')
for title, para in _arch.OLD_CALLS:
    old_items.append(f'<details class="dec call"><summary><span class="dtitle">{e(title)}</span>'
                     f'<span class="dmore">Explain</span></summary><div class="dbody"><p>{e(para)}</p></div></details>')
calls = []
for title, para in CALLS:
    calls.append(f'<details class="dec call"><summary><span class="dtitle">{e(title)}</span>'
                 f'<span class="dmore">Explain</span></summary><div class="dbody"><p>{e(para)}</p></div></details>')

lanes = []
for code, name, note, rows in LANES:
    out = [f'<section class="lane" aria-labelledby="lane-{code}">',
           f'<div class="lanehead"><h3 id="lane-{code}">{e(name)}</h3><p>{e(note)}</p>'
           f'<span class="lanecount">{len(rows)} row{"s" if len(rows) != 1 else ""}</span></div>',
           '<div class="rows">']
    for i, r in enumerate(rows, 1):
        wide = ' wide' if len(r) > 1 else ''
        out.append(f'<div class="row{wide}" id="row-{code}{i}"><span class="code">{code}{i}</span><ol class="chain">')
        landed = [c[2].startswith(("LANDED", "DONE")) for c in r]
        head = landed.index(False) if False in landed else len(r)
        for j, (kind, title, detail, hz, waits) in enumerate(r):
            cls = "card"
            if landed[j]:
                cls += " landed"
            elif waits:
                cls += " waits"
            elif j == head:
                cls += " ready"
            tags = [f'<span class="kind k-{kind.lower()}">{e(kind)}</span>']
            if hz:
                tags.append(f'<span class="hz hz-{hz}">{e(HZ[hz])}</span>')
            if landed[j]:
                tags.append('<span class="fly">landed</span>')
            elif waits:
                tags.append(f'<span class="after">after {e(waits)}</span>')
            elif j == head and f"{code}{i}" in FLYING:
                tags.append('<span class="fly">in flight</span>')
            elif j == head:
                tags.append('<span class="start">can start</span>')
            d = f'<p>{e(detail)}</p>' if detail else ''
            out.append(f'<li class="{cls}"><h4>{e(title)}</h4>{d}<div class="tags">{"".join(tags)}</div></li>')
        out.append('</ol></div>')
    out.append('</div></section>')
    lanes.append('\n'.join(out))

hzlegend = ''.join(
    f'<li><span class="hz hz-{k}">{e(v)}</span><span class="who">{", ".join(sorted(groups.get(k, [])))}</span></li>'
    for k, v in HZ.items())

PAGE = f'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Punix Plan Board</title>
<meta name="claude:viewport-fit-sides" content="cover">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600&family=Space+Grotesk:wght@500;600&family=JetBrains+Mono:wght@400;500&display=swap">
<style>
/* Layout: a board read top to bottom. A strip of what is built, then lanes of
   open work; each row in a lane is one worker's queue, left to right. */
:root {{
  --board: #eef1f4; --panel: #f8f9fb; --card: #ffffff; --ink: #18212c; --muted: #566270;
  --line: #cdd4dc; --dot: #d9dfe6;
  --done: #1c6e47; --done-bg: #dff0e7; --part: #8f5200; --part-bg: #fbecd2;
  --ready: #1b57b0; --ready-bg: #e2ecfb; --wait: #606b78; --wait-bg: #e7ebf0;
  --hz-lock: #b3261e; --hz-space: #6f3aa8; --hz-proc: #0b6e66; --hz-sched: #8a5a00;
  --display: "Space Grotesk", "Inter", system-ui, sans-serif;
  --body: "Inter", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "JetBrains Mono", ui-monospace, "SFMono-Regular", Menlo, monospace;
}}
@media (prefers-color-scheme: dark) {{ :root:not([data-theme="light"]) {{
  --board: #11151a; --panel: #161b21; --card: #1b2129; --ink: #e5eaf0; --muted: #98a4b2;
  --line: #2c3540; --dot: #232b34;
  --done: #63d39c; --done-bg: #15301f; --part: #f0b662; --part-bg: #38290f;
  --ready: #84b2ff; --ready-bg: #14273f; --wait: #98a4b2; --wait-bg: #20272f;
  --hz-lock: #ff8f86; --hz-space: #c8a2f2; --hz-proc: #5fd5c8; --hz-sched: #e6b84a;
  color-scheme: dark }} }}
:root[data-theme="dark"] {{
  --board: #11151a; --panel: #161b21; --card: #1b2129; --ink: #e5eaf0; --muted: #98a4b2;
  --line: #2c3540; --dot: #232b34;
  --done: #63d39c; --done-bg: #15301f; --part: #f0b662; --part-bg: #38290f;
  --ready: #84b2ff; --ready-bg: #14273f; --wait: #98a4b2; --wait-bg: #20272f;
  --hz-lock: #ff8f86; --hz-space: #c8a2f2; --hz-proc: #5fd5c8; --hz-sched: #e6b84a;
  color-scheme: dark }}
* {{ box-sizing: border-box }}
body {{ background: var(--board); color: var(--ink); font-family: var(--body); font-size: 14px; line-height: 1.45;
  background-image: radial-gradient(var(--dot) 1px, transparent 1px); background-size: 22px 22px;
  padding-block: 28px 56px;
  padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px)) }}
.wrap {{ max-width: 1240px; margin: 0 auto; display: flex; flex-direction: column; gap: 34px }}
h1, h2, h3, h4 {{ font-family: var(--display); margin: 0; text-wrap: balance }}
h1 {{ font-size: 30px; font-weight: 600; letter-spacing: -0.01em }}
h2 {{ font-size: 19px; font-weight: 600 }}
p {{ margin: 0 }}
.sr {{ position: absolute; width: 1px; height: 1px; overflow: hidden; clip: rect(0 0 0 0) }}
header .lede {{ max-width: 68ch; color: var(--muted); margin-top: 8px; font-size: 15px }}
.asof {{ font-family: var(--mono); font-size: 12px; color: var(--muted); margin-top: 10px }}
.handoff {{ white-space: pre-wrap; font-family: var(--mono); font-size: 13px; line-height: 1.5; margin: 0; padding: 14px 16px; border: 1px solid var(--line, #8884); border-radius: 8px; overflow-x: auto }}
.stats {{ display: flex; flex-wrap: wrap; gap: 10px 28px; margin-top: 18px }}
.stat {{ display: flex; align-items: baseline; gap: 8px }}
.stat b {{ font-family: var(--display); font-size: 26px; font-weight: 600; font-variant-numeric: tabular-nums }}
.stat span {{ color: var(--muted) }}
.sechead {{ display: flex; flex-wrap: wrap; align-items: baseline; gap: 6px 16px; margin-bottom: 12px }}
.sechead p {{ color: var(--muted); max-width: 70ch }}

/* the built road */
.road {{ list-style: none; margin: 0; padding: 0; display: grid; gap: 8px;
  grid-template-columns: repeat(auto-fill, minmax(168px, 1fr)) }}
.tile {{ position: relative; background: var(--done-bg); border: 1px solid transparent; border-radius: 6px;
  padding: 8px 10px 9px 44px; min-width: 0; min-height: 58px }}
.tile.part {{ background: var(--part-bg); border: 1px dashed var(--part) }}
.tile .num {{ position: absolute; left: 10px; top: 9px; font-family: var(--mono); font-weight: 500; font-size: 13px;
  color: var(--done); width: 28px }}
.tile.part .num {{ color: var(--part) }}
.tname {{ display: block; font-weight: 600; font-size: 13.5px }}
.twhat {{ display: block; color: var(--muted); font-size: 12.5px }}
.roadkey {{ display: flex; flex-wrap: wrap; gap: 6px 18px; margin-top: 10px; color: var(--muted); font-size: 12.5px }}
.sw {{ display: inline-block; width: 12px; height: 12px; border-radius: 3px; vertical-align: -1px; margin-right: 6px }}
.sw.done {{ background: var(--done-bg); border: 1px solid var(--done) }}
.sw.part {{ background: var(--part-bg); border: 1px dashed var(--part) }}

/* how to read */
.read {{ background: var(--panel); border: 1px solid var(--line); border-radius: 8px; padding: 14px 16px;
  display: grid; gap: 14px 28px; grid-template-columns: repeat(auto-fit, minmax(250px, 1fr)) }}
.read h4 {{ font-size: 13px; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); margin-bottom: 6px;
  font-family: var(--body); font-weight: 600 }}
.read p {{ max-width: 46ch }}
.hzlist {{ list-style: none; margin: 0; padding: 0; display: grid; gap: 6px }}
.hzlist li {{ display: flex; flex-wrap: wrap; align-items: center; gap: 8px }}
.who {{ font-family: var(--mono); font-size: 12px; color: var(--muted) }}

/* lanes */
.lanes {{ display: flex; flex-direction: column; gap: 14px }}
.lane {{ display: grid; grid-template-columns: 210px minmax(0, 1fr); gap: 0 18px; background: var(--panel);
  border: 1px solid var(--line); border-radius: 8px; padding: 14px 16px }}
.lanehead h3 {{ font-size: 16px; font-weight: 600 }}
.lanehead p {{ color: var(--muted); font-size: 12.5px; margin-top: 4px }}
.lanecount {{ display: inline-block; margin-top: 8px; font-family: var(--mono); font-size: 12px; color: var(--muted) }}
.rows {{ display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 12px 22px; min-width: 0 }}
.row {{ display: grid; grid-template-columns: 34px minmax(0, 1fr); gap: 10px; align-items: start }}
.row.wide {{ grid-column: 1 / -1 }}
.code {{ font-family: var(--mono); font-weight: 500; font-size: 12.5px; color: var(--ink); background: var(--card);
  border: 1px solid var(--line); border-radius: 999px; text-align: center; padding: 3px 0; margin-top: 6px }}
.chain {{ list-style: none; margin: 0; padding: 0; display: flex; flex-wrap: wrap; gap: 10px 30px; min-width: 0 }}
.card {{ position: relative; flex: 1 1 215px; max-width: 320px; min-width: 0; background: var(--card);
  border: 1px solid var(--line); border-radius: 6px; padding: 9px 11px 10px; display: flex; flex-direction: column; gap: 5px }}
.card.ready {{ border-color: var(--ready); box-shadow: inset 3px 0 0 var(--ready) }}
.card.waits {{ background: var(--wait-bg); border-style: dashed }}
.card h4 {{ font-family: var(--body); font-size: 13.5px; font-weight: 600; line-height: 1.3 }}
.card p {{ color: var(--muted); font-size: 12.5px }}
.card + .card::before {{ content: "\\2192"; position: absolute; left: -23px; top: 50%; transform: translateY(-50%);
  color: var(--muted); font-size: 16px; line-height: 1 }}
.tags {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: auto; padding-top: 3px }}
.kind, .hz, .after, .start, .fly {{ font-size: 11px; line-height: 1; padding: 4px 6px; border-radius: 4px; white-space: nowrap }}
.kind {{ background: var(--wait-bg); color: var(--muted); text-transform: uppercase; letter-spacing: 0.05em; font-weight: 600 }}
.start {{ background: var(--ready-bg); color: var(--ready); font-weight: 600 }}
.fly {{ background: var(--done-bg); color: var(--done); font-weight: 600 }}
.after {{ background: transparent; color: var(--wait); border: 1px dashed var(--wait); font-family: var(--mono) }}
.hz {{ font-family: var(--mono); border: 1px solid currentColor; background: var(--card) }}
.hz-lock {{ color: var(--hz-lock) }} .hz-space {{ color: var(--hz-space) }}
.hz-proc {{ color: var(--hz-proc) }} .hz-sched {{ color: var(--hz-sched) }}
.k-finding {{ background: var(--part-bg); color: var(--part) }}
.hz, .after {{ white-space: normal; line-height: 1.25; overflow-wrap: anywhere }}

.trust {{ overflow-x: auto; background: var(--panel); border: 1px solid var(--line); border-radius: 8px }}
.trust table {{ border-collapse: collapse; width: 100%; min-width: 880px; font-size: 13px }}
.trust th, .trust td {{ text-align: left; vertical-align: top; padding: 8px 12px; border-bottom: 1px solid var(--line) }}
.trust thead th {{ font-size: 11.5px; text-transform: uppercase; letter-spacing: 0.05em; color: var(--muted); font-weight: 600 }}
.trust tbody th {{ font-weight: 500; white-space: nowrap }}
.trust td.n, .trust th.n {{ text-align: right; font-variant-numeric: tabular-nums; white-space: nowrap }}
.trust td {{ color: var(--muted) }} .trust td.n {{ color: var(--ink) }}
.trust tfoot td, .trust tfoot th {{ border-bottom: 0; font-weight: 600; color: var(--ink) }}
.limits {{ display: grid; gap: 12px 28px; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)) }}
.limits h4 {{ font-family: var(--body); font-size: 14px; font-weight: 600; margin-bottom: 4px }}
.limits p {{ color: var(--muted); max-width: 48ch }}
footer {{ color: var(--muted); font-size: 12.5px; max-width: 80ch; border-top: 1px solid var(--line); padding-top: 14px }}
code {{ font-family: var(--mono); font-size: 0.92em }}

@media (max-width: 760px) {{
  h1 {{ font-size: 25px }}
  .lane {{ grid-template-columns: minmax(0, 1fr); gap: 12px }}
  .rows {{ grid-template-columns: minmax(0, 1fr) }}
  .chain {{ flex-direction: column; gap: 26px }}
  .card {{ max-width: none; flex: 0 0 auto }}
  .card + .card::before {{ content: "\\2193"; left: 14px; top: -21px; transform: none }}
}}
/* decisions */
.decide {{ background: var(--part-bg); border: 1px solid var(--part); border-radius: 10px; padding: 16px 18px 14px }}
.decide h2 {{ color: var(--ink) }}
.decide .sechead p {{ color: var(--ink) }}
.decide h3 {{ font-size: 13px; font-weight: 600; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted);
  margin: 16px 0 8px }}
.declist {{ display: flex; flex-direction: column; gap: 8px }}
.archive {{ margin-top: 18px }}
.older {{ color: var(--muted); font-size: 12.5px; margin-top: 10px }}
.oldcode {{ font-family: var(--mono); font-size: 12px; color: var(--muted); border: 1px solid var(--line);
  border-radius: 4px; padding: 1px 6px; margin-right: 4px }}
.archive > summary {{ cursor: pointer; font-family: var(--mono); font-size: 13px; color: var(--muted); padding: 8px 0 }}
.archive > summary:focus-visible {{ outline: 2px solid var(--ready); outline-offset: 2px; border-radius: 4px }}
.archive[open] > summary {{ margin-bottom: 8px }}
.dec {{ background: var(--card); border: 1px solid var(--line); border-left: 4px solid var(--part); border-radius: 6px }}
.dec.call {{ border-left-color: var(--wait) }}
.dec summary {{ list-style: none; cursor: pointer; padding: 10px 12px; display: grid; gap: 4px 16px;
  grid-template-columns: minmax(0, 1fr) auto; align-items: start }}
.dec summary::-webkit-details-marker {{ display: none }}
.dec summary:focus-visible {{ outline: 2px solid var(--ready); outline-offset: 2px; border-radius: 4px }}
.dtitle {{ font-family: var(--display); font-weight: 600; font-size: 15px; grid-column: 1 }}
.drec {{ grid-column: 1; color: var(--ink) }}
.drec b {{ color: var(--part); font-weight: 600 }}
.dholds {{ grid-column: 1; list-style: none; margin: 0; padding: 0; color: var(--muted); font-size: 13px }}
.dholds a {{ font-family: var(--mono); font-size: 12px; color: var(--ready); background: var(--ready-bg);
  border-radius: 4px; padding: 1px 6px; text-decoration: none; margin-right: 4px }}
.dholds a:hover {{ text-decoration: underline }}
.dmore {{ grid-column: 2; grid-row: 1; font-size: 12.5px; color: var(--ready); white-space: nowrap; padding-top: 2px }}
.dmore::after {{ content: " +" }}
.dec[open] .dmore::after {{ content: " −" }}
.dbody {{ padding: 2px 12px 12px; border-top: 1px dashed var(--line); margin-top: 2px }}
.dbody p {{ max-width: 78ch; margin-top: 10px }}
.dopts {{ margin: 10px 0 0; padding-left: 18px; max-width: 78ch; color: var(--ink) }}
.dopts li {{ margin-top: 4px }}
.row:target {{ outline: 2px solid var(--part); outline-offset: 3px; border-radius: 6px }}
@media (max-width: 560px) {{ .dec summary {{ grid-template-columns: minmax(0, 1fr) }} .dmore {{ grid-column: 1; grid-row: auto }} }}
</style>

<div class="wrap">
<header>
  <h1>Punix plan board</h1>
  <p class="lede">A formally verified kernel that runs Linux binaries: Lean proofs emit the C. It boots to a shell, runs Go programs and talks to a network. Since 25 November the work is on the core, by the owner's word: synchronisation, scheduling and interrupt delivery; address spaces, threads, processes, signals and the file abstraction. Nothing above the core is started until it is nailed.</p>
  <p class="asof">decisions, rows and limits: brought up to 2026-12-05, 19:16 UTC, and kept at each landing. The handoff is read from PLAN.md at each run.</p>
  <div class="stats">
    <div class="stat"><b>{len(ROAD)}</b><span>items built, {sum(1 for r in ROAD if r[3] == "part")} with open parts</span></div>
    <div class="stat"><b>{len(FLYING)}</b><span>rows in flight, of {rows_total} open ({cards_total} pieces of work)</span></div>
    <div class="stat"><b>{len(decs)}</b><span>question{"" if len(decs) == 1 else "s"} open with the owner</span></div>
    <div class="stat"><b>{round(100 * t_emit / (t_emit + t_trust))}%</b><span>of kernel C lines are emitted from proofs</span></div>
  </div>
</header>

<section class="decide" aria-labelledby="h-decide">
  <div class="sechead"><h2 id="h-decide">Waiting on the owner (2 December)</h2>
    <p>{len(decs)} question{"" if len(decs) == 1 else "s"} open. Nothing in flight is blocked on either. Open one for the choices.</p></div>
  <div class="declist">
{chr(10).join(decs)}
  </div>
  <h3>Coming to you soon, not yet decisions</h3>
  <div class="declist">
{chr(10).join(soon_decs)}
  </div>
  <h3>Answered by you, 24 to 27 November, newest first</h3>
  <div class="declist">
{chr(10).join(done_decs)}
  </div>
  <details class="archive"><summary>{len(calls)} calls the coordinating session made on its own this week</summary>
  <div class="declist">
{chr(10).join(calls)}
  </div>
  </details>
  <details class="archive"><summary>Older record, as written then: {len(_arch.OLD_DECISIONS)} answers of 12 to 16 November and {len(_arch.OLD_CALLS)} calls made while you were away</summary>
  <p class="older">Kept word for word from the board of 16 November. The row codes in these (B1, V1, S1, F4 and the rest) are that day's rows, not the rows below, and "in flight" in them was true then.</p>
  <div class="declist" style="margin-top:8px">
{chr(10).join(old_items)}
  </div>
  </details>
</section>

<section aria-labelledby="h-road">
  <div class="sechead"><h2 id="h-road">Built so far</h2>
    <p>In the order the plan took them: each step produced something that runs.</p></div>
  <ol class="road">
{chr(10).join(road)}
  </ol>
  <div class="roadkey"><span><span class="sw done"></span>built</span>
    <span><span class="sw part"></span>built, with open parts: the open part is a row below, or is held above the core</span></div>
</section>

<section aria-labelledby="h-open">
  <div class="sechead"><h2 id="h-open">Open work</h2>
    <p>{len(LANES)} lanes, {rows_total} rows: one lane for each part of the core as the owner named it, and a last lane for what is held above it. Each piece ends with its Linear number. Nothing here stops the kernel from running; it is what the plan still owes.</p></div>

  <div class="read">
    <div><h4>Rows run side by side</h4>
      <p>A row is one worker's queue. Read it left to right: each piece needs the one before it. Two rows can run at the same time unless they carry the same module tag.</p></div>
    <div><h4>The first piece of a row can start</h4>
      <p>A blue edge marks it, and a green "in flight" tag means a session is on that row now. A session takes one piece, reports before its large edits, and lands on main when the gate passes. A dashed grey piece waits on something named on its tag.</p></div>
    <div><h4>Same tag, take turns</h4>
      <ul class="hzlist">{hzlegend}</ul></div>
  </div>

  <div class="lanes" style="margin-top:14px">
{chr(10).join(lanes)}
  </div>
</section>

<section aria-labelledby="h-trust">
  <div class="sechead"><h2 id="h-trust">Trusted and emitted</h2>
    <p>Lines of C, assembly and headers on main, by directory. Emitted code is printed from a Lean term that is proved first; trusted code is hand-written, with what it is relied on for listed in the invariants files. Lean lines are the models and proofs beside them.</p></div>
  <div class="trust" tabindex="0" role="region" aria-label="Trusted and emitted lines by directory">
  <table>
    <thead><tr><th scope="col">Directory</th><th scope="col" class="n">Emitted</th><th scope="col" class="n">Trusted</th>
      <th scope="col" class="n">Emitted share</th><th scope="col" class="n">Lean</th>
      <th scope="col">Emitted files</th><th scope="col">Largest trusted</th><th scope="col">Row that retires it</th></tr></thead>
    <tbody>
{chr(10).join(trows)}
    </tbody>
    <tfoot><tr><th scope="row">All</th><td class="n">{t_emit:,}</td><td class="n">{t_trust:,}</td>
      <td class="n">{round(100 * t_emit / (t_emit + t_trust))}%</td><td class="n">{t_lean:,}</td>
      <td colspan="3">Lines count less than what they guard: the emitted share is the locks, the scheduler, the queues, the shootdown, the cross-call, the allocators of frames and regions, the reference counts of files and vnodes, and every user pointer the dispatcher takes.</td></tr></tfoot>
  </table>
  </div>
</section>

<section aria-labelledby="h-handoff">
  <div class="sechead"><h2 id="h-handoff">Handoff</h2>
    <p>PLAN.md's HANDOFF section, word for word: the record a session reads first. Long; the sections above are the short form.</p></div>
  <details class="archive"><summary>Show the handoff ({len(HANDOFF.splitlines())} lines)</summary>
  <pre class="handoff">{html.escape(HANDOFF)}</pre>
  </details>
</section>

<section aria-labelledby="h-limits">
  <div class="sechead"><h2 id="h-limits">What limits running them together</h2></div>
  <div class="limits">
    <div><h4>One heavy Lean job per machine</h4>
      <p>HACKING.md's memory rule. Rows in parallel means one cloud session per row, each in its own container.</p></div>
    <div><h4>A whole build from an empty cache is over two hours</h4>
      <p>Every new session pays it once before it can measure anything, and a container cuts a background command at two hours, so long builds run detached with a wake-up set.</p></div>
    <div><h4>Everything lands on main behind one gate</h4>
      <p>Build with no warning, the boot test, the differential test. A session rebases before it pushes and runs the gate again if the rebase brought in proofs or C. Sessions read messages late: a hold goes in the brief, not in a message.</p></div>
    <div><h4>The lock's clients and the scheduler do not meet</h4>
      <p>No scheduler module depends on the adaptive lock, so the restatement and the scheduler proof port run side by side. They share only the documents and <code>Guarantees.lean</code>.</p></div>
    <div><h4>Usage</h4>
      <p>The account's weekly limit showed a warning level on 2026-11-26. Two larger-model sessions are running.</p></div>
  </div>
</section>

<footer>
  PLAN.md is the record and Linear (project "Punix: the proved kernel") tracks each piece; this page is the short form of both, written by tools/planboard.py. The split into rows and the module tags are a reading of which files each piece edits.
</footer>
</div>
</html>
'''
with open(OUT, 'w') as f:
    f.write(PAGE)
print(OUT, rows_total, cards_total, side, turns, {k: sorted(v) for k, v in groups.items()})
