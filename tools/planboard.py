# Copyright 2026 Pebblebed Management Company, LLC.
# Writes doc/plan-board.html, the Punix plan board (one HTML page):
#     python3 -I tools/planboard.py
# Its first section is PLAN.md's HANDOFF section, read from PLAN.md,
# which is the source for where things stand. The rows, decisions
# and calls below it are this file's own tables as they stood on
# 2026-11-16 15:20 UTC, kept for the record of what was asked and
# answered; they were not brought up to the handoff's date. The
# "Trusted and emitted" table is counted from the tree at each run.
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
    ("7e", "Scheduler's bounds", "schedule, drain and lock tenure bounded", "done"),
    ("8", "Memory", "Frame allocator proved, slab over it", "done"),
    ("8b", "Dynamic threads", "Records from the slab, exit, a reaper", "done"),
    ("9", "Virtual memory", "TLB model, shootdown, address spaces", "part"),
    ("10", "User mode", "Ring 3, syscall entry, copy primitives", "done"),
    ("11", "Processes", "clone, exec, exit, wait, signals", "done"),
    ("12", "Syscall surface", "musl runs; 89 ABI lines match Linux", "part"),
    ("13", "Files and console", "VFS, pipes, the terminal", "done"),
    ("14", "Boot to shell", "busybox ash, a scripted session matches", "done"),
    ("15", "Job control", "Groups, sessions, stop and continue", "done"),
    ("16", "Poll's wait queue", "Event-driven poll", "done"),
    ("17", "Keyboard and display", "PS/2 on IRQ 1, an interactive console", "done"),
]

HZ = {
    "loop": "scheduler/loop.lean",
    "vm": "vm/tlb.lean, space.lean",
    "proc": "proc/",
    "disp": "syscall/dispatch.lean",
}

# card: (kind, title, detail, hazard or None, waits-on or None)
LANES = [
    ("M", "Memory model", "The scheduler loop has its x86-TSO theorem (2026-11-11), and the cross-call and wake list theirs with interrupts sharing a store buffer.", [
        [("Proof", "Sleep queue's wait composed under the loop",
          "The loop's block across the switch is in; the queue's wait over it is not. Waits on the run queue's second family.", None, None),
         ("Proof", "7e's bounds under TSO",
          "The trace form exists (tenure_bounded). Its transfer to TSO does not.", None, None)],
        [("Proof", "Page walker as a TSO participant",
          "In for the kernel virtual area. The space program's follows copy-on-write. Its three hardware lines were answered by the owner 2026-11-12.", "vm", None)],
        [("Model", "Weak memory for aarch64 and riscv",
          "No model exists. Those builds emit seq_cst and claim no latency bound.", None, None)],
    ]),
    ("B", "Bounds and progress", "The root liveness guarantee is proved of a queue and its CPU (2026-11-11). Lending is on the critical path.", [
        [("Feature", "Priority lending: the levelled turnstile and the walk",
          "The levelled turnstile's step theorem is being proved step by step in small grains: the step theorem is proved (2026-11-13): every step of the turnstile's program keeps its invariant, which gained eight clauses on the way. Its named theorems, its first-in-first-out order and its x86-TSO form are proved too. The exports the walk and the requeue wait for are proved (2026-11-13): the row is finished. Everything left in lending is for the larger model: the walk's exception list and cover, the requeue's simulation, and the lending calls in the lock. The walk's first family is retired. The walk's level invariant is proved (2026-11-13, by the larger-model session the owner authorised): with exactly the two exception windows the simulator left, a turnstile that lends, lends at least every sleeper's level, under SC and x86-TSO. The cover with no chain lock held is proved for two of its three clauses (2026-11-13). The second was false as the plan worded it and is proved with one more exception window, a walker between two locks; whether to close that window in the walk is an open decision. The third clause is written down and holds on every simulator run; its proof is owed.", None, None),
         ("Proof", "The lending guarantee",
          "For every thread blocked on a lock, its holder inherits at least its priority, or a wake is on its way.", None, None)],
        [("Proof", "The requeue beside the loop",
          "The doubly linked run queue is the emitted one. The three small grains are done: starvation freedom under requeues is stated, and a requeue that returns zero is proved under x86-TSO. Joined on 2026-11-13 by the larger-model session: the requeue and the loop are one transition system, and the loop's twelve theorems hold of every state it reaches. Starvation freedom among peers under requeues is proved too (2026-11-13): on schedules where an agent holding the served ticket is among those waited on, a thread with p ahead of it at its level is taken within (p + 2) rounds of the liveness bound, counted over CPUs and agents together. Without that discipline the sentence is false, since nothing makes an agent step. Owed: the x86-TSO form.", None, None)],
        [("Proof", "Fairness: lag at most TS",
          "Decided 2026-11-12: the bound is restricted to threads that use their slices. The theorem and the reworded guarantee are one grain, after lending lands.", None, None),
         ("Proof", "The tick's own machine",
          "The tick is a discipline read of the kernel. The latch, slice count and mask as a monitor would make it a theorem.", "loop", None)],
        [("Proof", "D, the holder's stretch off its CPU",
          "Assumed by the adaptive lock's bounds. Proved only while nothing better-ranked arrives.", None, None),
         ("Measure", "Bind the constants",
          "CORE_MAX, S, INTR_OFF_MAX and IPI_MAX are unbound. Only T is measured.", None, None)],
    ]),
    ("V", "Virtual memory", "Copy-on-write landed 2026-11-12 with a proved share count. The region allocator's count is proved on the C's runs.", [
        [("Proof", "Copy-on-write, the rest",
          "Fork and the write fault are in, and the concrete program is proved under x86-TSO (2026-11-12). After the unmap's cross-call no CPU remembers the cleared entry (proved). The small grains are done; the printer that emits it and a frame's bytes in the model are for the larger model.", "vm", None)],
        [("Model", "The pager interface, as a design",
          "Decided 2026-11-13: one direction never holds a lock across the call. A fault drops its address-space lock, asks the file layer for the page, relocks and rechecks. The two calls and what each may hold and assume are to be written down first; for the larger model.", None, None),
         ("Feature", "Memory objects and the page cache",
          "Address spaces as objects and mappings.", "vm", None)],
        [("Proof", "Paging-structure pages as pages of the model",
          "Retires the one table made by the trusted mmu_kpte.", "vm", None)],
        [("Proof", "Region allocator: conservation",
          "Free and outstanding together are the whole area; needs the bad path made dead.", None, None)],
        [("Proof", "The slab allocator and the thread cache",
          "Emitted and proved under SC and x86-TSO. The slab with per-frame state is the kernel's, confirmed by the owner (2026-11-12): bad frees are caught and empty frames go back. Its simulator is under the mutation harness with every mutant caught, its lock section has a proved bound, and a boot exercise sees an emptied frame go back. One larger simulation proof is owed.", None, None)],
    ]),
    ("C", "Concurrency", "The cross-call's masked wait is live: xcall.c is emitted from the masked program since 2026-11-12, and a call returns within a proved bound.", [
        [("Proof", "A bound on the whole cross-call",
          "Decided and confirmed by the owner 2026-11-12. The masked program, its safety, its interrupt discipline and its x86-TSO theorems are proved; the bound is whole, and the emitted xcall.c is the masked program (2026-11-12, gate green). The first family stays as proof only: the masked program is proved by refinement onto it.", None, None)],
        [("Proof", "Reads of the CPU's block in thread context",
          "Two loads a migration can come between. Audited and mended 2026-11-12; the adaptive lock's generator is the last.", None, None)],
        [("Feature", "The lock order checked at run time",
          "Decided 2026-11-12: a debug option, on in all testing. The sleeping locks' check is on main and on by default (2026-11-12); the spinning locks' check followed the same night, per CPU. Neither has fired on the kernel as it stands. The second half is which also gives the assertion that a cross-call's initiator holds no core lock. The mixed case, a spinning lock taken under a sleeping one, was written on 2026-11-13 and stopped on a finding: it reports the scheduler's own lock taken at every preemption of a thread that holds a later layer's sleeping lock. Not a deadlock; the rule's text needs an exception, which is the owner's to word (see the open decision).", None, None)],
        [("Tool", "Mutation harness for the simulators",
          "Landed 2026-11-12. Which clauses of each simulator's check can fail, and which program changes none of them sees; more simulators are being put under it grain by grain.", None, None)],
    ]),
    ("P", "Threads and processes", "The wakers' discipline is a theorem. A clone race found by reading proc.c was real and is mended.", [
        [("Proof", "Process invariants: the tree",
          "The tree's six functions are emitted from the proved model (proc_tree.c, 2026-11-12). Exit's part and the group's fatal signal are emitted too. No small grain is left: two are for the larger model.", "proc", None),
         ("Proof", "sys.c and signal.c bookkeeping",
          "With the signal frame's placement check proved, not trusted.", None, None)],
        [("Proof", "Signal delivery and the frame handed back",
          "The frame check, the mask's writes, the take and now the sends are emitted (2026-11-12), with a sender's slot proved written only while its cell is clear. The fault's signal is emitted too. NT is kept at rt_sigreturn as Linux keeps it (the owner's answer) and the handler mask's operand is emitted. Each send met by one take as a theorem, and x86-TSO, are for the larger model.", "proc", None)],
        [("Proof", "The callouts and the tick's bookkeeping",
          "callout.c is emitted from the proved model (2026-11-12). tick.c is emitted too (2026-11-13). The lateness bound needs a ranking found, and the count of armings moves instruction numbers: both are for the larger model.", None, None)],
    ]),
    ("S", "System calls and user mode", "The bodies above the raw user copies are emitted, and the FPU switch is generated and proved a refinement (2026-11-11).", [
        [("Proof", "The two copy wrappers",
          "Both wrappers are emitted (2026-11-12). The interrupt dispatcher is emitted too. A copy out through the wrapper is joined to the dispatcher's sites (2026-11-12). Left: the join with copy-on-write's theorem, and the trap's path to the fix-up.", "disp", None)],
        [("Feature", "A real clock",
          "An epoch, and a source finer than the tick.", None, None),
         ("Feature", "FUTEX_WAIT on an absolute clock", "", None, None)],
        [("Proof", "FPU composed with the loop's switch",
          "Done 2026-11-12, under SC and x86-TSO. A thread's making and its end in the scheduler's real program: proved on 2026-11-14, with no assumption on the schedule. A thread is in one place at each moment: unborn, in the thread cache, in one CPU's hand, waiting, running as itself, or exited. A recycled thread is published blocked, on no list and run by no CPU; a waker's compare-and-swap on a waiting thread does not fail; an exiting thread never returns from the scheduler. The instance is fixed (up to 4 CPUs, 8 worker threads) and the wait is one stand-in word, not the real sleep queues. The floating-point state's invariant is proved of this program too (2026-11-14), with one clause weaker than planned: the fork's holds only outside the creator's window. All of it now holds under x86-TSO too (2026-11-14), with no assumption on the schedule: every lifetime theorem and all but one of the floating-point ones are proved of the drained view of every x86-TSO state. One finding, harmless: thread_exit's first read of the zombie list is the one place where an x86-TSO run of this program is not a sequentially consistent one, so the view is proved a state of a comparison program that differs at three instructions. The owner may rule on leaving that read as it is (recommended). Owed: the same for the smaller program thread_life.c is emitted from.", None, None),
         ("Feature", "Defer the FPU save to the switch",
          "Decided 2026-11-12: go. Takes the save off every system call. The simulator is done: the design held on every run, and every kernel read or write of a save area is listed. It fixed one detail, which the owner accepted on 2026-11-12: the forced save goes before the mark is cleared. Done 2026-11-12 by a larger-model session the owner authorised: proved under SC and x86-TSO, fpu.c and the switch's hook emitted with no proved instruction number of the loop moved, and a test that reads the registers back across a signal and a fork.", None, None),
         ("Feature", "XSAVE and the AVX state", "", None, None)],
    ]),
    ("F", "Files, terminal, devices", "The vnode count is one theorem, and the line discipline is emitted with each function its specification (2026-11-11).", [
        [("Proof", "vfs.c and calls.c",
          "The walk is proved to arrive where the path names, for the boot-time mount table. The mount table's link, getcwd's clamp, the boot image's child lookup and a directory's SEEK_CUR are emitted or proved. The call layer's shape is the owner's choice of 2026-11-13: each call rewritten as get, use, put and emitted. Twenty calls are emitted (2026-11-13), each with its result and its references proved balanced on its own runs: read, write, getdents64, lseek, fstat, ioctl, close, the dups, fcntl, stat, faccessat, readlinkat, getcwd, chdir, openat and pipe2. No put was missing in the hand-written C. The two helpers that resolve a path are emitted too. The differences from Linux found on the way are being made to match, each first shown as a failing differential test: faccessat's X_OK on a directory, openat's O_TRUNC, and lseek, getdents64, ioctl and fcntl on an O_PATH descriptor now match (2026-11-13), as do fcntl's order of checks, F_DUPFD's minimum, and the path helpers' four cases (2026-11-14). Two more are owed: one needs a file type the boot image cannot hold, the other needs the walk to a parent. Found and not fixed: the kernel reports a descriptor limit of 1024 while its table holds 128. readlinkat's empty path, which the path helpers' fix had moved away from Linux, matches again (2026-11-14). The tie of each call's balance to the descriptor table's count invariant is proved for fifteen calls (2026-11-14): read, write, getdents64, lseek, fstat, ioctl, close, dup, dup2, dup3, fcntl, openat and pipe2's three parts. For those, the count invariant covers a CPU inside the call, a file in use is proved live and never freed while named, and that a commit or a give-back names a slot its caller reserved is a theorem and no longer a contract. The table's test gained two operations for it, with no emitted byte changed. The same now holds of the program with the adaptive lock's real bodies, and under x86-TSO (2026-11-14). The table holds 1,024 descriptors (the owner's ruling, done 2026-11-15), as the kernel has always reported: its storage is three mapped frames, every theorem rebuilt unchanged, and eleven new test lines agree with Linux. That change put the tables in the same pool of 256 range records as the kernel stacks, where running out was a panic, and a user program could reach it by forking 285 processes and killing them. Mended the same day: the pool is sized from the thread cap (2,098 records) and a free is proved never to find it empty; the test stays as a regression. The price is a lock section seven times longer in the range allocator, now the largest term in the spinning-lock bound. select now sees descriptors to 1,024 as well (2026-11-15), sixteen new test lines agreeing with Linux. Left: poll still takes at most 64 descriptors in one call. Two faults found in pipe2 are mended (2026-11-14): descriptors are now reserved before they are installed, as Linux does it, so nothing is undone by number and a faulting copy-out leaves no descriptor. A reserved slot is proved empty, one CPU's, never handed out again and unseen by lookups, under the real lock and x86-TSO. openat and the dups still install in one step; nothing of theirs is wrong. The vnode side is joined the same way (2026-11-15): the path lookup's references are an operation of the vnode count's own program, and stat, faccessat, readlinkat, chdir and the vnode half of openat are tied to its invariant under SC and x86-TSO, with no emitted byte changed. For those, the count covers a CPU inside the call and a vnode in use is proved live, not NULL and the caller's one reference. getcwd joined them the same day, by a new lemma of the model library (a store to a word nothing reads can be dropped under x86-TSO), and the loop that prints a path is an operation of the vnode count's program too, so the count covers a CPU at every instruction of it. One theorem changed its statement for getcwd: the whole-state TSO form now agrees with an SC state everywhere but getcwd's own length word, of which nothing is claimed under TSO. Not done: the descriptor, vnode and context modules are joined pairwise, not as one program, so openat is proved once from each side with the other's steps taken as any answer. Owed: the walk to a parent directory, kept for the writable filesystem. The rest of the trusted VFS follows, costliest line first.", None, None)],
        [("Proof", "The pipe",
          "The lock, the lifetime, the wakeups and the x86-TSO form are proved, and a PIPE_BUF write matches Linux. pipe.c is emitted from Lean (2026-11-12). A write of up to PIPE_BUF now goes in whole, staged in a frame taken per write (the owner's choice, 2026-11-12), with the frame proved freed exactly once and a two-writer test against Linux; the lock section has a proved symbolic bound; the simulation over the lock's real bodies and the join with the sleep queue are for the larger model.", None, None)],
        [("Proof", "Line discipline: the lock, wakeups, interrupts",
          "The discipline is proved under its lock's real bodies and x86-TSO, with no lost wakeup; the input routine, the read loop and tty_write are emitted, and a reader is proved to reach its wait. Its simulator now runs under the mutation harness (2026-11-13): 712 of 1,405 mutants caught and every survivor read. The run found a gap: nothing states that the settings after TCSETS are the ones asked for, nor what a flush leaves, poll's result, or read's and write's return values. The tests against Linux exercise these; no proof pins them. Closed for TCSETS on 2026-11-13: the settings afterwards are proved to be exactly those asked for, the simulator checks it, and the harness now catches 804 mutants (601 survive). The other results are stated and proved too (2026-11-13): ioctl's dispatch, the flush, poll's, write's and read's results, and the signal after a byte; none was refuted. The harness now catches 936 mutants and 469 survive, none of them a real hole in those calls. Left: the read's path outside its take.", None, None)],
        [("Feature", "Symbolic links", "", None, None),
         ("Feature", "A writable filesystem",
          "In the MVP by the owner's word (2026-11-12). The walk to a parent directory stays in the VFS for create, remove and rename, and its proof is a grain.", None, None)],
        [("Feature", "Keyboard layouts", "US only today.", None, None),
         ("Feature", "Per-file wait lists for poll",
          "One shared channel wakes every poll today.", None, None)],
    ]),
]

# (title, recommended, [(row code, what waits)], [options], paragraph)
DECISIONS = [
    ("A writable in-kernel filesystem (a tmpfs) before FUSE's writing calls?",
     "DECIDED by the owner, 2026-11-16: yes, an in-kernel tmpfs before FUSE's writes. A survey that measures what the shell and Go programs need and cuts the work started at 15:15 UTC",
     [("F4", "survey in flight; FUSE's read-only operations are in flight beside it")],
     ["Yes: the writing calls (create, write, unlink, mkdir, rename, truncate) are the same calls whichever filesystem takes them. A tmpfs gives them a target with no daemon, comparable line for line against the reference kernel's writable root, and a /tmp that does not depend on a process staying alive. You put a writable filesystem in the first usable system on 2026-11-12.",
      "After FUSE writes, or never: a FUSE filesystem serves as /tmp, and every program's temporary files then depend on a daemon."],
     ""),
    ("Land the hardening for an exiting thread's stale address space?",
     "DECIDED by the owner, 2026-11-16: land it. The session that holds the change is rebasing it onto main and gating it",
     [("V1", "being landed, 2026-11-16 14:33 UTC")],
     ["What was found: no path exists today by which an exiting thread uses the space it dropped. What keeps it safe is an ordering in the code.",
      "What the change does: the thread's reference is cleared when it leaves its group, and a user copy by such a thread panics with a message. In a scratch build with a deliberate late copy, today's kernel dies with no message 4 runs of 4; with the change it gives the named panic 3 of 3.",
      "Cost: one test on the user-copy path."],
     ""),
    ("Bring the address-space switch and eviction inside the proved boundary?",
     "DECIDED by the owner, 2026-11-16: yes. A larger-model session started at 14:33 UTC; the emitted text replaces the hand-written C only together with its theorems",
     [("V1", "in flight. Freeing a page table when its last entry goes waits on the same file and follows it")],
     ["Yes: the switch, the eviction and its handler are emitted from Lean, the test program gains a second CPU and the eviction, and the destroy's precondition comes from the eviction's return, not from a caller's promise.",
      "Not now: the model of the protocol stays as the proof, checked against the C by reading."],
     ""),
    ("A program's first write to fresh memory is slow when it has many threads: change how untouched memory is mapped?",
     "DECIDED by the owner, 2026-11-16: yes. A larger-model session started at 14:33 UTC, proofs first",
     [("V1", "in flight")],
     ["What landed overnight: fresh anonymous memory is no longer filled eagerly. Every untouched page maps one shared zero frame read-only, and the first write gives the page its own frame. A Go program's 32 MB start is now cheap in frames.",
      "The cost found: a page a CPU could have read may be cached by it, so the first write must tell every CPU running that program, one cross-call a page. Alone on the machine the gate's Go programs take what they took. Beside two heavy host processes one took 11 s and 27 s where the eager kernel took about 4.5 s.",
      "The remedy: an untouched page gets an entry no CPU can cache, so the first touch needs no cross-call. That needs a theorem over the TLB model that such an entry is in no cache, and the kernel's own reads of user memory must be able to fault a page in, which the emitted copy-in does not do today.",
      "Leave it: correct as it stands, and a judge of a Go program is timed on a quiet machine."],
     "The same session's note on MADV_DONTNEED (done in two steps, visible to another thread between them) is being mended now; it needed no decision."),
    ("Priority lending: its proofs are nearly all in. Switch it on when the remaining three steps land, or sooner?",
     "DECIDED by the owner, 2026-11-16: switch it on as soon as possible, and run on the lending versions of the run queue as soon as testing supports it, before the proofs behind the interrupts-off bound are ported onto them. Until that port lands the bound is stated of the old enqueue and the documents say so",
     [("B1", "in flight: the bound to eight CPUs, the liveness bound (proved in a session's tree, being pushed), the simulation onto the emitted release, and the scheduler acting on a loan at once")],
     ["What is proved of the lending program today, on main: mutual exclusion, the lock order, that the walk reaches the owner, that a lent thread is queued at the level lent, the order of wakes, all under x86-TSO as well. In flight: the guarantee for threads that did not waive.",
      "Step 1, small: the theorems are of at most four CPUs and the kernel is built for eight. One numeral in the model; it rebuilds the family.",
      "Step 2: the simulation that ties the four proof families to the emitted release, so that they are theorems of the text the kernel runs. It rebuilds everything that imports the lock, so I will pick a quiet hour.",
      "Step 3, a larger-model session: the liveness bound (how long a blocked thread waits for its wake) for the lending lock. This is the one guarantee the proved lock has today that the lending lock would lack.",
      "Sooner: switch after steps 1 and 2. The wake bound is then stated of the model only, weaker than today, and the documents must say so.",
      "With the switch, the scheduler should act on a loan at once rather than at the next time slice; that changes emitted scheduler code and gets its own gate."],
     "I am starting steps 1 to 3 as proof-only work when the in-flight proof lands; none of them changes the kernel. Only the switch itself waits on you."),
    ("The last hypothesis on the interrupts-off bound needs a change to thread exit: go?",
     "DECIDED by the owner, 2026-11-16: yes. A larger-model session started at 14:33 UTC",
     [("B3", "in flight: the exchange push and nothing else of the exit path")],
     ["The batched drain reached the kernel on 2026-11-16: the longest interrupts-off stretch at four CPUs went from 260,915 to 6,924 in the model's units.",
      "What is left: thread exit pushes its record onto a list with a retry loop that other exits can make lose again and again. The remedy is the exchange push the wake list already uses, which always succeeds. About twenty-five proof modules follow the change.",
      "Not now: the bound keeps one stated hypothesis, that an exit does not lose that race more than a fixed number of times."],
     ""),
    ("Other programs on the network: keep the kernel API, socket(2) and all",
     "DECIDED by the owner, 2026-11-16: keep socket(2) and the rest as the kernel's API, over a socket layer that holds no protocol and forwards each operation to the daemon. The survey is in (doc/sock-survey.md). Your three answers: the underlay by explicit address and the overlay by default; AF_UNIX native in the kernel; policy entirely in the daemon. The C client library is set aside",
     [("S1", "in flight: the kernel half of the first cut (the device, the readiness word, socket and connect, judged with busybox wget) and AF_UNIX pairs with descriptor passing; the daemon half starts when the wire format is on main")],
     ["Survey now, build after: the library lets busybox and C programs open connections through the daemon over local sockets.",
      "Leave it: Go programs that link the stack in are the only network users for now."],
     "This was your choice of 2026-11-15 for the step after the daemon."),
    ("The address-space panic: keep the fix that landed before it was read?",
     "DECIDED by the owner, 2026-11-16: keep it, after reading the explanation",
     [("V1", "done: the switch of address space runs with interrupts masked. A test-only kernel with the window widened is in the boot test and fails 20 runs of 20 if the mask is taken off. Two sessions reached the same cause and the same two-line fix from opposite ends")],
     ["The fault: a CPU in the middle of switching address space could answer another CPU's request to leave a dying space as if it had already left. A guard caught it as a panic; one instruction earlier it would have written a freed record with no guard tripping.",
      "Why the proofs missed it: the model made a switch one atomic step and had no eviction in it; the claim that the set is empty when the eviction returns was a trusted line about hand-written C, and it was false.",
      "What is still trusted: the switch, the eviction and the handler are hand-written C; the new proof is of a model of them."],
     "The owner asked to be looped in before the fix landed; the message reached the session only after it had pushed. A message to a busy session waits until its turn ends, so holds now go in a session's brief."),
    ("The lock now lends priority, ahead of its proofs: keep it emitted, or go back to the proved lock until the proofs land?",
     "DECIDED by the owner, 2026-11-15: go back to the proved lock. Done the same evening: the turnstile's C is byte for byte what it was, and the lending program stays on main as a model",
     [("B1", "2026-11-16: every proof of the family but one is on main (the invariant layers, the view onto the proved lock, both sides of the walk, lock order, the cover, the wake order, x86-TSO, and that a lent thread is queued); the last, the guarantee for threads that did not waive, is in flight. Lending is still off in the kernel; switching it on is your call, an open item above")],
     ["Keep it emitted: lending is live, shown by a boot exercise and a simulator over 45 million steps. The turnstile's C is then printed from a 351-instruction program whose invariants are a simulator's checks, where it was printed from one whose invariants were theorems (mutual exclusion, the lock order, every blocked thread woken). Several larger-model sessions of proof are owed.",
      "Go back: one generator line and the boot exercise. Main again carries only proved text in the lock under every file, pipe and terminal operation; lending arrives when its proofs do."],
     "The coordinating session's brief allowed the partial landing without saying what it cost. One fault was found and worked round on the way (a loan lost through the fast-path release); the write-up is in PLAN at G8."),
    ("User-space networking with Nebula over raw frames: go, and five choices",
     "DECIDED by the owner, 2026-11-15: go, as recommended on all five choices. 2026-11-16: the kernel carries Ethernet frames only; there is no UDP or IP in the kernel and none is needed (the owner asked; this stands unless they say otherwise)",
     [("S1", "DONE to a first working node, 2026-11-16: a Nebula node runs on Punix as one Go program over the raw frame device, completes a handshake with a stock node on the host, and carries ping and TCP over the overlay, 100 of 100 echoes. The patch to Nebula is 127 lines. In flight: Go programs in the gate; writev as one frame; exec's size limit; the owed proofs for epoll and the virtqueue. Not there: DNS, DHCP, IPv6, and any way for other programs to use the network")],
     ["Measured: a Go hello-world does not start today (a 512 MB address reservation is refused; a 32 MB zero-filled array is over the exec limit). 28 system calls are absent across the probes, epoll and eventfd first.",
      "Nebula's embedded mode replaces the inside and the applications' sockets, not the outside, which is a kernel UDP socket; pointing it at a user-space stack is a patch of about 220 lines.",
      "The kernel side: PCI by ports, a virtio-net driver with an interrupt thread, a descriptor that reads and writes one frame. No protocol code in the kernel.",
      "How other programs reach the network: the daemon alone first; a small C client library over local sockets when busybox needs it; a kernel layer forwarding socket calls only if unmodified binaries must work."],
     "getrandom today is a simple generator seeded from the cycle counter, not fit for keys. Nebula refuses certificates with a 1970 clock; the epoch landed the same day."),
    ("Should threads keep a fixed cap of 1,024?",
     "DECIDED by the owner, 2026-11-15: boot-time configurable, after batching",
     [("B3", "started 2026-11-16 12:53 UTC, the hour the batched drain reached the kernel; its first step is to confirm that no interrupts-off bound still grows with the number of threads")],
     ["What the cap is: a count checked at creation, not a table. Thread records and stacks are already allocated on demand; before 2026-11-15 there was no cap at all.",
      "What still needs it after the first cut of batching: two interrupts-off loops run once per thread up to the cap, the scheduler's drain of its wake list and the timer list's walk. The rest of batching makes each do a fixed amount and leave the remainder, and then no interrupts-off bound mentions the cap.",
      "What needs some number even then: the range allocator's record pool and the slot arenas are sized from it (address space only, so the number can be large), and a sleep queue's requeue scans up to that many waiters with preemption off."],
     "The proofs name the cap as a symbol and none reads its value, so a boot-time value is a modest change once the two loops are batched."),
    ("Two masked loops the thread cap does not bound: how should each be made finite?",
     "DECIDED by the owner, 2026-11-15: both as recommended, with timer functions moved outside the timer lock; in flight as the first cut of batching",
     [("B3", "in flight (larger model). Before it: the bound is defined and its arithmetic proved (2026-11-15), with these two as named hypotheses; each is struck when its change lands. The bound is 16.3 million model steps on four CPUs, and 16.1 million of that is one structure: a timer's function runs masked under the timer lock and waits for the sleep-queue lock")],
     ["The timeout's kick of a sleeper. Today another CPU can requeue the sleeper between the kick's read and its lock, any number of times; a simulator showed two thousand rounds with four threads. (a) A requeue leaves or wakes a thread whose mark is set, so a kick goes round at most once: a change to the requeue and to what FUTEX_REQUEUE does to a waiter being timed out. Recommended. (b) The kick gives up after a fixed number of rounds and tries again at the next tick, so a timeout can be late by ticks. (c) Leave it and state the bound under a rule about requeues.",
      "Thread exit's push onto the zombie list. It retries for as long as other exits win, and because thread records are recycled the cap on threads does not limit how many can. The remedy is the kind of push the wake list already uses, an exchange that always succeeds. It was filed under batching; pulling it forward makes the bound true without an assumption. Recommended."],
     "The cap on threads (1,024, yours to change) landed and bounds three of the four masked loops: the scheduler's drain, the timer list's walk and the sleep queue's requeue. It does not bound two retry loops, and the session stopped on each as instructed. Until they are changed, the interrupts-off bound is stated with two named exceptions. The bound itself landed the same day: one definition, INTR_OFF_MAX, and a theorem that every chain of masked links costs at most that. It is arithmetic over the links' own bounds: each link is proved of its own program, read off trusted code, or owed, and that the links chain only in the listed ways is trusted, because no single program yet has a gate, a stub, a scheduler pass and a tail together. Its largest term is not the scheduler's drain. It is a timer's function, run masked under the timer lock, waiting for the sleep-queue lock while that is held across a requeue's scan or a blocking thread's whole pass. So the first cut of batching should be to run timer functions outside the timer lock."),
    ("The interrupts-off bound: cap what the masked loops run over, or batch them?",
     "DECIDED by the owner, 2026-11-15: cap for now, batching afterwards as a responsiveness improvement, since applications may include real time",
     [("B3", "in flight: the cap on threads and what it bounds (larger model), the stubs and the cross-call's masked stretches (two small sessions); the bound itself follows them; batching is recorded as its own row, not started")],
     ["Cap: a kernel-wide limit on threads, enforced at creation, and with it on armed timers and waiters. INTR_OFF_MAX is then a true expression, large and growing with the cap. The existing proofs carry it with their fixed sizes turned into the cap. Recommended first.",
      "Batch: each masked loop does a fixed amount and leaves the rest for the next pass. The bound then does not grow with the number of threads, which is what a real-time claim needs. Four proved programs change: the scheduler's drain of its wake list, the timer list's walk, the sleep queue's requeue and thread exit's push.",
      "Both, in that order."],
     "You asked for INTR_OFF_MAX, the longest the kernel runs with interrupts masked, to be bound by a theorem. A survey of every masked stretch (31 of them) found that no such bound is true of the kernel as it stands. Four loops run masked with no limit on their length: the scheduler drains every thread woken onto the CPU in one pass, the timer list is walked once per armed timer, the sleep queue's requeue runs over its counts, and thread exit retries a push for as long as other exits win. And nothing limits the number of threads or timers. So either the things the loops run over are capped, or the loops are cut into batches. The survey also found the statement needs a scope: boot runs masked for a timer-calibration period and a panic never unmasks, so the bound is from the first unmask after boot, with panic and halt excepted; and twelve of the stretches are trusted assembly or C with no model, so their part is an axiom line, not a theorem."),
    ("Priority lending: close the walk's gap between two locks?",
     "DECIDED by the owner, 2026-11-15: the enrolment count",
     [("B1", "done 2026-11-15: the count is in the walk's program and its five invariants and six theorems are proved of it under SC and x86-TSO. The row's theorem is whole (2026-11-15): with no chain lock held on a lock and no releaser clearing, sleepers mean the turnstile lends and the owner covers them. That no sleeper is queued better than warranted turned out false even with the count, by a second path the proof found and no random run reaches; it is proved of every thread that path has not touched, and the owner is asked whether to close the path. Nothing emitted carries the walk yet")],
     ["Leave it. The lending guarantee is then stated with three exception windows. Measured on 2026-11-14: with the window held open on purpose, a thread was 7 times in 800 runs queued at a better level than anything warranted, for a median of about 320 simulator steps, until a release at that lock.",
      "Close it: the walker holds the first lock's chain until it holds the second's. In the same runs this showed no such excess. A walker then holds three chain locks at its second hop, and the five invariants are proved again at new instruction numbers.",
      "Re-check more: the walker also compares a per-thread enrolment count read before the gap, and stops if the thread has enrolled afresh. One word a thread and nine instructions appended, no third lock, no existing instruction renumbered. In the same runs: no excess, and no other check failed (24 million states for the hop's clause). Recommended."],
     "When a lending walk passes a priority from one lock to the next, it lets go of the first lock's chain before it has taken the second's. For that stretch the guarantee that an owner is queued at least as well as what it is lent does not hold, and the proof that landed today says so as an exception. The session that proved it wrote the question in the plan and changed nothing. The lock order allows holding both chains, so closing the gap is possible; the cost is one more spinning lock held during the hop and a second proof of the whole family. The owner asked on 2026-11-14 whether anything can change in the gap that lending did not intend. Two simulator experiments answered: yes, rarely. If the thread lent to wakes, gives the first lock up and sleeps again on the same second lock while the walker is between the two chains, the walker's re-check passes and it raises that thread on a loan that no longer stands. In the kernel the gap is about eight instructions with preemption off, so it needs an interrupt or a descheduled virtual CPU to open; the excess ends at the next release of that lock."),
    ("Lock order: do the scheduler's own locks count against a thread that is preempted or blocks?",
     "DECIDED by the owner, 2026-11-15: the scheduler's spin locks are honorary leaf locks everywhere",
     [("C3", "done 2026-11-15: the rule is in the lock order in the owner's words, the mixed check exempts only the scheduler's classes, and boot is silent")],
     ["Exempt the scheduler's spinning locks (run queue, sleep queue, turnstile chains) from the layer rule against sleeping locks: they are taken under any sleeping lock, by a preemption, a block or a wake. Recommended.",
      "Keep the rule as written and move or restrict the locks that break it: the terminal's and the boot exercise's sleeping locks could then not be held where a thread can be preempted.",
      "Exempt only the preemption path, by call site."],
     "The lock-order file lists layers and says a thread holding a lock in one layer takes locks only in later layers. It lists the scheduler before devices and arch. A thread that holds a sleeping lock of the terminal or of the boot exercise and is preempted by the tick enters the scheduler, which takes the run queue's spinning lock: by the rule's text that is out of order, and the new check reports it on every boot. It is not a deadlock: a holder of a spinning lock never takes a sleeping lock, which the earlier check enforces, so no cycle can pass through the scheduler's locks. The same happens when a thread holding one sleeping lock blocks on another. The rule's text is what is wrong, and the choice is how to say the exception."),
    ("The VFS call layer: how should files/calls.c be brought under proof?",
     "DECIDED by the owner, 2026-11-13: rewrite each call into the get, use, put shapes the proofs already cover, one call family a grain",
     [("F1", "twenty calls and the path helpers are emitted; the match-Linux fixes are in flight")],
     ["Rewrite calls.c so each call is one of the shapes already in the descriptor and vnode proofs (get, use, put), through emitted wrappers. One call family per small grain, starting with read, write and getdents64. Recommended by the row.",
      "Model each call as an operation of those proofs' test programs. Precise, but a rebuild of hours per call family."],
     "The system calls that touch files (read, write, lseek, getdents64, and the rest) are implemented in one hand-written file of glue: look up the descriptor, take a reference on the open file, call the proved piece that does the work, drop the reference, return the errno. The pieces underneath are proved and emitted, including the reference counts. The glue is not, and a wrong line in it is a wrong errno or a reference that is never dropped, which the count theorems cannot see because the glue is outside their programs. The session that proved the pieces left the choice of how to cover the glue to the owner."),
    ("Pipe: where does a PIPE_BUF write get staged?",
     "DECIDED by the owner, 2026-11-12: none of the three as put. A frame is taken for one write and given back at its end",
     [("F2", "done the same day: the staged write, its simulator, the two-writer test against Linux, and the theorem that the frame is freed exactly once")],
     ["A 4 KiB staging frame per thread, kept with the thread as its exec buffer and FPU area are. Costs a frame per thread. Recommended by the session.",
      "A frame taken and freed on each write to a pipe. No memory per thread, but a write can then fail for want of memory where Linux's does not, or fall back to small chunks and lose atomicity.",
      "4 KiB on the 16 KiB kernel stack, on a path that sleeps."],
     "POSIX and Linux promise that a write of up to PIPE_BUF (4096) bytes to a pipe is not interleaved with another writer's. The pipe itself now takes a whole write under one hold of its lock. But the file layer above it copies from user memory 256 bytes at a time into a small per-thread buffer, so a 4096-byte write still arrives as sixteen pieces. To hand the pipe one piece, the bytes must first be copied from user memory into kernel memory somewhere, because the copy can fault and sleep and the pipe's lock cannot be held across that. The question was only where that 4 KiB lives. The existing per-thread buffer is one frame and full. The owner's answer: take a frame when a write of more than 256 bytes to a pipe begins and free it when the write ends, so a thread holds one only while it is inside such a write. The lock order allows it: a pipe takes no file-position lock, the copy from user memory comes before the pipe's lock, the frame allocator's lock is a leaf below the file layer and never waits, and an interrupted write unwinds through the path that frees. The cost is two short frame-lock sections per large write, and an ENOMEM return if no frame is free."),
    ("rt_sigreturn and the NT flag: leave the difference or match Linux?",
     "DECIDED by the owner, 2026-11-12: match Linux",
     [("P2", "done 2026-11-12: NT is kept across a call as Linux keeps it, the proofs regenerated, the difference taken off the ABI list")],
     ["Match: keep NT from the calling frame at rt_sigreturn, as Linux does. One line in the emitted restore, its proofs regenerate by a pattern, and the difference comes off the ABI list.",
      "Leave it: no program reads NT. Recommended by the signals session."],
     "NT is the nested-task bit of RFLAGS, a relic of hardware task switching that user code can set but nothing uses. When a signal handler returns, rt_sigreturn restores the flags from the frame on the user stack; Linux lets that frame change most flags but keeps NT as it was in the calling context, and this kernel restores it from the frame. The difference is recorded in the ABI notes and a test line covers it. It cannot matter to a real program; the only question is whether the differential record should have one fewer exception."),
    ("Slab: confirm that it tracks each frame",
     "DECIDED by the owner, 2026-11-12: confirmed, the slab tracks each frame",
     [("V5", "no longer waiting: the slab's small grains are running; one larger simulation proof is owed")],
     ["Confirm the per-frame slab (landed, b7e23f1).",
      "Overrule: revert to the first slab, one free list per size class and nothing per frame."],
     "The first emitted slab kept a free list per size class and no record per frame, so it could not tell a double free or a pointer into the middle of an object from a good free, and it never gave a frame back to the frame allocator. In your absence the coordinating session ruled that it gain a count and a free list per frame in a side table: bad frees are caught, and an empty frame goes back once. That slab is now the one the kernel runs, proved under SC and x86-TSO. kmalloc and kfree are unchanged for callers. It costs a side table and about half the first proof redone."),
    ("Cross-call: a flood of IPIs can starve a waiting CPU",
     "RATIFIED by the owner, 2026-11-12, and confirmed the same day: mask interrupts from request to ack",
     [("C1", "done: the emitted code is the masked program. One follow-on is yours: the first program stays as the abstract one the new one refines; deleting it means re-proving the new one directly")],
     ["Mask interrupts from lifting a request to acknowledging it. Chosen. The cost as first put, one handler's run with interrupts off at thread level, was corrected by the session that analysed it: the wait takes the whole chain off its mailbox, so the masked stretch is up to one handler's run per other initiator. The bound is being proved against that figure.",
      "Change nothing and assume no interrupt storm; the bound is then stated under that assumption.",
      "State the bound only for targets that are not themselves waiting in a cross-call."],
     "A cross-call is this kernel's smp_call_function: a CPU queues a request on each target's per-CPU mailbox, sends an IPI, and spins until every target has acknowledged. While it spins it also drains its own mailbox from thread level, so that two CPUs calling each other cannot deadlock. The hole is in that drain. The spinning CPU can lift a third CPU's request off its mailbox onto a private list and then take an interrupt before it runs it. If other CPUs keep sending it cross-calls, its interrupt handler keeps running, the interrupted code never executes its next instruction, and the lifted request is never acknowledged. Nothing is corrupted, and in practice a sender's loop is far slower than one instruction, but x86 does not promise that an instruction runs between two interrupts, so no bound on a cross-call (and so none on a TLB shootdown) can be proved as the code stands. It was reproduced on the simulator: 200 calls answered while one request sat held."),
    ("Priority lending: sleepers left behind when a lock is released",
     "DECIDED by the owner, 2026-11-12, and confirmed to a second session with both caveats put (the window before the woken thread takes the lock, and a loan that briefly outlives its sleeper): wake one, and the releaser lends the best waiting level to the thread it wakes",
     [("B1", "no longer waiting: the turnstile's block gains one call (a renumbering grain), and the walk's first family can be deleted"), ("B2", "its last grain now waits only on the turnstile's step theorem")],
     ["Keep wake-one. The releaser, under the queue's lock it already holds, hands the best remaining waiting priority to the thread it wakes. Recommended by the session that owns the lock: the lock's word protocol and its proofs stand, and the bounds gain a constant.",
      "Wake every waiter on release, as Solaris's adaptive mutex does. Simple to state, but the release then holds the queue's spinlock for a time that grows with the number of waiters, against the rule that a spinlock tenure is a constant; the lock's five proof modules are redone and its bounds restated.",
      "Keep wake-one and make every taker of a lock with sleepers inherit from them. That needs the waiters flag moved into the owner word, as Solaris's waiters bit, and every theorem about the owner word proved again. The dearest."],
     "The sleeping lock here is an adaptive mutex with a turnstile: a thread that cannot get the lock spins while the owner is on a CPU and otherwise sleeps on the lock's queue, lending its priority to the owner so a low-priority owner cannot hold up a high-priority waiter. Release wakes one sleeper. The hole: the sleepers left on the queue had lent their priority to the owner that just released. The next owner, whether the thread just woken or another that grabs the free lock first, has been lent nothing for them, and stays unboosted until some new thread blocks and walks the chain. A high-priority sleeper can sit behind a low-priority owner in that gap. Under the recommended choice one window remains: if a third thread grabs the lock before the woken one does, the sleepers are behind an unboosted owner until the woken thread fails, blocks again and lends; during that window the woken thread itself runs at the lent priority, so the window is as long as its own short path. The guarantee's wording changes to say so. Since it was first costed, the session proving the walk has found that this choice needs three further rules in the blocker and the walk; they are written, marked provisional, in PLAN.md and in the header of concurrency/lend_walk2.lean. With them its simulator holds, including the case where a loan briefly outlives the sleeper it was made for, which is an over-boost and not a missed one."),
    ("Fairness: the written promise is false",
     "DECIDED by the owner, 2026-11-12: restrict it to threads that use their slices",
     [("B3", "a grain is written for the theorem and the reworded guarantee; it follows lending, since a lent level changes who a thread's peers are")],
     ["Restrict the promise to threads that run their slice out, and prove that as its own job after priority lending lands. Recommended, with the proved per-round bound as the text until then.",
      "Replace the promise for good with the per-round bound that is proved today.",
      "Leave it as an unproved aim."],
     "The design document promises that among runnable threads of equal priority, none falls more than one time slice behind its fair share of the CPU. As written that is false of plain round-robin: a thread that yields the moment it is scheduled, every time, stays runnable, gets almost no CPU, and its deficit grows without limit, by its own choice. What is proved today is weaker and true: a thread with p peers ahead of it in its queue is run within p + 2 rounds, for as long as nothing of better priority arrives. Proving the share statement needs two things the scheduler's model lacks: a lower bound on the tick (a slice lasts at least so long, not only at most) and a ledger of the CPU time each thread was actually given."),
    ("Defer the FPU save to the context switch",
     "DECIDED by the owner, 2026-11-12: go, with the forced save placed as the simulator grain put it (before the mark is cleared)",
     [("S3", "done: proved, emitted and tested the same day")],
     ["Yes: keep the registers live across a system call and save only when the thread is switched out. Recommended by the session that proved the present code.",
      "No: keep the save on every kernel entry."],
     "Today the kernel saves the user FPU and SSE registers (FXSAVE) on every entry from user mode and restores them lazily on the way out: the restore is skipped when this CPU still holds this thread's registers. That is proved. The proposal is to skip the save as well: leave the registers live in the CPU across a system call and save them only when the thread is really switched out, as Linux does. It takes FXSAVE off the system-call path. It needs a hook in the context switch, and a rule that any kernel code reading a thread's saved area (signal delivery, clone) forces the save first. The older CR0.TS trick (trap on first FPU use) is not proposed: it leaves another thread's registers in the CPU while user code runs, which is the LazyFP leak."),
    ("Hardware facts taken on trust, cited from memory",
     "DECIDED by the owner, 2026-11-12: all six lines answered; the two bounds stay symbolic constants with no number",
     [("M1", "no longer waiting"), ("M2", "no longer waiting"), ("V1", "no longer waiting"), ("P3", "no longer waiting")],
     ["(a) A hardware page walk never reads another CPU's store buffer. CONFIRMED by the owner, 2026-11-12: the walker does not fetch out of store buffers.",
      "(b) A page walk does not see its own CPU's still-buffered stores either. The owner believes this is so, and notes that software can hardly observe the difference: INVLPG and a write of CR3 are both write fences, so every invalidation drains the buffer first. Recorded as the owner's belief, not as checked.",
      "(c) When the walker sets Accessed or Dirty it does so by a locked update of an entry it saw present, so it cannot resurrect an entry the kernel has just cleared (volume 3, section 4.8). CONFIRMED by the owner, 2026-11-12: the accessed and dirty bits behave as this expects.",
      "(d) With CR0.WP set, a ring-0 write to a read-only user page faults. Copy-on-write relies on it for the kernel's own copies into user memory. CONFIRMED by the owner, 2026-11-12: ring 0 still obeys read-only.",
      "(e) The local APIC timer's interrupt is delivered within a bound of being raised while unmasked. ANSWERED by the owner, 2026-11-12: delivery is timely up to a limit that depends on the processor model. The limit is the symbolic constant TIMER_SLOP.",
      "(f) A store a CPU has buffered reaches memory within a bound, named Fq. ANSWERED by the owner, 2026-11-12: the buffer is drained eventually. Fq stays a symbolic constant; the bounded theorems assume it is finite, which is a little more than eventually, and the invariants file says so."],
     "The proofs are about a model of the machine. A short list of statements about what the processor itself does is taken on trust and kept in one file (arch/x86_64/INVARIANTS.md), each meant to be checked by a person against the manual. Sessions added the lines here today and marked them new and unchecked, because they had no access to the SDM and cited it from memory. Line (c) carries real weight: the theorem that an unmapped page stays unmapped while other CPUs' page walks race with the unmap rests on it. One good outcome the other way: an older unchecked line, that taking an interrupt drains the store buffer, was retired today because the proof turned out not to need it."),
    ("Copy-on-write: three choices made in the first landing",
     "DECIDED by the owner, 2026-11-13: accepted as landed",
     [("V1", "no longer waiting; the mark moves to a mapping record when memory objects exist")],
     ["A kernel-mode write fault on a shared page is answered by the copy routine retrying, not by the fault handler resuming the write.",
      "The copy-on-write mark is a software bit in the page-table entry, because there are no mapping records yet.",
      "A copy out to user memory retries at most four times."],
     "Fork no longer copies the address space; parent and child share frames read-only with a proved share count, and the first write to a page copies it. Three details of how it landed were the owner's to accept, as reported by the session that wrote it, and the owner has accepted them. When the kernel itself writes to a user page that is still shared, for instance copy_to_user into a freshly forked page, the fault handler does not fix the page and resume the faulting instruction as Linux does; it returns to the copy routine's fix-up, which breaks the share and tries again, up to four times. And the mark that says a page is copy-on-write lives in a spare bit of the page-table entry, since this kernel has no per-mapping records (VMAs) to hold it; that will move when memory objects exist."),
    ("File pages: who may call whom, the VM or the filesystem",
     "DECIDED by the owner, 2026-11-13: split the pager interface so one direction never holds a lock across the call. With files ranked above vm, that direction is vm into files: a fault drops its address-space lock, asks for the page, relocks and rechecks",
     [("V2", "unblocked: the interface as a design paragraph, then memory objects and the page cache, both for the larger model; with them file mmap, SIGBUS past end of file, and copy-on-write's mark moved to a mapping record")],
     ["Split the pager interface so that one direction never holds a lock across the call (the plan's stated intent).",
      "Some other layering."],
     "File-backed memory makes the filesystem and the VM call each other: a page fault calls into the filesystem to read the page in, and a write or a truncate calls into the VM to find or drop cached pages. If each side holds its own lock while it calls the other, that is a lock-order inversion, the old mmap-lock against inode-lock problem. This is the one decision the plan document itself marks open. Until it is made there are no memory objects, no page cache and no mmap of a file; copy-on-write keeps its mark in the page-table entry for want of a mapping record; and the program loader cannot give a page that lies wholly past the end of the file the SIGBUS Linux gives it."),
    ("Check the lock order at run time?",
     "DECIDED by the owner, 2026-11-12: yes, as a debug option that can be turned off, left on in all testing",
     [("B1", "the lending walk assumes the order; the check for sleeping locks is on and silent on every tested path"), ("C3", "done: the check for spinning locks, with the assertion that a cross-call's initiator holds none")],
     ["Add a small lockdep: each thread keeps the ranks it holds and asserts on taking a lock out of order.",
      "Rely on the rank table and review, as now."],
     "Priority lending follows a chain: a thread sleeps on a lock whose owner sleeps on another lock, and so on, raising each owner's priority as it goes. The walk terminates and cannot deadlock only if sleeping locks are always taken in rank order, so that a thread asleep on one lock holds only lower-ranked ones. That order is a table in a header and a registry file. Nothing checks it when the kernel runs. The proof of the walk will state it as an assumption; a wrong nesting somewhere in trusted code would make the assumption false without anything noticing."),
    ("A writable filesystem: is it in the MVP?",
     "DECIDED by the owner, 2026-11-12: yes, a writable filesystem is in the MVP",
     [("F1", "the proof of the walk to a parent directory, now owed"), ("F4", "the writable filesystem itself")],
     ["Keep the parent-directory walk and prove it. Chosen.",
      "Delete it as dead code until something calls it."],
     "The path-walk proof says a lookup arrives at the file its path names. One function in the VFS, the walk that stops at the parent directory and hands back the last name (what create, unlink and rename use; Linux's filename_parentat), has no caller today because the only filesystem is the read-only boot image. The proof excluded it by a hypothesis, and the session asked whether to delete the function or prove it. The answer settles more than the function: a filesystem you can write to is part of the first deliverable, so the function stays and its proof is owed, with differential tests against Linux once a call uses it."),
    ("TCP/IP and filesystems in user processes?",
     "DECIDED by the owner, 2026-11-15 and 16: yes to both. The network is one user-space daemon over raw frames, built to a first working Nebula node. Filesystems in user space come through FUSE",
     [("S1", "networking: see the networking decision above"), ("F4", "FUSE: a survey is in flight, measured on the reference kernel as networking's was; its grains follow on its recommendations, smallest first: a read-only mount served by a Go program, then writes, then directory changes")],
     ["What FUSE needs that the kernel lacks today: a mount call (the mount table is fixed at boot and proved of that), filesystem operations that sleep on a user-space answer, and every writing call (create, write, unlink, rename).",
      "A question the survey will bring back: whether an in-kernel writable filesystem is still wanted once FUSE can provide one."],
     "You asked on 2026-11-12 whether the trusted base could be kept small by moving the network stack and disk filesystems out of the kernel. Both are now the plan."),
]

# (title, paragraph): calls made while the owner was away
CALLS = [
    ("The levelled turnstile's invariant keeps gaining clauses",
     "The turnstile is the queue a thread sleeps on when a lock is held. Its proof is one invariant kept by each of about 125 instructions, proved a few instructions per session. Four times a session reached an instruction the invariant as written was too weak for, named exactly the clause it lacked, and showed the simulator already keeps that clause in every state it reaches. Each time a follow-on session was authorised to add exactly those clauses (eight in all) and re-prove the instructions already done. The step theorem over the finished invariant is proved. The program is unchanged; the invariant only says more. The alternative was to hold the row for a larger-model session to rework the invariant in one sitting."),
    ("Run queues became doubly linked",
     "Priority lending must move a runnable thread to a better priority level when a sleeper lends to it. The per-CPU run queue's level lists were singly linked, so unlinking from the middle meant walking the list under a spinlock, which has no constant bound. The lists now have back links and each thread two membership words. It is proved, under SC and x86-TSO, and the emitted run queue is being switched to it. The alternatives were an unbounded walk under the lock, or leaving the thread where it was, which does not help a preempted lock holder."),
    ("The clone fix holds the process lock across thread creation",
     "clone made the new thread runnable before adding it to its thread group, so a child that exited at once was listed after it was dead, and a later group kill could write a recycled thread record. The mend makes and lists the thread in one hold of the process-table lock. That lengthens the hold by a thread's creation. Splitting creation from make-runnable would be shorter but reaches into the scheduler."),
    ("The program loader differs from Linux in two places",
     "The loader is now emitted from a proved model and agrees with Linux on 33 malformed ELF images. Two differences are deliberate: a segment that is both writable and executable is refused, and zero-fill pages take their segment's permission. A third is a stopgap: a page wholly past the end of the file gets zeroes where Linux gives SIGBUS."),
    ("Path lookup is proved for the boot-time mount table only",
     "There is no mount system call, so the proof that a path walk arrives at the file the path names assumes the mount table is the one built at boot, with no mount stacked on another. A mount call, when it comes, has to re-establish that or the theorem has to grow."),
    ("The slab allocator will track each frame",
     "The slab as first emitted keeps one free list per size class and nothing per frame, so it cannot tell a double free or a pointer into the middle of an object from a good free, and it never gives a frame back. It gains a count and a free list per frame in a side table of its own: bad frees are caught, and an empty frame returns to the frame allocator once. kmalloc and kfree are unchanged for callers. About half its proof is redone. The owner confirmed it on 2026-11-12."),
    ("A pipe write of up to PIPE_BUF bytes becomes atomic",
     "The file layer hands a pipe 256 bytes at a time, each under its own hold of the pipe's lock, so a 4096-byte write is sixteen calls and another writer's data can land between them. Linux promises that writes of up to 4096 bytes are not interleaved. The file layer will pass a pipe one chunk of up to that size through a staging buffer, with a two-writer test against Linux. A writer lock held across the whole write was rejected: it would be held across a copy from user memory, which can fault and sleep."),
    ("A blocked terminal read keeps the VMIN and VTIME it started with",
     "If another thread changes the terminal's settings while a read is blocked, Linux's read goes on using the VMIN and VTIME it took when the call began. This kernel answered by whatever settings were in force each time it looked. It now does as Linux does. No test against Linux reaches the case, since it takes a second thread changing settings under a blocked read, and the ABI notes say so. The session's own recommendation was to keep the old rule."),
    ("An interrupt-thread wake fault is being mended in the timer hand-off code",
     "A session reading the terminal's interrupt path against the proofs found a case the hand-off protocol between an interrupt stub and its thread did not cover. The session that owns that code confirmed it on a simulator that explores every state, mended it the way the finder recommended, and re-proved the protocol for a handler that may block. Reachable on a real boot only by timing; not reproduced. The write-up is in PLAN's proof backlog under the terminal's row."),
    ("Sessions push after a lighter check than the full gate",
     "With fifteen sessions landing, re-proving everything after every rebase meant nobody could push. Now each session runs the whole gate once on its own work; after rebasing it rebuilds only its own proofs, and re-runs the boot and Linux-comparison tests only when both sides changed C. One machine re-runs the whole gate on main after every landing and has been green throughout, with two test flakes found and mended."),
]

FLYING = {"C4", "B1", "B3", "S1", "F4", "F1", "P3", "V1"}
e = html.escape
# directory, emitted files, emitted lines, trusted lines, Lean lines, largest trusted, what retires them
import subprocess, collections, os
_desc = {
    "arch": ("arch/x86_64", "start.c (the boot exercise), mmu.c, user.c, entry.S", "Hardware facts stay axioms. V3 retires mmu_kpte's table."),
    "concurrency": ("concurrency", "headers, the lock and cross-call primitives, xcall_handlers.c, lockorder.c (the run-time order check)", "Emitted but for primitives and the handlers."),
    "threads": ("threads", "thread_alloc.c (the cache); exit and the reaper are emitted", "V5 (the thread cache)"),
    "scheduler": ("scheduler", "sched.c (glue around the loop), pollwait.c", "No row yet for sched.c."),
    "time": ("time", "callout_glue.c and headers; callout.c and tick.c are emitted", "P3 (the callouts)"),
    "memory_management": ("memory_management", "boot_map.c, the tables, headers; the slab and the boot allocator are emitted", "V5 (the slab)"),
    "vm": ("vm", "space.c, kstack.c; the region allocator is emitted", "V1 to V3"),
    "syscall": ("syscall", "syscall.h, dispatch_prims.h", "S1"),
    "files": ("files", "vfs.c (the path's text, the mount table), calls.c, initramfs.c, consdev.c; pipe.c is emitted", "F1 and F2"),
    "proc": ("proc", "proc.c, sys.c, exec.c, signal.c", "P1 and P2"),
    "devices": ("devices", "tty.c, printk.c; tty_write and console_write are emitted", "F3 (the line discipline)"),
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
done_decs = []
old_decs = []
import re
for title, rec, rows_, opts, para in DECISIONS:
    holds = "".join(f'<li><a href="#row-{e(c)}">{e(c)}</a> {e(w)}</li>' for c, w in rows_)
    optl = "".join(f"<li>{e(o)}</li>" for o in opts)
    decs.append(
        f'<details class="dec"><summary><span class="dtitle">{e(title)}</span>'
        f'<span class="drec"><b>{"Answer:" if rec.startswith(("DECIDED", "RATIFIED")) else "Suggested:"}</b> {e(rec)}</span>'
        f'<ul class="dholds" aria-label="Rows that wait on this">{holds}</ul>'
        f'<span class="dmore">Explain</span></summary>'
        f'<div class="dbody"><p>{e(para)}</p><ul class="dopts">{optl}</ul></div></details>')
    if rec.startswith(("DECIDED", "RATIFIED")):
        (done_decs if re.search(r"2026-11-1[56]", rec) else old_decs).append(decs.pop())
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
        for j, (kind, title, detail, hz, waits) in enumerate(r):
            cls = "card"
            if waits:
                cls += " waits"
            elif j == 0:
                cls += " ready"
            tags = [f'<span class="kind k-{kind.lower()}">{e(kind)}</span>']
            if hz:
                tags.append(f'<span class="hz hz-{hz}">{e(HZ[hz])}</span>')
            if waits:
                tags.append(f'<span class="after">after {e(waits)}</span>')
            elif j == 0 and f"{code}{i}" in FLYING:
                tags.append('<span class="fly">in flight</span>')
            elif j == 0:
                tags.append('<span class="start">can start</span>')
            d = f'<p>{e(detail)}</p>' if detail else ''
            out.append(f'<li class="{cls}"><h4>{e(title)}</h4>{d}<div class="tags">{"".join(tags)}</div></li>')
        out.append('</ol></div>')
    out.append('</div></section>')
    lanes.append('\n'.join(out))

hzlegend = ''.join(
    f'<li><span class="hz hz-{k}">{e(v)}</span><span class="who">{", ".join(sorted(groups[k]))}</span></li>'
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
  --hz-loop: #b3261e; --hz-vm: #6f3aa8; --hz-proc: #0b6e66; --hz-disp: #8a5a00;
  --display: "Space Grotesk", "Inter", system-ui, sans-serif;
  --body: "Inter", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "JetBrains Mono", ui-monospace, "SFMono-Regular", Menlo, monospace;
}}
@media (prefers-color-scheme: dark) {{ :root:not([data-theme="light"]) {{
  --board: #11151a; --panel: #161b21; --card: #1b2129; --ink: #e5eaf0; --muted: #98a4b2;
  --line: #2c3540; --dot: #232b34;
  --done: #63d39c; --done-bg: #15301f; --part: #f0b662; --part-bg: #38290f;
  --ready: #84b2ff; --ready-bg: #14273f; --wait: #98a4b2; --wait-bg: #20272f;
  --hz-loop: #ff8f86; --hz-vm: #c8a2f2; --hz-proc: #5fd5c8; --hz-disp: #e6b84a;
  color-scheme: dark }} }}
:root[data-theme="dark"] {{
  --board: #11151a; --panel: #161b21; --card: #1b2129; --ink: #e5eaf0; --muted: #98a4b2;
  --line: #2c3540; --dot: #232b34;
  --done: #63d39c; --done-bg: #15301f; --part: #f0b662; --part-bg: #38290f;
  --ready: #84b2ff; --ready-bg: #14273f; --wait: #98a4b2; --wait-bg: #20272f;
  --hz-loop: #ff8f86; --hz-vm: #c8a2f2; --hz-proc: #5fd5c8; --hz-disp: #e6b84a;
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
.hz-loop {{ color: var(--hz-loop) }} .hz-vm {{ color: var(--hz-vm) }}
.hz-proc {{ color: var(--hz-proc) }} .hz-disp {{ color: var(--hz-disp) }}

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
  <p class="lede">A formally verified kernel that runs Linux binaries: Lean proofs emit the C. The road to a shell is built. What is left is mostly proof work behind code that already runs, and most of it can go in parallel.</p>
  <p class="asof">handoff: main, 2026-11-17. The rows and decisions below the handoff are as of 2026-11-16 15:20 UTC.</p>
  <div class="stats">
    <div class="stat"><b>{len(ROAD)}</b><span>items built, 2 with open parts</span></div>
    <div class="stat"><b>{rows_total}</b><span>open rows, {cards_total} pieces of work</span></div>
    <div class="stat"><b>{side}</b><span>rows can run at once</span></div>
    <div class="stat"><b>{turns}</b><span>must wait a turn on a shared module</span></div>
    <div class="stat"><b>{round(100 * t_emit / (t_emit + t_trust))}%</b><span>of kernel C lines are emitted from proofs</span></div>
  </div>
</header>

<section aria-labelledby="h-handoff">
  <div class="sechead"><h2 id="h-handoff">Handoff</h2>
    <p>Where things stand, from PLAN.md's HANDOFF section. This is the current part of the page.</p></div>
  <pre class="handoff">{html.escape(HANDOFF)}</pre>
</section>

<section class="decide" aria-labelledby="h-decide">
  <div class="sechead"><h2 id="h-decide">Waiting on the owner (as of 16 November)</h2>
    <p>{len(decs)} decision{"" if len(decs) == 1 else "s"} still open, each with the rows that wait on it. Open one for the problem in plain kernel terms and the choices.</p></div>
  <div class="declist">
{chr(10).join(decs)}
  </div>
  <h3>Answered by you on 15 and 16 November</h3>
  <div class="declist">
{chr(10).join(done_decs)}
  </div>
  <details class="archive"><summary>Archive: {len(old_decs)} earlier answers and {len(calls)} calls made while you were away (12 to 14 November)</summary>
  <div class="declist">
{chr(10).join(old_decs)}
{chr(10).join(calls)}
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
    <span><span class="sw part"></span>built, with open parts: item 9 feeds the virtual-memory lane, item 12 the system-call lane</span></div>
</section>

<section aria-labelledby="h-open">
  <div class="sechead"><h2 id="h-open">Open work</h2>
    <p>Seven lanes, {rows_total} rows. Three waves of parallel sessions landed rows on 2026-11-11 and 12; what each left owed is below. Nothing here blocks the kernel from running; it is what the plan still owes.</p></div>

  <div class="read">
    <div><h4>Rows run side by side</h4>
      <p>A row is one worker's queue. Read it left to right: each piece needs the one before it. Any two rows can run at the same time unless they carry the same module tag.</p></div>
    <div><h4>The first piece of a row can start</h4>
      <p>A blue edge marks it, and a green "in flight" tag means a session is on that row now (since 2026-11-12 the work runs as small single-grain sessions on Opus 5.5, taken from each row's list in PLAN.md, at most six at once; pieces marked for the larger model wait for the owner's word). A dashed grey piece waits on a row elsewhere, named on its tag.</p></div>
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

<section aria-labelledby="h-limits">
  <div class="sechead"><h2 id="h-limits">What limits running them together</h2></div>
  <div class="limits">
    <div><h4>One heavy Lean job per machine</h4>
      <p>HACKING.md's memory rule. Rows in parallel means one machine or worktree per row, not one machine running several.</p></div>
    <div><h4>The loop's step theorem takes 18 minutes</h4>
      <p>Any row that changes <code>scheduler/loop.lean</code> pays it on every edit. That is why M1 and B2 should not overlap.</p></div>
    <div><h4>Everything lands on main behind one gate</h4>
      <p>Build with no warnings, the boot harness, the differential harness. Rows that touch only their own modules merge without conflict.</p></div>
  </div>
</section>

<footer>
  The built items, the open pieces and the order inside a row are read from PLAN.md's milestone table, its owed lists and its proof backlog. The split into rows and the module tags are a reading of which files each piece edits; the plan does not state them.
</footer>
</div>
</html>
'''
with open(OUT, 'w') as f:
    f.write(PAGE)
print(OUT, rows_total, cards_total, side, turns, {k: sorted(v) for k, v in groups.items()})
