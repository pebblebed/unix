x86_64 bindings for arch/INVARIANTS.md.

Constants: all symbolic, not yet bound. When a value is measured or
chosen it is recorded here, with how it was obtained.

  INTR_OFF_MAX   bound, 2026-11-15 (PLAN.md, X11d, X12a for the
                 chain as it is, X12d for its last hypothesis,
                 struck 2026-11-16; G8p, Part 2, L2, 2026-11-28 for
                 the text and the build it is of;
                 hal/intr_off_max.lean), in model steps of the CPU
                 and of the CPUs it waits on, plus compiled
                 instruction charges (PEB-1128), from a
                 CPU's first unmask after boot, panic and halt
                 excepted, on n CPUs:
                   INTR_OFF_MAX n = max (ALONE_MAX n)
                     (HEAD_MAX n + PASS_MAX n + TAIL_MAX)
                 No hypothesis: chain_bounded assumes nothing.
                 OF THE TEXT THE KERNEL RUNS, IN THE BUILD IT IS
                 (PLAN.md, G8p, Part 2: L1, the depth assertion, L2a and
                 L2, all 2026-11-28). The kernel's enqueue since
                 2026-11-16 is sched_enqueue_lent
                 (scheduler/runqueue3.c: it reads the thread's level
                 under the queue's lock), and the kernel permanently
                 binds every caller of corelock_acquire,
                 corelock_release, corelock_serve, intr_dispatch and
                 user_return_prepare to concurrency/lockorder.c's
                 wrappers (owner decision, 2026-11-28; PEB-1129 removed
                 LOCKORDER_CHECK=0), whose work runs wherever the caller
                 runs. Until L2 the expression had the pass of the loop
                 before (scheduler/whole3_live.lean) and no term for a
                 wrapper but the check alone: its 6 924 at n = 4 was not
                 a bound on what the kernel ran. Now the pass and
                 make_runnable_here's enqueue are
                 scheduler/whole4.lean's, and every link in which a
                 wrapper runs masked has its steps: the definition takes
                 what a build charges as a parameter (`Build`: the
                 scheduler's Costs, the callout lock's admission and its
                 record and drop, the two entry wrappers, the longest
                 masked part of a wrapper alone), INTR_OFF_MAX_OF B n
                 and chain_bounded_of are for any `Build`, and
                 INTR_OFF_MAX n is Build.checked's, the kernel's.
                 The pass (scheduler/whole4_jh.lean,
                 joint_checked_pass_bounded, of the loop with m lenders
                 beside it; whole4_pass.lean, checked_pass_bounded, of
                 the loop alone; scheduler/INVARIANTS.md, "The scheduler
                 is bounded", has the expressions and their terms): on n
                 <= NCPU CPUs, in steps of the parties awaited plus the
                 checker's source steps charged to them, SCHED_MAX_CL n
                 m = DRAIN_BATCH * (44 + 109 (n + m)) + 376 + 654 (n +
                 m), and the source charge gives 20 264 steps
                 at n = 4. Of the loop alone, SCHED_MAX_C n =
                 DRAIN_BATCH * (60 + 93 n) + 472 + 558 n, 9 616 at n = 4
                 (4 908 in model steps alone; 25 more since the pick's
                 limit, Linear PEB-726).
                 Nothing
                 is assumed of what the pass's CPU holds: the checker
                 panics where a run-queue-class lock is taken over more
                 than RQ_UNDER = 1 core lock by a masked caller, as
                 a pass is (a lender, inside its bracket with its
                 CPU's word set, may take one over RQ_UNDER_LENT = 2
                 sleep-queue locks), and where
                 the lock a
                 finish serves is not the one core lock held
                 (lockorder.c, core_check and __wrap_corelock_serve; the
                 owner, 2026-11-27: a panic before a state nobody has
                 read), so the bound is of a kernel that has not
                 panicked, and each admission is charged one trip of the
                 order check (ADMISSION_RQ = 54: constant-time ccb[]
                 offset lookup, 9, independent of MAX_CPUS, PEB-1129). Measured
                 before the assertion was placed, over every boot case
                 and every differential program (110 boots): no
                 run-queue-class acquire over more than one, the one a
                 sleep-queue lock; every serve of the one lock held.
                 Where a core lock is taken masked, every site
                 (tools/corelocksites.py lists the callers from
                 build/kernel.elf, 182 calls in 53 functions on clang
                 21.1.8;
                 tools/corelocksites.allow names the link for each
                 masked one): the pass (sched_enqueue_lent and
                 sched_pick, its acquires and releases; schedule's and
                 sched_finish's serve); make_runnable_here's enqueue
                 (the head `runnable`); callout_set, callout_cancel and
                 callout_run_due (the heads `callout` and `sleep`). The
                 tool's other rows were read (PLAN.md, G8p, L2):
                 adaptive_acquire and adaptive_release are never masked
                 (the checker panics); printk, the sleep queue's
                 functions and slot_arena_free are reached from
                 user_fault and from proc_return_to_user only after
                 their intr_set(true).
                 THE KERNEL LENDS (Linear PEB-1099, 2026-12-04): every
                 blocker on an adaptive lock calls sched_requeue_lent
                 (lend_changed, sched_relevel), masked since PEB-1099's
                 S6 (lender_prims.h, below). A Build's sched.core is the
                 cost of a tenure to those behind it, at least CORE =
                 53; with lenders a masked CPU can also wait behind a
                 requeue's tenure, 69 by its own count (63 until
                 PEB-1099's S6 put the count of loans taken back in the
                 section). That the lender's steps keep the pass's
                 ranking is proved in symbolic constants
                 (scheduler/whole4_jl.lean, joint_pass_bounded;
                 PEB-1165; the switch was made without it, on the
                 owner's word), and since 2026-12-14 the kernel's
                 instance and its numbers are landed (whole4_jh.lean;
                 intr_off_max.lean, Build.checked: sched.core = 69 and
                 lenders n = n, so n + n parties at a run-queue lock).
                 THE COUNT IS TWO-FOLD: a CPU is a party once for its
                 pass and once for its lender though it is never both at
                 once, so the pass's term is about twice what the kernel
                 can do (the owner, 2026-12-14: taken as it is; the
                 tighter count is Linear PEB-1188). From the switch
                 until that day SCHED_MAX_C as a number, and
                 INTR_OFF_MAX with it, were of the kernel before the
                 switch. Build.alone now uses the same compiled
                 charges for comparison.
                 Trusted for the checker's terms: the returning C paths
                 in concurrency/lockorder.c and corelock_prims.h have
                 the operations in concurrency/lockorder_cost.lean.
                 The build counts both flag helpers through ret. Each
                 awaited holder's drop finds its queue lock newest
                 (concurrency/lockorder_held.lean, rq_drop); core_class
                 is a function of the address, and between core_check
                 and the append in __wrap_corelock_acquire only stubs
                 run on the CPU, which hold nothing when they return
                 (concurrency/INVARIANTS.md, "Who holds what"), so the
                 check and the append act as one step; that what the
                 checker does at a step of the pass is one of
                 scheduler/whole4_pass.lean's `PassExtra` (an admission
                 at an acquire's entry, the record at the step into a
                 section, a run-queue lock's drop at a release, the
                 wrapped serve at the finish's); that a returning
                 run-queue-class admission passed core_check's first
                 test (the `gate` of scheduler/whole4_checked.lean's
                 `Admission`: lockorder.c has the test, and
                 test/lockorder/held.py and queue.py run it); and, for
                 the callout lock, that its record and drop are done at
                 the two steps time/callout_wait_c.lean charges and that
                 its drop finds it the newest held (a segment is masked
                 and takes no other lock).
                 A masked stretch is a chain: alone (no pass of the
                 scheduler inside it), or a head to the scheduler's
                 entry, a pass, and the tail of the thread switched
                 to, to its unmask. The terms and how each was
                 obtained (T for a theorem of the link's own model,
                 B for the build check in tools/intrcheck.py).
                 See "Compiled masked paths" below for the cuts.

                 Pass (T, whole4_jl.lean, joint_pass_bounded).
                   At N = n + n parties, n positive, pass_eq gives
                   DRAIN_BATCH * (374 + 277 N) + 2356 + 1662 N
                   plus FPU_SYNC_MAX (6, T) and DRAIN_BATCH + 1
                   charges of ENQUEUE_HOME_MAX (68, B). The rank
                   uses admission 384 and tenure 69 + 80 + 128,
                   including every awaited record and drop. The
                   home wrapper runs outside each lock. Count it
                   once per drain trip and once at the finish.
                   DRAIN_BATCH = 16. The serve fits the yield arm.

                 Heads (Head.cost).
                   Interrupt uses ENTRY_ASM_MAX (60, B), dispatch
                   (16 + 42 + 7, B), max of STUB_MAX (171, T) and
                   XCALL_STUB_MAX n (T), and IRQ_EXIT_MAX (6, T).
                   Fault substitutes dispatch 32 + 42 + 7 and
                   UACCESS_FIX_MAX + USER_FAULT_MAX (64 + 28, B)
                   for normal dispatch and stub. Syscall exit uses
                   SYSCALL_EDGE_MAX (32, B) and IRQ_EXIT_MAX.
                   Plain callers use ENDS_MAX (14, T). Runnable
                   adds MAKE_RUNNABLE_MAX (14, T), ENQUEUE_HOME_MAX
                   (68, B), WORK_OF (T, joint_work_bounded) and
                   PREEMPT_ENABLE_MAX (13, T). Exit uses EXIT_MAX
                   (12, T, no CAS loop since X12d).
                   Callout uses CALLOUT_SEG_MAX and preempt enable.
                   Sleep uses SLEEP_TICKS_MAX (10, T), SET_MASKED_OF
                   and preempt enable. See hal/masked_ends.lean.

                 Callouts (T, callout_seg_eq, lock_wait_charged).
                   A segment costs CALLOUT_ENTER_MAX (60, B) plus
                   admission (480, B) plus n * (6 + 247 + 80 + 128).
                   CALLOUT_SECTION_MAX = 39 + 13 * CALLOUT_BATCH,
                   batch 16, bounds set and cancel (25 each) and
                   run_due (T, time/callout_bound.lean). The wait
                   includes up to n - 1 tenures ahead, the spin
                   exit and the waiter's record. A function runs
                   unmasked (fn_due). No list length in any term.
                   SET_MASKED_OF for an already masked caller uses
                   SET_BODY_MAX (84, B) plus admission, this charged
                   wait and the caller's drop (128, B).

                 Tails (Tail.cost).
                   Interrupt uses ENTRY_ASM_MAX, USER_RETURN_MAX
                   (280, B) and RETURN_WRAP (44, B). Syscall adds
                   SYSCALL_EDGE_MAX for the possible shared exit.
                   Plain adds RESTORE_MAX (9, B, intr_set)
                   to ENDS_MAX.
                   Start uses THREAD_START_MAX (4, T).

                 Alone (Alone.cost).
                   Syscall entry, user_enter and user fault use
                   the corresponding edges above. XCALL_PUSH_MAX
                   (4), XCALL_POLL_MAX n (3 + 16 (n - 1)), FPU_SYNC_MAX
                   (6), THREAD_SELF_MAX (1) and SPACE_SWITCH_MAX (9)
                   are T (xcall2_masked, fpu_masked and
                   space_switch_masked). SHORT_MAX (32) and
                   LOCKORDER_MAX (560) are B. Lender uses
                   LEND_BRACKET_MAX (34, B) and LEND_CALL_MAX_OF
                   (T, whole4_jq.lean, with admission 416).
                   Burst uses BURST_BRACKET_MAX (660, B) plus
                   BURST_COUNT (64, B) times SET_MASKED_OF.
                 Proved of the expression: the sum of the links'
                 constants along every such chain is at most it
                 (chain_bounded), arithmetic. Trusted: that the
                 chains are these (below, "Compiled masked paths",
                 the last line), that a model step is a
                 bounded number of instructions; that steps awaited
                 of other CPUs become time (Fq, IPI_MAX).
                 Also proved: the figure at n = 4
                 (intr_off_max_4), and the same for any build
                 (chain_bounded_of).
                 Struck, 2026-11-16 (X12d): EXIT_LOSSES_MAX, the
                 most compare-and-swaps a thread_exit's push
                 lost, a hypothesis of chain_bounded and a
                 theorem of nothing while the push was a loop
                 (threads/INVARIANTS.md, "The exit's push"). The
                 push is one exchange that cannot lose; the
                 hypothesis, the constant, EXIT_TRIP and the
                 theorems that carried them (chain_bounded_at,
                 _free, _but_exit) are deleted.
                 Struck, 2026-11-15 (X12a (i)): KICK_ROUNDS_MAX,
                 the most rounds of a masked sleepq_kick. No kick
                 is masked any more, so the chain needs no bound
                 on its rounds. Of the unmasked kick: a requeue
                 leaves a marked thread (X12a (ii)), and a kick
                 goes round at most KICK_ROUNDS_MAX = 2 times from
                 its compare-and-swap of the mark to the first
                 clearing of its thread's mark after it, a theorem
                 since X12f (scheduler/sleepq_kick.lean,
                 kick_rounds; a timeout's kick to its return given
                 callout_cancel's synchrony, timeout_kick_rounds;
                 scheduler/INVARIANTS.md, "The kick's rounds").
                 At n = 4 the default burst is longest in both
                 builds (PEB-1128, 2026-12-15). Each nested set
                 costs 84 + 480 + 1 469 + 128 = 2 161. The burst
                 costs 660 + 64 * 2 161 = 138 964 (burst_max_4,
                 intr_off_max_4 and intr_off_max_alone_4).
                 The longest chain through a pass costs 61 345.
                 Its runnable head costs 2 675, pass 58 254 and
                 syscall tail 416. A single callout segment costs
                 2 384. Without lenders the pass costs 32 822.
                 The previous figure of 21 786 used source charges
                 and omitted the burst and enqueue statistics.
                 Before X12b it was 260 915, the pass 259 745 of it, a
                 drain of THREADS_MAX = 1024 threads. Before X12c it was
                 309 183, the head 49 307 (each tenure a walk of
                 CALLOUTS_MAX callouts). Before X12a (i) it was 16 339
                 591, the head 16 079 715 of it: the callout lock's wait
                 behind kicks, n * KICK_ROUNDS_MAX * (n - 1) *
                 SLEEPQ_TENURE_MAX n. No term grows with THREADS_MAX
                 since X12b or with CALLOUTS_MAX since X12c.
  STUB_MAX       171 model steps of the stub's own CPU
                 (hal/stub_max.lean, stubs_bounded): the largest of
                 STUB_TICK_MAX = 171 (hal/timer_stub.lean,
                 167 until PEB-1252 added the pin lookup and
                 destination choice in stub_post.lean, 127 until
                 PEB-1169, 2026-12-04, when sched_tick came to read
                 the running thread's level now, lend_epri's scan
                 of its lending counts written out, a trip a level
                 and NPRIO trips at most; INTR_OFF_MAX 4 stood
                 again, intr_off_max_4; 43 until
                 PEB-1137, when sched_tick came to read the two
                 queues' heads at each of NPRIO levels, 21 steps a
                 level as modelled, and to count; 46 until X12c,
                 when callout_due read a head and a deadline where
                 it now reads one word, the hint; INTR_OFF_MAX 4
                 stood at the change, intr_off_max_4, the
                 interrupt's head not being the longest),
                 STUB_RESCHED_MAX = 5 (resched_stub.lean),
                 STUB_SERIAL_MAX = 24 (serial_stub.lean),
                 STUB_KBD_MAX = 24 (keyboard_stub.lean),
                 STUB_NET_MAX = 26 (devices/virtio/net_stub.lean:
                 the network device's stub, the keyboard's with a
                 read of the device's ISR status and a count before
                 it; net_le_max: at most STUB_MAX, which stands;
                 no ring is read, so it grows with nothing),
                 27 for the block and shared handlers
                 (net_stub.lean, block_stub_bounded, block_le_max),
                 STUB_SPURIOUS_MAX = 0 (spurious_stub.lean) and
                 STUB_WAKE_MAX = 14 (scheduler/wakebatch_irq.lean):
                 each stub, as one program with its callees' bodies,
                 from its first instruction to its return, whatever
                 the other CPUs do; none loops or waits. Not the
                 cross-call's stub (XCALL_STUB_MAX above), the stop's (never returns)
                 or the gate and exit around a stub (hal/entry.lean).
                 Trusted, read: that the C of hal/apic.c's
                 timer_handler, resched_handler and spurious_handler,
                 hal/serial.c's serial_stub,
                 net_stub and shared_stub in virtio_net.c,
                 blk_stub in virtio_blk.c (each ISR status read
                 one load that does not wait),
                 hal/keyboard.c's
                 kbd_stub, scheduler/sched.c's sched_tick,
                 sched_resched_stub and sched_stub_wake past
                 thread_wake and wakelist_push, time/callout_glue.c's
                 callout_tick_stub, apic_eoi and smp_send_resched has
                 the paths those modules write, a load, store, test,
                 RMW or me() an instruction; that wrmsr (the EOI, the
                 ICR) is one step and does not wait. sched_tick
                 since 2026-12-02 (PEB-1137) is the slice's count,
                 since 2026-12-04 (PEB-1169) the running thread's
                 level now (lend_epri(cur, cur->prio), the C that
                 concurrency/lend.lean emits, its loop written out
                 in timer_stub.lean as NPRIO trips, a trip two
                 aligned loads of the thread's counts with no lock
                 and a test; trusted there: that prio is at most
                 NPRIO, so the text's trips are all it makes),
                 and a look at its CPU's two queues, NPRIO trips
                 written out in timer_stub.lean line for line (a
                 trip: the pinned head and the stealable head of a
                 level, one aligned load each with no lock, and
                 which of better, the running thread's own or
                 worse the level is), then what it asks: a
                 better level queued, need-resched and a count
                 (ccb.below_ticks); else its own level queued and
                 the slice spent, need-resched; else a worse level
                 queued and the slice spent, a count
                 (ccb.kept_ticks). Trusted beyond the paths: that
                 only the CPU itself adds to its queues, in a pass
                 or masked, so the look is stale only by a
                 stealer's pop (a pass that finds nothing better);
                 and the policy itself, which no theorem of the
                 loop reads (scheduler/INVARIANTS.md, "Preemption
                 is bounded", the slice's end)
  CORE_MAX       unbound; at least SECTION_MAX = 26 + 10 * NPRIO
                 model steps for the rq lock class,
                 VIRTQ_SECTION_MAX = 27 model steps for the virtq
                 class (PLAN.md, n1i, q1; T, devices/virtio/
                 virtq_bound.lean, section_bounded: virtq_alloc 7,
                 virtq_offer 20, virtq_reap 15, virtq_free 10, so
                 max (7 + 20) (VIRTQ_REAP_BATCH * (15 + 10)) with
                 the batch 1, section_max_eq; R: which calls one
                 section of virtio_net.c makes, and the few loads
                 and stores of its queue of received frames; none
                 loops, so none grows with VIRTQ_N or with what
                 waits in a ring),
                 KVAREGION_MAX = 30 + 7 * KVA_EXTENTS for the
                 kvaregion class (vm/kva_region_step.lean)
                 (concurrency/LOCKORDER), and, since 2026-11-15
                 (PLAN.md, n1g), RANDOM_SECTION_MAX steps of
                 random/wlang.lean for the random class, a step
                 there being one 32-bit operation and store, of
                 the order of a model step: 16 since 2026-11-16
                 (PLAN.md, r1; random/drbg.lean, request_sections:
                 a request's take is 14 word stores, its put 16,
                 the reseed 9, and no section holds a block,
                 no_block_locked), where it was 1069 (one ChaCha20
                 block, CHACHA_BLOCK_STEPS = 1051, under the
                 lock). Of the proved core-lock sections,
                 KVAREGION_MAX is the largest: 107 model steps at
                 KVA_EXTENTS = 11 since 2026-11-15 (PLAN.md, v6b: the
                 kernel stacks and the descriptor tables (since c26b
                 their storages of FD_MAX slots) are slots of two
                 slot arenas, SLOTARENA_MAX = 10, and the region
                 allocator holds the boot's few runs), where it
                 was 14716 at 2098 (c20) and 1822 at 256;
                 SECTION_MAX is 66. CONSOLE_MAX (console_lock,
                 concurrency/LOCKORDER, held across one printk or
                 console_write(s, n) with preemption off and
                 interrupts on) has no model bound and is larger than
                 KVAREGION_MAX: serial_putc polls COM1's LSR until
                 THRE (a device loop), a write can be up to
                 SYS_WRITE_MAX = 256 bytes from userland (or an
                 arbitrary printk), and vga_putc writes one 16-bit
                 cell per byte plus, on scroll, 500 64-bit MMIO stores
                 to 0xB8000 with zero VGA MMIO reads, and once per
                 write four CRTC outbs in vga_flush (before PEB-1136's
                 VGA fix a scroll did 1920 VGA MMIO reads + 2000
                 16-bit writes and every character did four CRTC
                 outbs, holding console_lock for >2 ticks per
                 scrolling line under KVM). Every bound that names
                 CORE_MAX
                 carries it (scheduler/INVARIANTS.md: the wake and
                 preemption bounds, INTR_OFF_MAX + CORE_MAX + S and
                 the liveness bounds built on TS + INTR_OFF_MAX +
                 CORE_MAX + 2 * S; concurrency/INVARIANTS.md: a
                 core lock is had within (number of CPUs) times
                 CORE_MAX), and no longer grows with THREADS_MAX
                 through the stacks and the tables. It is not a
                 term of INTR_OFF_MAX: the kvaregion and console
                 locks are taken with preemption off and interrupts
                 on. The walk is
                 seven steps an extent passed, and the extents are
                 at most the runs out and one
                 (vm/kva_region_pool.lean). In the scheduler
                 loop's own program a tenure of the rq
                 lock, the spin's exit included, is at most CORE = 53
                 (scheduler/whole3_live.lean; and of the running
                 text scheduler/whole4_wait.lean, owner_work: the
                 kernel's enqueue is 40, the pick 53; in the
                 source model a tenure is 53 + 22 + 18 = 93.
                 INTR_OFF_MAX uses the longer lender tenure and
                 compiled wrapper charges, 69 + 62 + 91 = 222)
  NPRIO          4 (scheduler/runqueue.h); the proofs are parametric
  KVA_EXTENTS    11 = KVA_RUNS_MAX + 1 (vm/kva_region.h): the
                 region allocator's record pool, a record a free
                 extent. Since 2026-11-15 (PLAN.md, v6b)
                 KVA_RUNS_MAX = KVA_RUNS_BOOT + 2 = 10 is the most
                 runs out at once: the two slot arenas' stretches
                 (the kernel stacks', the descriptor tables' full
                 storages'), each
                 taken once at boot and never freed, and
                 KVA_RUNS_BOOT = 8 others (the IOAPIC page, up to
                 two virtio BARs and the boot tests), by reading
                 the callers in
                 vm/INVARIANTS.md, "The runs out at once". With at
                 most KVA_EXTENTS runs out a free never finds the
                 pool empty (vm/kva_region_pool.lean,
                 pool_never_empty, which reads the number). It was
                 2098 = 2 * THREADS_MAX + KSTACK_BOOT + 1 +
                 KVA_RUNS_BOOT + 1 while every stack and table was a
                 run (c20), and 256 before, chosen with no cap on
                 threads, which a user program emptied. The pool is
                 11 records of 24 bytes, 264 bytes of kernel data
                 where it was 50352; the arenas' next[] and in[] are
                 33456 bytes. It no longer moves with THREADS_MAX.
  SLOTARENA_MAX  10 model steps (vm/slot_arena_step.lean,
                 section_bounded; 2026-11-15, PLAN.md, v6a): a
                 section of a slot arena's lock (class slotarena,
                 concurrency/LOCKORDER), its release included, of
                 every instance whatever its count: the free's
                 nine steps to its release, the alloc's six. Since
                 v6b the kernel stacks and the descriptor tables
                 (their full storages) take their slots from
                 arenas, so their sections
                 are this long in place of KVAREGION_MAX's, and
                 CORE_MAX's lower bound no longer grows with
                 THREADS_MAX through them.
  FD_GROW_MAX    named, 2026-11-16 (PLAN.md, c26b); not bound. The
                 one growth of a descriptor table, inside a section
                 of the table's lock (files/fd.c's fd_grow, emitted
                 from files/fdg.lean's `grow`), in model steps of
                 its own CPU:
                   FD_GROW_MAX = FDSLOTS_NEW_MAX
                     + FD_SMALL * FD_GROW_TURN + FD_GROW_REST
                     + FDSLOTS_FREE_MAX
                 FD_SMALL = 64 (files/fd.h) is the slots copied;
                 FD_GROW_TURN = 9 and FD_GROW_REST = 9 are counts
                 by reading fdg.lean's listing (R: a turn is the
                 loop's test, three loads, three stores, the
                 index's step and the jump; the rest is the
                 result's two assignments, the test for a storage,
                 the old storage's load, the index's zero, the
                 loop's last test and the three after it, the new
                 storage's store, the size's and the free's call).
                 FDSLOTS_NEW_MAX and FDSLOTS_FREE_MAX are the
                 trusted allocator's (files/fd_alloc.c: a full
                 storage's four frames mapped and zeroed; the small
                 one's return to the slab) and are unbound: each
                 may sleep on slab, kva and frame, and neither is
                 a masked stretch. FDT_MAX, the bound of a section
                 of the fd class (concurrency/LOCKORDER), is
                 unbound as it was; a section holds at most one
                 growth, and a copy's holds one making of a table.
  THREADS_MAX    1024 (threads/thread.h; threads/threads_max.lean):
                 the compile-time maximum of the cap on threads.
                 The cap itself is thread_cap, a word the boot
                 fixes from memory (the owner's ruling of
                 2026-11-15; PLAN.md, t2), by the rule below, and
                 the most threads alive at once, the CPUs' idle
                 threads apart, is that. The maximum is what the
                 other modules' bounds name (the lists' lengths,
                 PASSES_MAX, CALLOUTS_MAX) and what the two arenas'
                 static arrays are sized by; the boot stores no
                 more, and the arenas' inits panic on more. It is
                 the owner's to change, and no proof reads the
                 number: raising it moves those bounds' values, the
                 arrays (16 bytes a place in each arena) and
                 nothing else.
                 The rule (threads/thread_alloc_unit.c,
                 thread_cap_init, trusted; start.c calls it once
                 with F, the frames boot_mem_release freed, before
                 the arenas' inits, before any thread is made and
                 before smp_start): thread_cap = min(THREADS_MAX,
                 THREADS_KERNEL + F / (THREADS_MEM_SHARE *
                 THREAD_UNIT_FRAMES)); "threads=N" on the command
                 line lowers it to N, to no less than
                 THREADS_KERNEL. THREAD_UNIT_FRAMES = 6 is a
                 unit's frames, KSTACK_PAGES + 2 (a static
                 assertion). THREADS_MEM_SHARE = 5: the units of a
                 full cap pin at most a fifth of F, what 1024 was
                 of the 128 MB the tests boot with (below), so
                 that machine's cap is as it was: the rule gives
                 past 1024 there and the maximum holds it.
                 THREADS_KERNEL = 128: the margin for the kernel's
                 own threads, added to memory's number, and the
                 least the cap can be (measured, PLAN.md, t2: the
                 kernel's own are 20 alive beside init and at most
                 40 units in a default boot, 93 with the boot
                 test's storm, all within it). The margin is in
                 the number, not places held back from user
                 programs: that takes a second compare in
                 thread_alloc, which is not made (PLAN.md, t2,
                 "what is left"). The three are
                 proposed, the owner's to change; no proof reads
                 them or the cap (threads/thread_alloc_cap.lean is
                 of every cap).
                 How 1024 was obtained, 2026-11-15 (PLAN.md,
                 X11c), from what the kernel can hold and from
                 what the bound cost. Hold: nothing else in
                 the kernel limits threads but memory (the pid
                 counter is 64 bits; the kernel virtual area has
                 room for 2^24 stacks of KSTACK_PAGES + 1 pages;
                 the slab has no fixed size). A unit is never
                 given back (threads/INVARIANTS.md, "Thread
                 cache"), so the most threads ever alive at once
                 stay pinned: 896 bytes of record, a turnstile, a
                 16 KB stack and two frames, about 26 KB each, 26
                 MB at the cap, a fifth of the 128 MB the tests
                 boot with. The reference kernel's own default at
                 that size is the same rule, memory over eight
                 kernel stacks (its threads-max: 128 MB / (8 * 16
                 KB) = 1024, less what it reserves), and the
                 differential test meets both limits (user/
                 t_thread.c). Cost: the cap multiplies the masked
                 loops that run a trip a thread (PLAN.md, X11d):
                 the pass's drain was TB n = 40 + 53 n awaited
                 steps a thread, a quarter of a million model
                 steps at the cap on four CPUs, until X12b put it
                 in batches (scheduler/whole3_live.lean: the cap
                 is in no term of the pass now, and is in the
                 count of passes a woken thread may wait,
                 scheduler/whole3_pass.lean).
                 Enforced in thread_alloc (threads/thread_alloc.c,
                 emitted; thread_alloc_cap.lean, `live_capped`,
                 `threads_capped`).
  CALLOUTS_MAX   2 * THREADS_MAX (threads/threads_max.lean): the
                 most callouts armed at once, by reading: the
                 only callouts are a thread's sq_timer (in its
                 record) and sleep_ticks' (on its stack). Not
                 enforced by code (time/INVARIANTS.md, "Who arms")
  CALLOUT_PASS_MAX bound, 2026-11-16 (PLAN.md, t1;
                 time/callout_pass_thm.lean, `pass_ends`), in model
                 steps of the CPU and of the CPUs it waits on: one
                 call of callout_run_due, (CALLOUTS_MAX + 1) * (57 +
                 CALLOUT_WAIT_MAX n), given the CPU's tick count
                 below CALLOUT_NEVER. Unmasked between its sections,
                 so in no masked stretch; CALLOUT_POP_MAX = 16, the
                 timer thread's steps from a pop to its clearing of
                 the running word, the function's call one of them
                 (time/callout_round.lean, `pop_bounded`)
  S              unbound in instructions; in model steps on n
                 CPUs, the lock waits and the drain of at most
                 DRAIN_BATCH threads inside it, counted in steps
                 of the CPUs waited on, of the loop the kernel
                 runs (scheduler/whole4_live.lean,
                 whole4_pass.lean; G8p, 2026-11-28): SCHED_MAX n =
                 DRAIN_BATCH * (6 + 53 n) + 123 + 318 n with no
                 checker (schedule_bounded), SCHED_MAX_C n =
                 DRAIN_BATCH * (60 + 93 n) + 472 + 558 n with the
                 checker (checked_pass_bounded), and SCHED_MAX_CL n
                 n = DRAIN_BATCH * (44 + 109 (n + n)) + 376 + 654
                 (n + n) with the checker and the kernel's lenders
                 (whole4_jh.lean, joint_checked_pass_bounded;
                 INTR_OFF_MAX above). Of the loop before, whose
                 enqueue the
                 kernel no longer calls: DRAIN_BATCH * (41 + 53 n)
                 + 428 + 318 n (scheduler/whole3_live.lean;
                 THREADS_MAX * (40 + 53 n) + 419 + 318 n until
                 X12b; 899 + 954 n until 2026-11-15, with the
                 model's twelve threads for the cap)
  IPI_MAX        unbound
  T              10 ms nominal (TICK_HZ = 100, hal/apic.h): the APIC
                 timer's initial count is measured against PIT
                 channel 2 for one period at boot, six times or
                 more, and the smallest taken once the others, or
                 on a disturbed host one other of 64 or more,
                 agree with it (hal/apic.c, apic_timer_calibrate;
                 PEB-1175, PEB-1189) and programmed on every CPU.
                 The period
                 measured is 11931 whole PIT counts, 9.99931 ms:
                 T is short of 10 ms by 7 parts in 100000. At
                 divider 16 under QEMU's 1 GHz bus that period is
                 624957 counts, and a measurement about 625000
  TS             50 ms: the timeslice, SLICE_TICKS = 5 periods T
                 (scheduler/sched.h; scheduler/INVARIANTS.md,
                 "Timeslice"); the proofs take it as a parameter
                 (scheduler/loop_irq4.lean, `tick TS`, of the loop
                 the kernel runs; loop_irq3.lean of the loop before)
  TIMER_SLOP     unbound (no one-shot source yet). The local APIC
                 timer's interrupt is delivered timely once raised
                 and unmasked, up to a limit that depends on the
                 processor model (the owner, 2026-11-12): the limit
                 is this constant's to carry, and has no number
  Fq             unbound: within Fq consecutive events of the
                 machine every CPU executes an instruction and
                 every store buffer flushes ("Memory model"
                 below; scheduler/INVARIANTS.md, schedule_fair_tso)
  COUNTER_SKEW   unbound
  RTC_UIP_MAX    unbound (the MC146818's data sheet gives the
                 update-in-progress window; not measured here): how
                 long hal/rtc.c's boot read may wait for UIP to
                 clear, once, at boot, with interrupts masked
  COPY_STEPS     8 (hal/uaccess.lean): a raw copy of n bytes ends
                 within n + COPY_STEPS instructions and iterations,
                 a landed fault included
  SYS_WRITE_MAX  256 (syscall/syscall.h), the chunk buffer limit.
                 Staged writes copy up to PIPE_BUF per piece.
                 files/rw.lean proves both bounds.
  EXEC_STR_MAX   256 bytes per path. EXEC_ARG_STR_MAX is 4096
                 bytes per argument or environment string.
                 EXEC_ARGV_MAX is 512 pointers per vector,
                 including the null pointer (syscall/syscall.h).
                 The dispatcher checks all five copy sites.
  ELF_PHNUM_MAX  73 (proc/exec_load_prims.h), at most one frame of
                 program headers per image. Main and interpreter
                 reuse that frame, also for the EXEC_PATH_MAX byte
                 path. The unpublished mm takes at most
                 two insertions per PT_LOAD and one for the stack.
                 No loop over the segment's pages runs at exec.
  USER_FRAME_RESERVE 64 (vm/space.h), chosen 2026-11-16 (PLAN.md,
                 m5): with this many frames free or fewer, a
                 program's write that wants a frame (a zero page's
                 first write, a shared page's copy: vm/space.c,
                 space_fault) gets none and its process is killed.
                 The count is read under no lock, so at most one
                 fault a CPU passes the test together and the free
                 frames go at most MAX_CPUS below it by faults.
                 File fills check the reserve too. Page tables,
                 the initial stack and kernel allocations can take the
                 last frame. A policy, the owner's to change or
                 strike; no theorem reads it. Chosen so that the
                 boot exercise's threads and a judge's probes,
                 which write until they are killed, do not meet
                 (HACKING.md, "A judge that fills memory")
  PAGE_SHIFT     12 (hal/page.h): the base page is 4 KB
  PT_INDEX_BITS  9: 512 entries per table, four levels (no 5-level
                 paging); a leaf may sit at levels 0, 1, 2
                 (PAGE_LEAF_LEVELS = 3): 4 KB, 2 MB (LARGE_SHIFT 21),
                 1 GB (HUGE_SHIFT 30, needs CPUID.80000001H:EDX[26],
                 pdpe1gb, and is mapped nowhere yet). The image window
                 and the direct map are 2 MB leaves; the kernel
                 virtual area and all user memory are 4 KB leaves.

Compiled masked paths (PEB-1128, 2026-12-15).

Every make runs tools/intrcheck.py on build/kernel.elf. It compares
longest returning paths to upper bounds in hal/intr_off_max.lean
and concurrency/lockorder_cost.lean. It follows direct calls and
tail jumps, allows both branch arms and counts even a separately
printed lock prefix. Each count must be <= its Lean bound. The build
reports the difference as slack. Instruction budgets include headroom
over clang 18 and 21 at both -O1 and -O2. BURST_COUNT
is a count of callouts from C. A DFS finds edges back to active nodes.
Each loop gets its own back-edge budget from the table size or source
limit, reset on entry. This allows a final test even when the compiler
rotates the loop. The choice of roots, cuts, intr_set arguments and
mapping of loop limits is trusted. The link theorems above
remain in model steps. No whole-kernel instruction or time theorem
follows from adding these charges.

  ENTRY_ASM_MAX 60 covers stub_0 through stub_255 to iretq.
    entry.lean's kernel_path and user_path use 64 fuel. The gate
    calls dispatch, sched_irq_exit and wrapped return, each with
    its own link. SYSCALL_EDGE_MAX 32 covers syscall_entry to sti,
    cli to sysretq or the branch to intr_return_user, user_enter
    and user_return_to. The latter paths share the gate's exit.
  DISPATCH_MAX 16 includes the indirect tail transfer to the
    separately bounded handler. DISPATCH_FAULT_MAX 32 includes
    transfers to user_fault or uaccess_fixup. UACCESS_FIX_MAX 64
    includes setup, two trips and return. The linked table has two
    16-byte pairs (uaccess_table.lean, image_sites). USER_FAULT_MAX
    28 covers the prologue through intr_set(true) and the shorter
    remask, a tail jump to intr_disable.
  USER_RETURN_MAX 280 replaces 122 source steps (40 before L2).
    Check user_return_prepare and proc_return_to_user both from
    entry and from the remask after parking or taking a signal.
    Include inlined thread_self, restart, sigmask_resume, TSS,
    space_switch, FPU and TLS. Stop on an actual unmask, including
    the bad-rip path. A nested flag restore preserves the mask.
  SHORT_MAX 32 covers the 18 inlined preempt_disable sites,
    thread_may_block and kthread_sleeper, from cli through the
    restore helper's return. LEND_BRACKET_MAX 34 covers the same
    endpoints in sched_relevel around sched_requeue_lent.
  ENQUEUE_HOME_MAX 68 covers both callers of enqueue_here,
    sched_enqueue_home and make_runnable_here, including the
    pin check, qback, qback_hw and worse_picks. Creation includes
    thread_wake and pin binding. Only sched_enqueue_lent is separate.
  CALLOUT_ENTER_MAX 60 covers the longest set, cancel or run_due
    entry through the wrapper call, plus plain corelock_acquire
    through a successful poll and return. Admission also pays this.
    SET_BODY_MAX 84 covers the entire nested callout_set except the
    lock wrappers. The default kthread_burst arms 64 callouts under
    one mask (BURST in boot/start.c). BURST_BRACKET_MAX 660
    includes the loop and both outer flag helpers. As in sleep_ticks,
    no set wakes a thread or schedules before the mask is restored.
  Lock order. The compiled admission budgets for queue, lender
    and callout are 384, 416 and 480. The checker even allows the
    other classes' lookup branches, including the four slot arenas.
    The order loop visits at most 1, 2 and 4 entries respectively
    (RQ_UNDER, RQ_UNDER_LENT, callout_under). Admission includes
    real acquire. The successful spin exit and record cost at most 80,
    including the extra preemption reference's release. Newest
    drop costs at most 128 through real release with schedule separate.
    Serve costs at most 56. The standalone check, record and drop masks
    have budgets of 560, 24 and 384 at depth 16, up to 16 probes and
    15 moves (drop_bounded). The entry wrappers add 42 before
    dispatch, 7 after and 44 around user return, including thread_self.
    The source costs remain model theorems (compiled_covers_model).

Trusted correspondence for the remaining model links.

  the masked ends around a pass (scheduler/sched.c:
    sched_idle_loop, sched_yield, sched_irq_exit, thread_start,
    make_runnable_here; proc/sys.c: sys_sched_yield; scheduler/
    sleepq_prims.h: sleepq_block; concurrency/turnstile_prims.h:
    sched_block; concurrency/corelock_prims.h: preempt_enable;
    time/handoff.c: the block; time/callout_glue.c: sleep_ticks;
    threads/thread_life.c: thread_exit): that the C has the
    paths hal/masked_ends.lean writes, a load, store, test or
    read-modify-write an instruction (thread_exit's is
    emitted, and straight: threads/
    thread_exit_bound.lean).                      ENDS_MAX, EXIT_MAX
  the reschedule and spurious handlers, the stubs' trusted
    bodies.                                       STUB_MAX, above
  ctx_switch, FXSAVE and FXRSTOR, wrmsr, the EOI, space_switch,
    a cross-call handler's body: one step each where a
    program has them as a prim.                   (the unit)
  Not bounded, and outside INTR_OFF_MAX: panic (unhandled exceptions
    and unregistered external vectors alike: hal/trap.c uses
    printk_nolock and never unmasks), the stop stub
    and boot.S's halt never unmask; boot runs masked to a CPU's
    first unmask (the frame table, the PIT's calibration for six
    to CALIBRATE_MAX + 1 periods T; each AP to its idle loop's first
    wait). (Until PEB-1172 an unregistered external vector called
    locked printk and returned without EOI, leaving its class and
    below silenced on that CPU.)             (outside scope)
  The chains. A masked stretch is one of hal/intr_off_max.lean's
    shapes. We assume X10 with the lender and default burst is
    complete outside the optional storm test's timed mask. A stretch
    crosses a switch only into a tail listed there; and
    need-resched is clear at a core lock's release under a
    mask taken with the preemption count at 0, unless the
    masked code itself woke a thread, so callout_set
    inside sleep_ticks or kthread_burst does not schedule. (read)

Memory model. x86 is total store order: stores may be delayed in a
per-CPU buffer past later loads of other locations; locked
instructions and MFENCE drain it, and a store left in it is drained
eventually (the owner, 2026-11-12). The bounded theorems under this
model take more than that: a bound Fq on the wait, a symbolic
constant above, which no manual states as a number; with "eventually"
alone they give that the awaited step comes, not when.
model/TSO.lean is this model,
operationally, with a buffer an agent; model/TSOIrq.lean is the same
with one buffer a CPU, shared by its thread level and its stub, and
drains nothing when an interrupt is delivered or returned from. No
fact about interrupts and the buffer is relied on. (Until 2026-11-11
one was, as an axiom here: that delivery drains the buffer and IRET
is serializing, so that a stub would begin and end with it empty. It
was never checked against the SDM and is retired, not confirmed: the
TSO forms of the two protocols a stub takes part in,
concurrency/xcall2_tso_irq.lean (read back from xcall_tso_irq.lean)
and scheduler/wakebatch_tso_irq.lean,
are proved of the shared buffer without it, and a machine that does
drain there has only executions the model already has.) What the
interrupt discipline assumed of an interrupt before is unchanged
(concurrency/xcall_irq.lean, "read, not proved", which
xcall2_irq.lean keeps): it is taken between
two instructions, never inside one. A context switch does not drain the buffer,
and its save goes through it: ctx_switch (hal/ctx.S, below) executes no
locked and no serializing instruction, so the stores the outgoing thread
made may still be pending when the incoming thread runs, which reads
them from the buffer as any later instruction on that CPU would, and the
pushes and the stack-pointer store that are the save wait in the same
buffer, in order, behind them. No further fact about the processor is
assumed for this: it is the first sentence above applied to ctx.S's
text. model/Switch.lean is the model with the save as a buffer entry
(model/TSO.lean's switch writes the context table at once), and
scheduler/loop_tso3.lean proves of the scheduler loop on it that no CPU
resumes a thread whose save is still in another CPU's buffer
(`resume_saved`) and that a thread is visible as BLOCKED only once its
save is in memory (`blocked_saved`). ctx_stack_init's stores to a fresh
stack are a save in the same sense (`ctxinit`). The protocol proofs are
currently against the SC
semantics (model/Sem.lean) with a prose argument per module; the
emitted acquire/release atomics are free on x86 (plain MOV loads and
stores, LOCK-prefixed RMWs), and a word under one lock is emitted as
a plain assignment (model/Print.lean, `Ctx.plain`). Porting the proofs to TSO is PLAN.md's
"Memory model" item. Any protocol needing store-then-load order
across locations emits `fence` (MFENCE).

Cross-call handlers (run in the cross-call stub or by a waiting
initiator's masked poll; each bounded, lock-free, and initiating no cross-call), the
enumeration in concurrency/xcall.h:

  XCALL_TLB_FLUSH   tlb_flush_local_run(arg, arg2): INVLPG of each
                    page of the run, a full flush past
                    TLB_FLUSH_RUN_MAX. vm's shootdown
                    (vm/INVARIANTS.md, "Kernel virtual area").
  XCALL_TEST_COUNT  one atomic increment of this CPU's count word
                    (xcall_count_slot), its own and not the read
                    word's: the busy threads' rounds and the xcall
                    selftest share it, the shootdown selftest's
                    reads do not.
  XCALL_TEST_READ   one load through the address arg into this CPU's
                    test word: the shootdown exercise's probe.
  XCALL_SPACE_LEAVE space_leave(arg), emitted (vm/space_switch.c):
                    if ccb.space is the space arg, space_switch to
                    the kernel space, within SPACE_LEAVE_MAX steps
                    of its own (vm/space_switch_masked.lean). For
                    the emitted space_evict, which empties a
                    space's set before its destroy, since a CPU
                    keeps a user root it loaded lazily (hal/user.c)
                    while it runs kernel threads.

The stop is its own vector (VECTOR_STOP), not a mailbox request: its
stub halts with interrupts masked and never acknowledges. The HAL's
TLB primitives (tlb_flush_local, space_switch, tlb_unmap_fence; the
cross-call over a CPU set) are specified on the generalized TLB of
vm/tlb.lean and vm/INVARIANTS.md ("Relies"); their trusted C is
hal/mmu.c, below, and the cross-call's protocol is proved
(concurrency/xcall2.lean and the modules beside it), its handlers
trusted.

What runs in interrupt context, enumerated, and what holds of it
(PLAN.md, x-tmpfs-busy). The stubs are the functions handed to
intr_register (hal/trap_glue.c, the interrupt table's one writer),
ten in all, including timer_handler, resched_handler, spurious_handler,
xcall_handler and stop_handler (hal/apic.c), serial_stub
(hal/serial.c), kbd_stub (hal/keyboard.c), net_stub and shared_stub
(devices/virtio/virtio_net.c) and blk_stub
(devices/virtio/virtio_blk.c).
The cross-call's handlers are the
enumeration above, reached through xcall_run's switch. In the
linked kernel they reach 28 functions in all, their own among them
(apic_eoi, apic_ipi_send, callout_tick_stub, handoff_post,
intr_disable, intr_set, sched_resched_stub, sched_stub_wake,
sched_tick, smp_send_resched, space_leave, thread_wake, tick_stub,
tlb_flush_local_run, wakelist_push, xcall_drain, xcall_run), with
no indirect call but that switch: tools/stubcheck.py finds it so at
every build, from the object code and the linker's map, and fails
if any of them is an adaptive lock's acquire or release, a block,
or a function of an object under files/; it does the same from the
scheduler's pass (schedule, sched_irq_exit), where panic is the
one cut (tools/stubcheck.allow). The stubs' and the emitted
handler's programs are proved to name no lock and nothing of the
file layer (files/unmasked.lean, `*_clean`). Read, not checked:
that the hardware enters only through the interrupt table (hal/
idt.c, entry.S) and that intr_dispatch calls the table's entry for
the vector (emitted, hal/trap.lean); a fault's handler
(user_fault, uaccess_fixup) is not a stub and is not among the
roots (the root INVARIANTS.md, "Kernel-mode faults").

Architecture-specific facts relied on by code in this directory. Each
is an axiom of some model under arch/x86_64/; the model that uses it is
named. (Intel SDM references are to volume 2 for instructions, volume
3 for the interrupt mechanism.)

  CLI clears RFLAGS.IF.                           hal/intr.lean: cli
  STI sets RFLAGS.IF, effective after the next
    instruction.                                  hal/intr.lean: sti
  PUSHFQ pushes RFLAGS; bit 9 is IF.              hal/intr.lean: readIF
  An interrupt is taken only when IF is set. The
    handler returns by IRET, which restores the
    RFLAGS image saved at entry, so IF after the
    interrupt equals IF before it.                hal/intr.lean: tick
  Interrupt entry and exit preserve the
    interrupted code's registers and stack. This
    is a Rely on hal/entry, not a hardware fact.  hal/intr.lean: tick
  A CPU may cache, at any time, any translation
    or paging-structure entry reachable by a walk
    from the table CR3 names, through entries in
    memory or already in its caches, and may use
    a cached entry until it is invalidated (Intel
    SDM vol. 3, 4.10). The model's per-CPU set is
    a superset of what the hardware holds.        vm/tlb.lean: fill
  INVLPG invalidates the TLB entry for its page,
    global or not, and every paging-structure-
    cache entry on its path (4.10.4.1). A flush of
    a range is INVLPG per page or, above a
    threshold, a CR3 reload plus the global
    pages' INVLPGs.                               vm/tlb.lean: ack
  MOV to CR3 invalidates every non-global TLB
    entry and every paging-structure-cache entry
    (4.10.4.1; the model keeps global-path
    structure entries, a superset) and is
    serializing (9.3): stores before it are
    visible to every CPU before any walk from the
    new table.                                    vm/tlb.lean: join, load
  MFENCE orders a store before a later load of
    another location (the initiator's PTE write
    before its read of the CPU set).              vm/tlb.lean: unmap, snapshot
  A locked read-modify-write (LOCK OR) is a full
    barrier: the CPU-set bit it sets is visible
    to every CPU before any later instruction of
    this one, the MOV to CR3 included.            vm/tlb.lean: join
  An aligned 8-byte store is seen whole by a
    page walk on any CPU: an entry reads as the
    old word or the new one.                      vm/tlb.lean: map, unmap
  A not-present entry is never cached. NEW
    2026-11-16 (PLAN.md, m5b); not yet put to the
    owner. A walk that reads a paging-structure
    entry with P clear stops there with a page
    fault and caches nothing for it: no TLB entry
    for the page and no paging-structure-cache
    entry made from that entry (the processor
    caches a translation, or a structure entry,
    only when P is 1 in every entry the walk
    used: Intel SDM vol. 3, 4.10.2.3 and
    4.10.3.1). So a software change of an entry
    from not present to present needs no
    invalidation (4.10.4.3), and with P clear
    every other bit of the word is software's
    (4.5: ignored by the walk). Section numbers
    from memory, as the lines below; to be
    verified against the text. The model's
    `fill` caches only what a walk finds in the
    tables, so an entry it holds as empty (an
    untouched page's word, PTE_LAZY) or as
    unreadable (PTE_KEPT) yields no pair. What
    this line does not speak of: a processor's
    speculative use of a not-present entry's
    address bits (L1TF); an untouched word's
    are bits 12 to 14 at most, a low frame
    number, and the tree states nothing of
    speculation.                                  vm/tlb.lean: fill;
                                                  vm/tlb_untouched.lean
  Page walks and the store buffer. Three lines,
    NEW 2026-11-11. All three were answered by
    the owner on 2026-11-12, from knowledge of
    the hardware and not from a reading of the
    SDM's text. The SDM was not at hand when
    they were written, so the section numbers
    are cited from memory and are still to be
    verified:
    (a) A page walk reads paging-structure
    entries from memory or from its own CPU's
    paging-structure caches, never from another
    CPU's store buffer. This is "Memory model"
    above (a buffered store is invisible to other
    CPUs) applied to the walker; believed implicit
    in SDM vol. 3, 4.10.2 and 4.10.3, which speak
    of entries "in memory". CONFIRMED by the
    owner (2026-11-12): the hardware walker does
    not fetch out of store buffers.               vm/kva_walk_tso.lean: fill
    (b) A page walk does not read its own CPU's
    store buffer either: the model fills from
    memory alone. If a processor's walker does
    forward from the buffer, a CPU could cache a
    mapping it has stored and not yet drained,
    for which the model has no step. Not known
    to be stated in the SDM either way; 4.10.4.3
    (a new mapping needs no invalidation) is the
    nearest text. For a clear the model's choice
    is the adverse one. The owner (2026-11-12)
    believes the model's choice is the
    hardware's, the local CPU's buffer being
    unexamined too, and that software can hardly
    observe the difference either way: INVLPG
    and a write of CR3 are both write fences
    (serializing, 9.3), so every invalidation
    this kernel makes drains the buffer first.
    Held as the owner's belief, not as checked.   vm/kva_walk_tso.lean: fill
    (c) The walker's accessed and dirty updates
    are locked read-modify-writes of the entry
    that set those bits only (SDM vol. 3, 4.8),
    made to an entry the walk read present, and
    atomic against a concurrent clear: the walker
    does not set a bit in an entry a clear has
    emptied, so it cannot resurrect a cleared
    entry or change an entry's frame or presence.
    The kernel's entry words carry no state in
    those bits (a rewrite drops them). The model
    has no hardware write to an entry at all; this
    line is why. No theorem can carry it as a
    hypothesis until the model's entries have the
    bits. CONFIRMED by the owner (2026-11-12):
    the accessed and dirty bits behave as this
    line expects.                                 vm/kva_walk_tso.lean (no step)
  Clearing CR4.PGE and setting it again
    invalidates every TLB and paging-structure
    entry, global ones included (4.10.4.1).       vm/tlb.lean: evict
  A page-table entry with bit 63 set is
    non-executable once EFER.NXE is set; before,
    the bit is reserved and a walk faults.        hal/mmu.c: enable_features
  With CR4.PGE set, an entry with bit 8 is global
    and survives a MOV to CR3 (4.10.2.4). The
    model treats every kernel-half pair as global
    whether or not the bit is set: a superset.    vm/tlb.lean: load
  With CR4.SMEP set, an instruction fetch at CPL 0
    from a page whose walk has US set in every
    entry faults (4.6.1); with CR4.SMAP set, a
    data access at CPL 0 to such a page faults
    unless RFLAGS.AC is set, and STAC and CLAC set
    and clear AC at CPL 0 (4.6.1; CPUID.07H:EBX
    bits 7 and 20 report them).                   hal/uaccess_site.S: the sites
  REP MOVSB with rcx = 0 moves nothing; otherwise
    an iteration reads the byte at rsi, writes it
    at rdi, advances both and drops rcx, and a
    fault is taken between iterations: rip at the
    instruction, rcx, rsi and rdi as the faulting
    iteration found them (SDM vol. 2, REP). A
    page fault's CR2 is the address accessed; an
    address that is not canonical raises #GP
    instead (vol. 3, 6.15).                       hal/uaccess.lean: Step, Acc
  SYSCALL loads CS and SS from IA32_STAR[47:32],
    rip from IA32_LSTAR, rcx with the next rip,
    r11 with RFLAGS, clears the RFLAGS bits in
    IA32_FMASK, and changes no other register and
    not rsp (SDM vol. 2, SYSCALL). SYSRETQ loads
    rip from rcx, RFLAGS from r11, CS and SS from
    IA32_STAR[63:48] + 16 and + 8. CS gets RPL 3.
    SS gets RPL 3 if IA32_STAR[49:48] is 3, and
    nothing is assumed of its RPL otherwise: Intel
    forces 3 (SDM vol. 2, SYSRET), AMD loads the
    sum as it is (APM vol. 3, SYSRET).            hal/user_entry.S, hal/user.c
  SWAPGS exchanges IA32_GS_BASE and
    IA32_KERNEL_GS_BASE (SDM vol. 2, SWAPGS).      hal/user_entry.S, entry.S
  An interrupt or exception taken at CPL 3 loads
    rsp from the TSS's rsp0 before pushing the
    frame (vol. 3, 6.14.2); one taken at CPL 0
    pushes on the current stack (the IST case
    apart). IRETQ to a frame whose cs has RPL 3
    loads rsp and ss from the frame and returns
    to CPL 3 (vol. 3, 6.14.3).                    hal/entry.S, hal/user.c
  A fault taken at CPL 3 pushes a frame whose cs
    has RPL 3; CR2 holds the faulting address of a
    page fault until the next page fault.         hal/trap.c, hal/user.c
  RDSEED and RDRAND exist where CPUID says so:
    CPUID.(EAX=07H,ECX=0):EBX bit 18 and
    CPUID.01H:ECX bit 30 (SDM vol. 2, CPUID).     hal/rdseed.c
  RDSEED r64 (RDRAND r64) sets CF when r64 holds
    a valid word of the entropy conditioner (of
    the DRBG it seeds) and clears CF, with r64
    zero, when none was ready (SDM vol. 2,
    RDSEED, RDRAND). NEW 2026-11-15 (PLAN.md,
    n1g; the owner's Q4 of n1a): a valid word is
    unpredictable to user programs, whatever
    they have seen of earlier words; on real
    hardware a belief about the part, not a fact
    of the manual. Neither is guaranteed to
    answer: RDSEED may say "no data" while the
    conditioner refills, so hal/rdseed.c tries
    RDSEED_TRIES = 1024 times (RDRAND
    RDRAND_TRIES = 10), a pause between, and
    reports failure.                              hal/rdseed.c; random/drbg.lean
                                                  (not a model's axiom: the
                                                  unpredictability is what no
                                                  theorem there states)

Trusted code in this directory. Each entry is not proved; what it
establishes is taken as an axiom by everything that runs after it.

  boot/boot.S. Entered per the multiboot1 handoff (32-bit protected
    mode, paging off, eax = magic, ebx = info). On calling
    start_kernel: long mode; CS is a flat 64-bit code segment and the
    data segments are flat; the first 1GB of physical memory is mapped
    at 0 and at KERNEL_VMA with 2MB pages, writable, cached; .bss is
    zero; rsp is in a 16KB boot stack; interrupts are masked; the GDT
    base is a physical address (valid only while the identity map
    stays). Arguments are the magic and the info pointer, zero-extended.
  boot/kernel.ld and boot/layout.h. The kernel is linked at
    KERNEL_VMA + KERNEL_LMA and loaded at KERNEL_LMA. The multiboot
    header is the first bytes of the flat image.
  hal/portio_prims.h. outb writes a byte to an I/O port, inb reads one;
    both are ordered with respect to surrounding memory accesses
    (Intel SDM: OUT, IN).
  hal/cpu_prims.h. hlt stops the CPU until the next unmasked interrupt
    and, with interrupts masked, forever (HLT). pause has no
    architectural effect (PAUSE).
  hal/serial.c. The device at I/O port 0x3F8 is a 16550 UART; a byte
    written to its data register when LSR bit 5 is set is transmitted;
    a byte received is readable from the data register while LSR bit
    0 is set, from a 16-byte FIFO (FCR bit 0), and with IER bit 0 set
    the UART asserts its interrupt line (ISA IRQ 4) while a received
    byte waits, dropping it once the register is empty, so data that
    arrives after a drain raises the line again. serial_rx_init
    routes the line through the I/O APIC to the calling CPU on
    VECTOR_SERIAL, whose stub is handoff_post to the serial interrupt
    thread (pinned to that CPU, as time/handoff.lean needs: the
    thread is made and the line routed with preemption off between,
    so "that CPU" is one; PEB-1167, by reading) and
    apic_eoi, and reads no register; the thread's drain reads the
    data register while LSR bit 0 is set and hands each byte to the
    terminal (devices/tty/tty.c). Neither the stub nor the thread
    takes a lock a stub may not (the thread takes the terminal's
    adaptive lock, as a thread may).
  hal/keyboard.c. The 8042 PS/2 controller has a data port at I/O
    0x60 and a status port at 0x64; status bit 0 (the output buffer
    full flag) is set while a byte waits in the data port, and the
    controller asserts ISA IRQ 1 while it is set, so a scan code that
    arrives after a drain raises the line again. The bytes are scan
    code set 1 (the controller translates the keyboard's set 2 by
    default). keyboard_init routes IRQ 1 through the I/O APIC to the
    calling CPU on VECTOR_KEYBOARD, whose stub is handoff_post to the
    keyboard interrupt thread (pinned, made and routed in one
    stretch with preemption off, as the serial's) and apic_eoi,
    reading no register; the thread's drain reads the data port while
    status bit 0 is set, translates each scan code (keyboard_decode,
    a pure function of the code and the decoder's state: shift, caps
    lock, an 0xE0 prefix just seen) to at most KEYBOARD_SEQ_MAX bytes
    and hands them in order to the terminal (devices/tty/tty.c).
    Trusted of the keyboard: a make code 0x01..0x58, its break the
    make code with bit 7 set; an extended key is 0xE0 then its code
    (arrows 0x48, 0x50, 0x4D, 0x4B; Home 0x47, Insert 0x52, Delete
    0x53, End 0x4F, Page Up 0x49, Page Down 0x51; keypad Enter 0x1C
    and slash 0x35; right Ctrl 0x1D and Alt 0x38), and 0xE0 then a
    shift's make or break (0x2A, 0x36, 0xAA, 0xB6) is a "fake shift"
    the controller adds, not a key; without the prefix the numeric
    keypad is 0x47..0x53 with 0x37, 0x4A and 0x4E. Trusted of the
    terminal's reader: the bytes are the Linux console's in its
    default mode, US layout, NumLock off (ESC [ A..D for the arrows,
    ESC [ 1..6 ~ for Home, Insert, Delete, End, Page Up, Page Down,
    the keypad's keys those of the same legend). Neither the stub nor
    the thread takes a lock a stub may not.
  hal/ioapic.c. The I/O APIC's registers are at physical 0xFEC00000
    (IOREGSEL at 0x00, IOWIN at 0x10; the version register's bits
    16..23 give the redirection entries less one); a redirection
    entry (registers 0x10 + 2n and 0x11 + 2n) with delivery mode 0,
    physical destination mode, edge trigger, active high and bit 16
    clear sends global interrupt n as the vector in bits 0..7 to the
    local APIC whose id is bits 56..63 (an 8-bit id: this kernel's
    CPUs are below 256 and no interrupt remapping is on). The machine
    routes ISA IRQ n as global interrupt n for the lines this kernel
    uses (IRQ 4; no ACPI override is read). The page is mapped
    uncached (PCD and PWT) at a page of the kernel virtual area by a
    write of its entry, the HAL's own mapping outside vm/kva.lean's
    accounting, made once at boot and never unmapped; a write to a
    register through it is not cached and reaches the device in
    program order with the next. The legacy PICs stay masked, so a
    line arrives through the I/O APIC or not at all.
  hal/rtc.c. The CMOS real-time clock is an MC146818 at I/O ports
    0x70 (index) and 0x71 (data): registers 0x00, 0x02, 0x04, 0x07,
    0x08 and 0x09 hold the seconds, minutes, hours, day of the month,
    month and year of the century of UTC, in BCD unless bit 2 of
    register 0x0B is set, the hours 12-hour with bit 7 the afternoon
    unless its bit 1 is set; bit 7 of register 0x0A (UIP) is set from
    at most RTC_UIP_MAX before each second's update until it ends, and
    while it is clear no field changes before it is set again. So
    six fields read after UIP is seen clear are of one second unless
    an update began among the reads, and two such readings that agree
    are of one second. The century is 2000 (no register is read for
    it). rtc_read_epoch's loop ends: the clock updates once a second,
    so readings disagree only across an update, and the UIP wait ends
    within RTC_UIP_MAX. It runs once, from start_kernel on the boot
    CPU with interrupts masked, before smp_start, so no other CPU
    touches the ports; bit 7 of the index (the NMI mask) is left
    clear. Its result, epoch_seconds of the bytes (time/epoch.c,
    emitted from time/epoch.lean: POSIX's seconds of a valid date of
    2000 to 2099, `epoch_calendar`), is stored in boot_epoch, which
    nothing writes again; the other CPUs, started after, read it as
    written (the startup IPIs follow the store in program order on
    the boot CPU, and x86 orders stores; trusted with hal/smp.c).
  hal/rdseed.c. cpu_has_rdseed and cpu_has_rdrand read the CPUID
    bits above; rdseed64 and rdrand64 execute the instruction until
    it sets the carry flag, at most RDSEED_TRIES (RDRAND_TRIES)
    times, and return the word with true, or zero with false. Called
    only where the CPUID bit is set (random/random_glue.c), on any
    CPU, with any lock held or none: the instructions have no state
    the kernel shares.
  random/random_glue.c. Trusted C, the generator's glue
    (random/INVARIANTS.md). random_init, once from start_kernel on
    the boot CPU before smp_start and before any user program: the
    emitted chacha20_block run on RFC 8439's 2.3.2 vector, a panic
    unless it gives the RFC's sixteen words; the source chosen,
    RDSEED if CPUID has it and it answers, else RDRAND likewise,
    else the time stamp counter with a printed warning; the key
    seeded by random_reseed from eight words of it. random_bytes(buf,
    n), n at most RANDOM_REQUEST_MAX, panicking above: one
    random_request of (n + 63) / 64 blocks into a stack buffer, with
    a stack array for the request number it is given (no secret, not
    wiped; since 2026-11-16, PLAN.md r1, where it was random_take and
    random_blocks), the first n bytes of the buffer to buf (x86 stores
    a word little-endian, RFC 8439's serialization), the buffer
    zeroed, and a reseed when random_request returned 1; a word the
    source does not give at a reseed is zero. random_bytes returns
    before its caller copies to the user, so a copy that faults
    finds the request's key copies already wiped. The words of
    the copies are zeroed by the emitted functions and by the glue,
    each followed by RANDOM_WIPED (random/random.h), an empty asm
    with the array as input and a memory clobber, which keeps the
    compiler from dropping the stores as dead; registers and spilled
    temporaries the compiler made of them are not wiped.
  devices/pci/pci.c and devices/pci/pci_prims.h (NEW 2026-11-15,
    n1h). outw and outl write 16 and 32 bits to an I/O port, inw and
    inl read them, each the one instruction, ordered with respect to
    surrounding memory accesses as outb and inb are (Intel SDM: OUT,
    IN). The machine's PCI host bridge implements configuration
    mechanism 1 (PCI Local Bus 3.0, 3.2.2.3.2): a 32-bit write to port
    0xCF8 of a word with bit 31 set, the bus in bits 23..16, the
    device in 15..11, the function in 10..8 and the dword in 7..2
    (bits 30..24 and 1..0 clear; the word is pci_cfg_addr,
    devices/pci/pci.lean) selects that dword of that function's
    configuration space, and until 0xCF8 is written again an access
    of 1, 2 or 4 bytes at port 0xCFC plus k (k aligned to the size,
    pci_cfg_port) reads or writes bytes k.. of the dword; a function
    that is absent reads all ones and ignores writes. Of the space
    (PCI 3.0, 6.1, 6.2.5, 6.7): the vendor id at 0x00 (0xFFFF none),
    device 0x02, command 0x04 (bit 0 I/O and bit 1 memory decoding),
    status 0x06 (bit 4 a capability list), class 0x0B, subclass 0x0A,
    header type 0x0E (bits 6..0 the type, bit 7 of function 0 more
    functions than 0), six BARs from 0x10 in type 0 and two in type 1,
    the secondary bus at 0x19 in type 1, the capability pointer at
    0x34 in types 0 and 1 (each entry an id byte then the next
    entry's offset, low two bits reserved, below 0x40 ending it), the
    interrupt line and pin at 0x3C and 0x3D as the firmware left
    them. A BAR's bit 0 says I/O, bits 2..1 of a memory BAR its width
    (00 32 bits, 10 64 bits with the next BAR its high word), and
    with its decoding off a BAR written all ones reads back ones in
    exactly its writable address bits, which are bits k and up of the
    register (of the pair) for a region of 2^k bytes, an I/O BAR's
    bits 16 and up possibly reading zero instead; the BAR's value
    written back restores it. A device decodes nothing of a BAR while
    its command register's decoding bits are clear, and clearing
    them and setting them back has no other effect. pci_scan runs
    once, from start_kernel on the boot CPU after smp_start and
    before the first thread is created, while the other CPUs idle
    and touch no PCI register; every access, then and after, is
    under pci_cfg_lock, so an address write and its data access are
    never separated by another CPU's. The table it writes is read
    only by threads created after (x86 orders the boot CPU's stores,
    the scan's before the thread's publication). It writes no register but the command
    register (its other bits written back as read) and the BARs
    (each written back), maps nothing and routes no interrupt.
  devices/virtio/ (NEW 2026-11-16, n1i): virtio_pci.c, virtq_glue.c,
    virtio_net.c, virtio.h's register accessors and hal/ioapic.c's
    ioapic_route_level. Trusted C, and trusted of the device: the
    function with vendor 0x1af4 and device 0x1041 or 0x1000 is a
    virtio 1.x network device whose modern interface is as the
    specification says, in the ten numbered facts of
    devices/virtio/INVARIANTS.md ("Assumed of the device"), each
    quoted there: its vendor capabilities locate the common, notify,
    ISR and device configuration structures in a memory BAR, with
    the fields at the offsets of devices/virtio/virtio.h; a write of
    0 to the status resets it and the status bits written in order
    (ACKNOWLEDGE, DRIVER, FEATURES_OK after the features, DRIVER_OK
    after the queues) bring it up; with only VERSION_1 and MAC
    accepted it uses no offload, no mergeable buffers and no control
    queue, and its MAC address is the device configuration's first
    six bytes; queue 0 receives and queue 1 transmits, each of the
    size and at the three physical addresses written for it; a
    write of a queue's index to its notify address tells the device
    of new buffers; with MSI-X disabled it raises its INTx line when
    it has used a buffer and a read of the ISR status lowers it. Of
    each queue the device keeps the contract of
    devices/virtio/virtq.lean (`Dev`), which is what
    devices/virtio/virtq_thm.lean's theorems are proved against: it
    reads a descriptor only after the available index covers it,
    writes only into buffers offered as device-writable and at most
    their length, writes a used entry before raising the used index,
    and returns each offered head exactly once. A DEVICE THAT BREAKS
    ITS CONTRACT IS NOT CONTAINED: bus mastering is on and the
    machine has no IOMMU, so the device can read and write any
    physical memory, the kernel's text, page tables and every
    process's pages included; against a device that at least leaves
    the driver's own words alone the queue's accounting and its
    indexes stay sound (virtq_inv.lean, pinv_reachH, index_safe),
    and nothing else is claimed. Of the machine: the function's
    interrupt line register names the I/O APIC input its INTx pin
    drives (QEMU's pc machine routes the PIIX's PIRQs as the
    firmware set them; no ACPI table is read), level-triggered,
    active high, shared only with another driven virtio function
    or a device that never asserts it (QEMU's
    e1000, if present, shares the line and is left reset, its
    interrupts masked); a redirection entry with bit 15 set delivers
    the vector while the line is high and remote-IRR is clear, and
    the local APIC's EOI clears remote-IRR. The BAR is mapped
    uncached at a run of the kernel virtual area by writes of its
    entries under kva_lock, the HAL's kind of mapping (not RAM, no
    frame of the allocator, made once, never unmapped), and a
    register access through it is one access of its width, in
    program order. Of the C, by reading: virtio_net_probe and
    virtio_net_init run once, in the boot's vmtest thread;
    virtq_init leaves a queue as virtq_thm.lean's `Start` says
    (every descriptor free and on the stack, the areas zeroed, each
    buffer a frame of its own from frame_alloc, owner
    FRAME_OWNER_VIRTIO, never freed while the device runs); every
    call of virtq_alloc, virtq_free, virtq_offer and virtq_reap is
    under that queue's virtq_lock with a descriptor the caller
    holds, and a buffer is read or written only while its
    descriptor is held; the network thread is pinned to the CPU the
    line is routed to (time/handoff.lean's condition) and its stub
    follows net_stub.lean, including a second ISR read if shared.
    Neither the stub nor the thread
    takes a lock a stub may not (the thread takes the virtq locks
    and a sleep-queue lock, as a thread may).
  devices/virtio/virtio_blk.c and the common virtio_pci.c setup.
    Assume modern 1af4:1042 follows the transport rules above and
    virtio 1.x section 5.2 for capacity, RO, BLK_SIZE, FLUSH and
    chain completion. The boot thread probes once before network
    setup and starts queue zero before init. Read at most 1000
    generation snapshots and bound notify stores within the BAR.
    Trust the header and NEXT links, direction, used length and
    DMA ordering of the two reserved tail slots as detailed in
    devices/virtio/INVARIANTS.md. The single-buffer theorem covers
    no tail DMA. The driver reuses the emitted queue for allocation,
    publication and reap, with at most two allocs, one offer or one
    reap per core section. One adaptive lock serializes each chunk
    and its read-modify-write or a flush. Wait at most 10000 ticks
    per request, then retire the queue with its frames pinned.
    virtio_route pins each worker before routing its interrupt.
    A shared line uses one worker for both devices. A dedicated
    block line uses vector 37. Both stubs match blockHandler by
    reading. Only the worker takes the sleep queue lock to wake.
  hal/vga.c. Physical 0xB8000 is an 80x25 array of (character,
    attribute) byte pairs that the text-mode display shows, accepting
    aligned 64-bit stores (four cells) as well as 16-bit cell stores;
    ports 0x3D4/0x3D5 are the CRT controller's index and data
    registers. vga.c mirrors 0xB8000 in a RAM shadow (8-byte aligned
    union of 2000 uint16_t cells and 500 uint64_t qwords): each
    printing character writes both shadow and 0xB8000; scroll() shifts
    shadow in RAM and flushes all 500 qwords to 0xB8000 with zero VGA
    MMIO reads, setting row = VGA_ROWS - 1 only after a compiler
    barrier past the flush; vga_putc() does not touch the CRTC cursor.
    move_cursor() writes all four 0x3D4/0x3D5 ports in vga_init() and
    in vga_flush() (registered with console_register and called once
    per write by console_flush() at the end of vprintk() and
    console_write(), under console_lock on normal paths and unlocked
    on panic). On panic (printk_nolock / vprintk after
    smp_stop_others(), taking no lock), both vga_putc() and
    vga_flush() clamp col and row on entry (wrapping col >= VGA_COLS
    and re-scrolling/flushing if row >= VGA_ROWS), so stopping another
    CPU at any instruction of vga_putc(), scroll() or vga_flush()
    never indexes past shadow or 0xB8000, leaves the panic line
    written directly to 0xB8000, and leaves the CRTC cursor consistent.
  hal/entry.S. On any interrupt or exception, the CPU pushes ss, rsp,
    rflags, cs, rip and, for the vectors of hal/entry.lean's
    `hasErr`, an error code, and starts the vector's stub (SDM vol.
    3, 6.14; `deliver` in the model). The text is not trusted since
    2026-11-12: entry.S is emitted from hal/entry.lean (by
    entry_gen.lean) and held to it by hal/Makefile's check, and the
    bytes it assembles to are the ones the hand-written file gave.
    Proved of the program on a machine whose kernel stack is a list
    of words: at the call of intr_dispatch the stack's first
    twenty-two words are struct trap_frame (hal/trap.h) of the
    interrupted context with the vector and the error code, 0 where
    the CPU pushed none, and rdi is their address; an entry whose
    frame's cs is not ring 0's has executed SWAPGS first, so %gs is
    this CPU's CCB as in every other kernel context, and CLAC when
    SMAP is on, so a user that set AC gets no supervisor access
    (frame_built). A delivery from ring 0 whose dispatch leaves a
    frame of ring 0 resumes the context that frame names, GS and the
    interrupted stack as they were, having called intr_dispatch and
    sched_irq_exit and nothing else (kernel_path); so a handler that
    leaves the frame alone resumes the interrupted context exactly,
    every register, rflags and rsp (entry_exit: the HAL "entry and
    exit" guarantee, and what the model in hal/intr.lean relies on
    when it says an interrupt changes nothing but a count), and a
    page fault whose dispatch writes a landing to the frame's rip
    resumes at the landing with the registers, rflags and rsp of the
    fault (fault_lands: hal/uaccess.lean's `trap`). A delivery from
    ring 3 whose dispatch leaves a frame of ring 3 calls
    user_return_prepare(frame) (hal/user.c) after sched_irq_exit and
    executes SWAPGS before iretq (user_path). Trusted, and built
    into the model's step: that each of the three C callees writes
    only the frame it is handed or its own stack below it and
    returns with rsp where it was (sched_irq_exit may switch
    threads, and returns on this stack when this one runs again);
    the printer's thirteen mnemonics; that the stack is 16-byte
    aligned at each call (the CPU aligns before its five words; 48
    bytes with the error code and 128 for the vector and fifteen
    registers); and that the IDT sends vector v to stub v (hal/idt.c,
    from the table the printer emits). hal/user_entry.S's
    user_enter joins this path at intr_return_user with a frame it
    built. The exit path is masked throughout: every gate is an
    interrupt gate and intr_dispatch returns masked (a ring-3
    fault's handler unmasks and never returns).
  hal/gdt.c. After gdt_init, CS is a flat 64-bit code segment and
    DS/ES/SS a flat data segment, both at a virtual address; FS and GS
    are null. (LGDT; far return reloads CS.) Descriptors 3 and 4 are
    the user data and code segments, flat, DPL 3, in the order SYSRET
    wants (data at IA32_STAR[63:48] + 8, code at + 16, the base 0x13
    having RPL 3): USER_SS 0x1b and USER_CS 0x23 (hal/user.h). tss_init_cpu gives each
    CPU a 64-bit TSS (a 16-byte system descriptor of type 9 in the
    shared GDT, two entries per CPU from descriptor 5, loaded by LTR,
    which marks the
    descriptor busy, so no two CPUs may share one) whose IST1 is the
    top of a per-CPU DF_STACK_SIZE stack. On delivery through a gate
    whose IST field is n, the CPU loads RSP from the TSS's ISTn before
    pushing the frame, whatever the privilege change (SDM vol. 3,
    6.14.5). tss_set_rsp0 writes this CPU's rsp0, the stack an entry
    from ring 3 lands on; hal/user.c sets it on every return to ring 3.
  hal/idt.c. After idt_init, every vector 0..255 is an interrupt gate
    at DPL 0 to its stub in entry.S, so entry masks interrupts
    (LIDT; Intel SDM vol. 3, interrupt gates clear IF). Vector 8, the
    double fault, has IST 1: a kernel-mode page fault whose frame
    cannot be pushed (a stack overrun into its guard page) escalates
    to #DF, which then runs on the reserved stack and is printed and
    fatal rather than a triple fault. The frame it prints shows the
    faulting RSP, in the guard page.
  hal/cpu_prims.h. read_cr2 and read_cr3 return those registers;
    rdmsr and wrmsr read and write the named model-specific register
    (RDMSR, WRMSR); cpuid returns the four registers of the named leaf
    and subleaf (CPUID).
  hal/mmu_prims.h. write_cr3 loads a root (MOV CR3), invlpg
    invalidates one page (INVLPG), mfence is the fence (MFENCE),
    read_cr4 and write_cr4 move CR4; each with the semantics listed
    above.
  hal/mmu.c. mmu_init_boot builds the kernel root in static pages:
    top-level entry 511 maps physical 0..1 GB at KERNEL_VMA with
    2 MB global pages, executable (the image window, as boot.S had it
    but for the identity copy); entry 256 is the direct map, every
    physical page at PHYSMAP_BASE + its address with 2 MB global
    non-executable pages, one GB at boot and the rest from the boot
    allocator (mmu_physmap_extend, before any page above 1 GB is
    touched); entry 257 is the kernel virtual area, whose second-level
    table exists from boot and whose lower tables come from the frame
    allocator as mmu_kpte needs them (owner FRAME_OWNER_PT, zeroed
    before they are linked). No other kernel-half top-level entry is
    ever written, so a root made later by copying entries 256..511
    sees every kernel mapping change (PLAN.md, decision 4 of
    2026-11-02); mmu_root_init is that copy, with entries 0..255
    zero. Each CPU sets EFER.NXE and CR4.PGE, and CR4.SMEP and
    CR4.SMAP when CPUID.07H:EBX reports them (smep_enabled and
    smap_enabled say so; every CPU alike), and CR0.WP, before loading
    the root. With CR0.WP set a supervisor-mode write through an
    entry with RW clear takes a page fault as a user-mode one would
    (SDM vol. 3, 4.6.1): the walker's `Perm` of a word is then what
    binds ring 0 too, so the kernel's write to a read-only or
    copy-on-write user page happens only at a user-access site, where
    its fault lands (hal/user.c), and nowhere does a kernel
    instruction write through a read-only entry. The kernel's own
    image and direct map are mapped writable, so no kernel write
    depended on WP being clear. (New with copy-on-write,
    2026-11-12; CONFIRMED by the owner the same day: ring 0 still
    obeys read-only.) space_switch is not this file's since
    2026-11-16: it is emitted ("vm/space_switch.c", below), and what
    it uses of this file is kernel_cpus and, in mmu_prims.h, the
    root load. tlb_flush_local is
    INVLPG;
    tlb_flush_local_run is one INVLPG per page of the run, or
    tlb_flush_local_all past TLB_FLUSH_RUN_MAX pages (a flush of more
    than asked, which the model allows); tlb_flush_local_all
    toggles CR4.PGE; tlb_unmap_fence
    is MFENCE. pte_read and pte_write are one
    aligned load and store. The boot tables of boot.S are used only by
    the trampoline after mmu_init_boot; the identity map is gone.
    mmu_kpte's table creation (read the entry, take a frame, link it)
    is not atomic: its callers serialise under kva_lock (vm/kva.c is
    the one caller); it panics when no frame is to be had for a
    table ("mmu: no frame for a page table of the kernel virtual
    area"), which is reached at boot alone: mmu_kva_tables makes
    every table of the two stretches the area maps into after boot
    (the kernel stacks', vm/kstack.c's kstack_init; the descriptor
    tables' full storages', files/fd_alloc.c's fdtable_init), under
    kva_lock, so
    mmu_kpte of a page of either finds its tables and takes no
    frame; the other mappers of the area (the IOAPIC's page, the
    virtio BARs, the boot exercise's runs) map at boot. (New
    2026-11-16, m3: a stack or a descriptor table made on a
    clone's behalf in a slot never used before took a frame for
    its table and panicked when there was none.)
    A space's user half is walked two ways, each under the space's
    lock (vm/space.c and vm/space_vm.c are the callers). The walks
    that ask, mmu_upte_look, mmu_upte_seek and
    mmu_user_tables_missing, read entries and nothing else: they
    write no entry, take no frame, and answer "no entry" (NULL; a
    table counted missing) at the first absent table; mmu_upte_seek
    returns only a leaf entry it read as naming a frame
    (PTE_MAPPED) or as an untouched page's (PTE_LAZY, below;
    together PTE_HELD), moves its cursor past an absent entry's
    whole span, never past a mapped or untouched page of the range,
    and reads at most
    4 * PT_ENTRIES entries a call; mmu_user_tables_missing is the
    number of tables mmu_upte_make would make for the range's
    pages. The walk that makes, mmu_upte_make(S, va, spare): the
    tables above page va's leaf entry, at most three, each a frame
    off the spare chain or from the allocator (owner
    FRAME_OWNER_PT), zeroed before its entry is written, the entry
    a user-accessible non-leaf one (P, RW, US) so the leaf's own
    bits decide; it takes every frame it needs before it writes
    any entry, so on failure (false: a frame was wanted and none
    had) it has written nothing, made no table, and returned what
    it took to the allocator. mmu_upte(S, va), the emitted code's
    primitive, is the leaf entry of va after mmu_upte_make; it
    panics where that fails, and that is reached by no path from
    user space: its callers ask it for a page that is mapped (the
    unmap, the protect: the tables are there) or that the caller
    reserved before its space_map (vm/space.c, space_reserve), and
    a table once made is freed only by the destroy. (Corrected
    2026-11-16, m3: the line said mmu_upte's creation alone, with
    vm/space_vm.c the one caller; vm/space.c's lookups called it
    too, so asking about a page made its tables, and its panic
    for want of a frame was reached from munmap, mprotect, madvise
    and a page fault at an address never mapped.)
    The emitted space_switch's locked OR into S->cpus before the
    root load and locked AND out of the previous space's mask after
    it keep the masks equal to vm/space.lean's ghost sets (a CPU is
    in S's mask iff it has loaded S or is joining it; trusted: the
    two modules are two programs, and vm/space.lean has a switch as
    three exchanges of ghost words), and the mask read by
    space_vm.c's flush is a read of that word with acquire after
    MFENCE. mmu_user_free walks the root's user entries and frees
    every table page (zeroed first) to the frame allocator and gives
    up the mapping's reference to every leaf frame below them
    (frame_drop, memory_management/page_alloc/share.c: the frame is
    freed if no other space maps it), zeroing each entry as it goes; it is
    called with the space's set empty and under the space's lock, so
    nothing walks or edits the tables meanwhile, and it is
    vm/tlb.lean's `destroy` for the subtree below the root.
    An untouched page's leaf (hal/mmu.h, PTE_LAZY: bit 11 with P
    and KEPT clear, the page's permission code from bit 12; new
    2026-11-16, m5b) names no frame: mmu_user_free drops nothing
    for it and its word goes with its table's zeroing, the table
    being zeroed whole before it is freed.
    mmu_user_walk calls a function for every leaf of a root's user
    half that is present, kept or untouched (PTE_HELD), in address
    order, reading each entry once,
    under no lock; its caller (vm/space.c's fork) reads each entry
    again under the space's lock before acting on it, and the tables
    themselves are freed by the destroy, or when empty by a trim,
    which the walk's caller excludes: it holds the space's mm lock
    (proc/mm.c, mm_fork), and a trim runs under the same lock, one
    a space whatever groups share it (below, "proc/mm.c"; until
    m6 a lock a group, a trim only in a space of one group, and the
    fork's wait for a trim that began before its group joined).
    The empty tables (new 2026-11-16, PLAN.md, m3b; trusted, the
    emitted vm/space_vm.c's space_trim the one caller through
    vm/space_prims.h). mmu_utable_seek moves its cursor to the
    first page table at or after it below end, passing an absent
    entry's whole span in a step, and writes nothing; at most
    3 * PT_ENTRIES entries read a call. mmu_utables_detach(S, va,
    end, gone): for each page table whose span meets [va, end), it
    reads every word of the table and, only if all PT_ENTRIES are
    zero, writes zero to the entry above it (pte_write: one aligned
    store) and puts the table's frame on the chain *gone through
    frame->vnext; if the table above then reads all zero, the same
    for it, and for the one above that, and never the root. A word
    is zero only for an entry that is nothing: a mapped page's has
    P, a page's kept with no access PTE_KEPT, an untouched page's
    PTE_LAZY, a table's P, and every store of an entry in
    vm/space.c and vm/space_vm.c is of one of those or of zero. So
    a table with an entry of any kind is not detached. It frees
    nothing and flushes nothing: a CPU with the space loaded may
    hold a paging-structure entry for a detached table until the
    caller's cross-call, and the frames go back only after
    (vm/space_prims.h). Each is vm/tlb.lean's `unmap` of the
    table's entry, an empty subtree detached; vm/space.lean has it
    for one table below the root, and that the HAL's three levels
    and many tables are that step repeated is read. The caller
    holds the space's lock and bounds the range to SPACE_RUN_MAX
    page tables.
  vm/space.c: a space's root is a frame (owner FRAME_OWNER_PT) made a
    root by mmu_root_init, so its kernel half is the kernel's and its
    user half empty: tlb.lean's `create` and the `map` of the half's
    one table (space_create). space_half_free is mmu_user_free on the
    root; space_root_free, called after the lock's release, checks
    the user half is empty, zeroes the root and frees it and the
    object. Both are called by the emitted space_destroy alone.
    space_get takes a reference atomically (space_put, whose last
    evicts and destroys, and space_evict are emitted:
    "vm/space_switch.c", below).
    space_lookup reads a page's entry under the space's lock, by
    the walk that asks (mmu_upte_look: nothing written, FRAME_NONE
    where a table is absent), and reports a copy-on-write page as
    writable; space_next_mapped is the first mapped page of a
    range by mmu_upte_seek, a section of the lock a call, so at
    most 4 * PT_ENTRIES entry reads a section and at most one
    section more than the tables of the space under the range;
    space_unmap_pages goes from mapped page to mapped page by it.
    space_reserve(S, va, n) counts the range's missing tables (a
    section a GB), answers false at once, no frame taken, if they
    are more than the free frames as read under no lock (m5: a
    request that cannot be met does not first take the last
    frames), takes that many frames under no lock, and links
    them (mmu_upte_make, a section a page table's span): true with
    every table present, false with none made and no frame kept;
    a table present stays present (the destroy alone frees one),
    which is what lets a later space_map rely on it. Every mapper
    on a program's behalf reserves first and fails with ENOMEM on
    false: proc/sys.c's map_zero_pages, proc/exec.c's exec_stack_frame,
    and space_fork's page. A failed fork puts the half-made
    child and returns NULL. Any page narrowed to copy-on-write
    belongs to the parent alone again and becomes writable at
    its next write fault. space_fault,
    unmap_shared_run, space_protect_user and the fork's read of
    the parent's entry ask (mmu_upte_look) and make nothing.
    (New 2026-11-16, m3.) The zero frame (new here 2026-11-16, m5;
    until then proc/exec.c's): space_zero_frame makes one frame
    (owner FRAME_OWNER_ZERO, so a census of frames by owner does
    not count it a process's),
    zeroes it before it is published (a compare-and-swap of the one
    word; the loser frees its own, never shared) and returns it
    ever after; nothing writes it after its publication, and the
    kernel's reference to it (the allocation's one) is never
    dropped, so no mapping of it is sole and every write to a page
    that maps it goes by the copy-on-write fault's copy.
    Untouched pages (new 2026-11-16, m5b; vm/INVARIANTS.md, "The
    zero frame and anonymous memory"). space_map_zero(S, va, n,
    prot) makes the zero frame if it is not made and then writes,
    for each of n unmapped pages whose tables its caller reserved,
    the word PTE_LAZY | prot << PTE_LAZY_SHIFT by hand (pte_write
    under the space's lock, a section a page table; it panics on
    an entry that is not zero or has no table): a word with P
    clear, which the walker does not cache ("A not-present entry
    is never cached", above) and which tlb.lean holds as an empty
    entry, so the store is no step of the machine. (Until m5b it
    was frame_share of the zero frame and the emitted space_map,
    and no entry was written by hand.) Its callers:
    proc/sys.c's map_zero_pages and protection changes, under
    the space's mm lock (and sys_madvise's until m5c: now
    space_zero_run, below). Trusted of the by-hand
    stores of or over an untouched word, each in a section of the
    space's lock in which the entry is read first: the first
    touch in space_fault (a write: write_frame, a memset of the
    frame and a second section, both outside the first, then
    pte_write of space_word(frame, SPACE_PROT_W) if the entry
    still reads the word the first section read, else the frame
    freed and the fault answered again from the entry; a read:
    frame_share of the zero frame and pte_write of its word,
    copy-on-write for a writable page), each tlb.lean's `map` and
    owed no flush (vm/tlb_untouched.lean: untouched_uncached,
    map_noflush); space_protect_user's rewrite of the permission
    in the word and space_fork's copy of the word into the
    child's empty entry (no step of the machine: the entry is
    empty before and after); unmap_shared_run's clear, with no
    frame_drop for such an entry and with the fence and the
    cross-call left out when no entry the run cleared had P set
    (untouched_uncached, and unreadable_uncached for a kept one).
    Assumed: that these are every store over an untouched word
    (the emitted space_map, space_unmap_run and space_protect
    are called only on pages their callers found empty, or mapped
    on a frame, under the space's mm lock or in a space no thread
    has: vm/INVARIANTS.md lists them), and that a present entry
    is replaced by an untouched word only inside a section that
    flushes before it ends, so the lock's holder may take an
    untouched word as cached nowhere. space_first_writes and
    space_first_reads count the first touches, atomic words
    nothing but a test reads. The zero frame's share
    count is two 64-bit words that only grow (share.lean,
    "Assumptions": no wrap), one by each frame_share, the other by
    each frame_drop; the frame is never freed, so they are never
    made equal again and what bounds them is the calls ever made,
    below 2^64 for any machine's life (a share is a fork's work
    for a page or, since m5b, a first read's fault; at a billion
    a second, five hundred years), not the mappings standing,
    which the frames
    for page tables bound far lower. Read, not proved; were a word
    to wrap, frame_sole and frame_drop compare the two words for
    equality only, which stays right while the references
    standing are below 2^64. Copy-on-write
    (vm/INVARIANTS.md, "Copy-on-write") is five functions, four of
    which write user entries by hand, each in one section of the
    space's lock, each a protocol the emitted space_vm.c already runs
    and each trusted to be that protocol until space.lean emits it:
    space_fork's step for a page (if the entry is writable,
    pte_write of space_word(f, SPACE_PROT_COW), tlb_unmap_fence,
    xcall2(XCALL_TLB_FLUSH) over the space's mask: space_protect's
    narrowing; then frame_share; then, outside the section, the
    emitted space_map into the new space), which the caller runs
    under the source's mm lock so that no mapper of the source runs
    meanwhile (proc/mm.c, mm_fork); space_fault (a sole holder's
    copy-on-write entry rewritten writable by one pte_write, a
    widening; a sharer's entry cleared, fenced and flushed from the
    space's mask, then written to name a fresh frame holding a copy
    of the old one's bytes, and the old frame's reference dropped
    after the section: space_unmap_run's batch of one, then
    space_map's store; its answer is SPACE_FAULT_OK, or
    SPACE_FAULT_NO for a fault that is the program's, or, since m5,
    SPACE_FAULT_NOMEM when the write is allowed and frame_alloc
    gave no frame or USER_FRAME_RESERVE, above, kept it: then
    nothing was taken and no entry written, the section having
    only read); space_unmap_pages' step for a run of at most
    SPACE_RUN_MAX pages whose frames are shared or that are
    untouched (unmap_shared_run,
    m5; a batch of one until then: each mapped entry of the run
    cleared, one fence, one xcall2 over the run, and, after the
    section, a frame_drop for each entry cleared, the frames kept
    in a local array of SPACE_RUN_MAX; that is space_unmap_run's
    batch without its chain, and vm/cow.lean's unmapStep is the
    batch of one of it, so the run of more than one is read, not
    modelled; pages
    whose frames are the space's alone go through the emitted
    space_unmap_run, whose chain through frame->vnext a second
    mapper of the frame would race, and which one frame at two
    pages of a run, as the zero frame is, cannot be linked into
    twice); and space_protect_user, which, for a page that is
    not untouched, reads the
    entry and the frame's count and calls the emitted space_protect
    with SPACE_PROT_COW in place of SPACE_PROT_W for a shared frame;
    and space_zero_run (m5c), MADV_DONTNEED's replace of a run of at
    most SPACE_RUN_MAX pages by untouched pages (since m5b; by
    mappings of the zero frame until then), in one section: each
    mapped entry of the run that is not the zero frame's cleared,
    one fence, one xcall2 over the run (both left out if no entry
    cleared had P set), then for each cleared entry one pte_write
    of the untouched word with p, the page's own permission
    (SPACE_PROT_W for an entry that was copy-on-write), into the
    entry the clear emptied, and, after the section, a frame_drop
    of each old frame; the entries, frames and permissions kept in
    local arrays of SPACE_RUN_MAX. That is unmap_shared_run's batch
    and then a store tlb.lean does not see (the entry is empty
    before and after it), so no CPU holds the old frame's
    translation when the section ends, which is what lets the
    untouched word be taken as cached nowhere, and a thread that
    faults on a cleared entry waits for the lock in space_fault
    and finds the untouched page; read, not modelled, as
    unmap_shared_run's run is; and space_remap_zero (new
    2026-11-16, m5b), MAP_FIXED's replace, the same protocol with
    the caller's permission and over every entry of the range: a
    section ends at a page table's end or at SPACE_RUN_MAX
    mappings cleared; in it an entry that names a frame is cleared
    and kept in the locals, one that is zero or untouched is
    written the untouched word at once, then the fence and one
    xcall2 over the section's pages if a cleared entry had P set,
    the word into each cleared entry, and after the section a
    frame_drop of each old frame. It panics on a page with no
    table (its caller, proc/sys.c's mmap_fixed, reserves first).
    Assumed of them, beyond the protocols: that the frame's bytes do
    not change during the copy, the frame being writable in no space
    (every writable-to-copy-on-write narrowing flushed before a
    second mapping existed) and written by no kernel code through
    the direct map; and that frame_sole's yes, read under the
    space's lock, holds until the entry is rewritten, the frame's
    only mapping being this space's and a fork of this space taking
    the same lock for the page.
    The empty tables (new 2026-11-16, PLAN.md, m3b).
    space_trim_range(S, va, n), proc/sys.c's unmap_pages its one
    caller, after space_unmap_pages and under the same mm lock:
    from page table to page table by mmu_utable_seek, a section a
    call, and the emitted space_trim on each stretch of at most
    SPACE_RUN_MAX page tables that has one; it returns at once for
    a space with a second reference, which a space with a group
    never has (its mm holds the one: "proc/mm.c", below; until m6
    a space of two groups had two and kept its tables). So munmap,
    brk's shrink and
    mmap of PROT_NONE over mapped pages give back the tables they
    empty, and nothing else does: exec's own unmap, madvise and
    the fault path free no table, and a table reserved for a
    mapping that then failed stays, empty, until a trim of its
    range or the destroy. space_fork's walk needs no wait for a
    trim (it took and released S's lock once before the walk until
    m6): its caller holds the mm lock every trim's caller holds.
    The first write of an
    untouched page (fault_untouched) looks its entry up again after
    it retakes the lock and takes "no table" as "changed": until
    m3b its comment said the table could not have gone.
  vm/space_switch.c, emitted from vm/space_switch.lean (2026-11-16;
    PLAN.md, v7c2), and vm/space_switch_prims.h, trusted:
    space_switch, space_leave (XCALL_SPACE_LEAVE's handler),
    space_evict and space_put. Until then the four were trusted C
    (hal/mmu.c, xcall_handlers.c, vm/space.c) and the line here
    said that they were a model's steps. Proved of the text, an
    instruction a step, each CPU a thread level and an interrupt
    level (vm/space_switch_thm.lean; any number of CPUs up to
    MAX_CPUS): when space_evict(S) has returned, no CPU is in S's
    mask, has S's root in CR3 or S in ccb.space, or is inside a
    switch to or from S (`evicted`, `mask_empty`), and the
    destroy's check does not panic (`check_dead`); the switch's
    masked stretch ends within SPACE_SWITCH_MAX of its CPU's own
    steps and the handler within SPACE_LEAVE_MAX
    (vm/space_switch_masked.lean). space_switch is tlb.lean's join
    then load: the CPU's bit goes into kernel_cpus and the space's
    set by locked instructions, the root is loaded, and the bit
    leaves the previous space's set; ccb.space names the loaded
    space; the body is masked from its read of ccb.space to the
    leave, so no interrupt handler of its CPU runs inside a switch
    (v7b: unmasked, one did, and space_destroy_check panicked).
    What the theorems rest on, each trusted:
    (a) The primitives are the model's (space_switch_prims.h lists
        them): intr_disable and intr_set are the two ends of the
        pcs the discipline calls masked; MOV CR3 is the store of
        `cr3[me]`; a locked OR or AND of one bit of a mask is the
        exchange of one cell of `cpus`; me->space is this CPU's
        alone. this_ccb() is read before the mask where hal/mmu.c
        read it after: every caller has preemption off or
        interrupts masked (hal/mmu.h), so the CPU does not change
        between the two.
    (b) An interrupt is the discipline: a stub starts only where
        its thread level is outside the masked pcs, runs to its
        end, and the code under it does not move (HACKING.md,
        recipe 12). A waiting initiator's poll (xcall_poll: masked,
        at thread level) is to the model the stub running while
        the thread level stands at the wait's unmasked pcs.
    (c) The cross-call as its interface; the two programs are not
        joined. To the model, xcall(XCALL_SPACE_LEAVE, S, members)
        is: `owe` set for each member but the caller, the handler
        here if the caller is a member, and a wait until no target
        owes; a target's stub runs the handler and then clears
        `owe`. Of the emitted xcall.c that is three theorems of
        concurrency/xcall2.lean, with their x86-TSO forms in
        xcall2_tso.lean: a handler runs only where a counted
        mailbox owes its request a run, with the initiator's
        operation and arguments and the initiator inside its call
        (`run_owed`); a mailbox is counted once (`push_fresh`); an
        initiator outside its call has a request that no mailbox
        owes a run and no drain holds (`wait_covers`). That the
        handler's run comes before its acknowledgement is the
        order of xcall.c's drain. Not proved: that xcall2.lean's
        program, with this handler, refines the model's text.
    (d) The callers' proviso: no space_switch(S) is running or
        begins once the last space_put(S) has begun. The model has
        it as one thread a space, taken at the put and never given
        back. Of the C, by reading (proc's C is trusted): a
        thread's t->space is cleared when it leaves its group,
        under proc_lock, before the last leaver's put
        (proc/proc.c, v7f); exec gives its one thread the new
        space before it puts the old (proc/exec.c); and a switch
        is to the kernel space or to the current thread's
        t->space, a copy by a thread with none panicking
        (hal/user.c, below). The C's several threads of a space
        and its count are one thread in the model.
    (e) The count is a choice to the model: that the put which
        reads 1 is the last is the references' discipline
        (proc/INVARIANTS.md).
    (f) Sequential consistency. Of this text under x86-TSO: every
        write to a mask is a locked instruction and the root load
        serializes, so each drains the store buffer; the one plain
        store is me->space, read by its own CPU alone, at either
        level, through that CPU's one buffer; the eviction's read
        of the mask is a load of a word written by locked
        instructions only. That every x86-TSO run is therefore an
        SC run of the model is argued here, not proved:
        model/TSOIrq.lean's `share_sim` asks that a stub's first
        shared access drain, which xcall.c's stub does (its
        mailbox's exchange) and the model's plain load of `owe`
        does not, so the theorem waits on (c)'s join.
    (g) The mask off. That the unmasked text reaches the panic is
        a theorem of the protocol's first model
        (vm/space_evict.lean, `unmasked_refuted`,
        `unmasked_owes`), the simulator's search
        (vm/space_evict_sim.py) and v7's judge with the mask off
        (the tag judge/v7: PLAN.md, v7d), not a theorem of this
        text.
  vm/space_prims.h, the trusted parts of a space's user half whose
    protocol is the emitted vm/space_vm.c. space_word(f, prot) is
    frame_phys(f) | P | US with RW for SPACE_PROT_W and NX unless
    SPACE_PROT_X (both at once panics: W^X), or for SPACE_PROT_COW
    frame_phys(f) | P | US | COW | NX (PTE_COW, bit 10, a bit the
    walker ignores: read-only to the hardware, and the mark that a
    write fault on the page is copy-on-write's), or for SPACE_PROT_NONE
    frame_phys(f) | KEPT with P clear (PTE_KEPT, bit 9, a bit the
    walker ignores: the page is kept with no access, and the walker,
    seeing P clear, caches nothing for it and faults with the
    not-present code, which proc/signal.c turns into SEGV_ACCERR by
    asking the space), and space_frame(x) is the frame of (x &
    PTE_ADDR): inverses on mapped entries (P or KEPT set), so the
    model's identification of a mapped word with its frame holds.
    space_prot(x) is the code of a mapped word, NONE when P is clear,
    COW when PTE_COW is set,
    else (RW ? W : 0) | (NX ? 0 : X), the same bits as space_lookup's;
    mmu_user_free and mmu_user_walk treat a leaf with KEPT as a
    mapping (its frame is freed, forked, counted). The model carries
    a permission per word (tlb.lean's `Perm`: writable, executable,
    readable) as the entry's second half: the frame half is
    the model's `pte` word and the permission half its `prm` word,
    one word in the machine, so the emitted store of `e[0]` is a
    store of `prm` when the frame is unchanged (space_protect) and of
    `pte` when it is not (space_map). The relation of the HAL's
    encoding to `Perm` is proved, not assumed: vm/space_prot.lean's
    permOfWord_wordOf (the permission the walker gives the word
    space_word makes for prot, a write iff RW and a fetch iff not NX,
    is permOfProt prot), protOfWord_wordOf (space_prot inverts it),
    le_iff and takes_right_iff (for the codes space_word accepts,
    `old != prot && old != NONE && ((old != R && old != COW) || prot
    == NONE)` is
    exactly "the change takes a right away", the test of
    space_protect), floor_le (its first store, NONE, COW or
    read-only, is
    a narrowing) and wx (no accepted code is both writable and
    executable); what is assumed is the reading of the bits, P, US,
    RW, KEPT, COW and NX as mmu.h defines
    them and the walker as the architecture does, and that a frame's
    address has bits 0 to 11 and 63 clear (frame_phys). A rewrite
    of the permission of a present entry is one aligned 64-bit
    `__atomic_store_n` of space_word(f, prot') for the same frame f,
    which the page walker sees as the old word or the new (the
    pte_write fact above); the accessed and dirty bits the hardware
    may have set in the old word are dropped by it, which nothing
    here reads. Narrowing is not complete when the store is: the
    emitted space_protect then fences, flushes the page on every
    member of the space's set by xcall2 and returns only after
    (the shootdown, tlb.lean's narrow with the unmap protocol); a
    widening needs no flush, a CPU holding the smaller permission
    faults on its next use and the hardware re-walks before it
    reports the fault (SDM vol. 3, 4.10.4.3), and arch-independently
    the model's `fill` is the refill. The emitted entry accesses are
    relaxed `__atomic_load_n` and `__atomic_store_n` on `e[0]`, one
    aligned 64-bit access each, the record and the chain links plain
    assignments under the space's lock, but for the one load of
    space_unmap_run's loop body and of space_protect, which is
    space_entry(e) (CHANGED 2026-11-28, PLAN.md,
    x-space-entry-kinds, piece (a)): the same relaxed load of
    `e[0]`, its word answered by kind: 0 for an entry that is none,
    the word itself where PTE_MAPPED is set (P or KEPT: it names a
    frame), and SPACE_UNTOUCHED, which is PTE_LAZY, for every other
    word, an untouched page's whatever permission it carries, so
    that the emitted test `x == 0 || x == SPACE_UNTOUCHED` is "the
    entry names no frame" and space_frame and space_prot are
    applied to mapped words alone. A word with PTE_LAZY and P or
    KEPT, which nothing writes, is answered SPACE_UNTOUCHED too.
    The kinds by their bits, who writes each, and why they are
    exclusive and cover every word the kernel writes are in
    vm/INVARIANTS.md, "The kinds of an entry"; that space_entry
    answers by that table is run, not only read:
    test/space_kind/run.py compiles it for the host with
    space_word, space_prot, space_frame and lazy_word, unchanged,
    and checks every combination of bits 0 to 14 and 63 at four
    addresses and every word the kernel writes (vm/Makefile,
    check). Assumed, by reading: that the stores of a leaf entry
    are those the table names, and that the model's one
    load of `pte[e]`, an entry 0, the reserved value or a frame, is
    this call (the census sorts it as a call whose argument is the
    callee's by name and whose result the body writes; in
    tools/census.allow one `sym` line, the model's value being 1
    where the macro is bit 11).
    space_bad_unmap(x) and space_bad_protect(x) panic on that test,
    with one text for an entry that is none and another for one
    that is untouched; test/boot/run.sh judges the second of each
    (selftest=untouched-unmap, selftest=untouched-protect). With
    them the two emitted functions never take a word that names no
    frame for one that does, whatever their callers do; that no
    caller reaches the panic is still the callers' (proc/sys.c and
    vm/space.c, below; proc/mm_calls.lean). space_bad_map,
    space_bad_unmap, space_bad_protect and space_bad_run panic on
    paths the model proves dead for pages with one owner, a page
    mapped for the protect and for the batch, and batches within
    SPACE_RUN_MAX;
    the callers keep the last: space_unmap_pages (vm/space.c), whose
    runs stop at SPACE_RUN_MAX, and the boot's user-half selftest
    (boot/start.c, USER_TEST_PAGES), and nothing else calls
    space_unmap_run (corrected 2026-11-16, m1: proc/sys.c's
    map_zero_pages undid a failed mapping with one batch of every
    page it had mapped, which panicked past SPACE_RUN_MAX; it now
    undoes by space_unmap_pages);
    space_destroy_check panics on the kernel space and on a space
    whose set, read with acquire after every leaver's locked clear,
    is not empty, a path the model proves dead for a space destroyed
    by its last user (its set is the HAL's mask, above). The space's
    lock is lock S of the model.
    The trim's two (new 2026-11-16, PLAN.md, m3b), under the space's
    lock in the emitted space_trim. space_tables_detach(S, va, end)
    is mmu_utables_detach onto S's record S->tgone and answers the
    tables detached, or answers zero and detaches nothing unless
    S->refs is 1, read with acquire: the model's `trimScan`, whose
    answer is nonzero only if every entry of the table read zero
    and may be zero at will. What keeps the fork's walk and a
    mapper's table, from its space_reserve to its map, clear of a
    detach is the mm lock the trim's caller holds, which since m6
    is the space's one, shared by every group on it ("proc/mm.c",
    below). The refusal is kept and refuses nothing a caller makes:
    a space with a group has one reference, its mm's. (Until m6
    the mm lock was a group's and a second group on the space,
    clone with CLONE_VM and without CLONE_THREAD, had its own and
    a reference of its own, so the refusal was what kept its walk
    and its mapper safe, and such a space kept its tables.) Read,
    not proved; vm/space_trim_sim.py has two groups under the one
    lock, and the schedules of the arrangement before m6 as its
    mutants `shared` and `twomm`. The emitted cross-call
    after it is xcall2(XCALL_TLB_FLUSH, 0, TLB_FLUSH_RUN_MAX + 1,
    S->cpus): on each member tlb_flush_local_run past the bound,
    which is tlb_flush_local_all, the CR4.PGE toggle, so every TLB
    entry and every paging-structure entry of the CPU goes (the
    hardware line above); that is more than vm/tlb.lean's `ack` at
    the table's path asks. space_tables_free(S) gives each frame
    of S->tgone to the allocator and empties the record, after the
    cross-call in the emitted text, each zeroed first as every
    table page is (vm/INVARIANTS.md, Relies; it read all zeros
    when detached and has been unreachable since).
  vm/mremap_prims.h, the trusted primitives of the emitted vm/mremap.c
    (space_move_run and space_move_pages; PEB-1209). Under S->lock:
    space_pte_at(S, old_va, i) is mmu_upte_look(S, old_va + (i <<
    PAGE_SHIFT)) (allocates no table, returns NULL when no leaf table
    exists); space_pte_dst(S, new_va, i) is mmu_upte(S, new_va + (i <<
    PAGE_SHIFT)) (tables already reserved by space_reserve);
    space_pte_present(x) returns 1 iff (x & PTE_P) != 0 (not-present
    entries, which are 0, PTE_KEPT or PTE_LAZY, are never cached by
    the walker);
    space_move_flush(S, old_va, n) runs xcall2(XCALL_TLB_FLUSH, old_va,
    n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE)) after
    tlb_unmap_fence() and before any destination store;
    space_bad_move_run and space_bad_move_dst panic on paths proved
    dead in vm/mremap_sim.lean. The emitted PTE loads and stores on
    e[0] and d[0] are aligned 64-bit __ATOMIC_RELAXED accesses and
    S->move_saved[i] is plain under S->lock. Above S->lock (under
    mm->lock): space_move_seek wraps space_next_mapped,
    space_move_reserve wraps space_reserve, space_move_batch invokes
    space_move_run, and space_move_trim wraps space_trim_range.
  vm/kva_prims.h and vm/kva_table.c, the trusted parts of the kernel
    virtual area whose protocol is the emitted vm/kva.c. kva_word(f)
    is frame_phys(f) | P | RW | G | NX and kva_frame(x) is the frame
    of (x & PTE_ADDR): inverses on present entries, so the model's
    identification of a present word with its frame holds. The
    emitted entry accesses, `__atomic_load_n` and `__atomic_store_n`
    on `e[0]` with RELAXED order, are one aligned 64-bit load and
    store each (the pte_write fact above): indivisible against the
    walker, which is all the protocol asks of them; the record and
    the chain links are plain assignments under kva_lock. kva_bad_map
    and kva_bad_unmap panic on paths the model proves dead for a page
    with one owner, kva_bad_run on a batch longer than KVA_RUN_MAX,
    which the test program's runs are not. kva_table.c is the lock and
    the in-flight record, kva_op.n slots of kva_op.frame; the chain
    link the emitted code writes, `f->vnext`, is struct frame's word
    for the vm layer, unused by the allocator while vm holds the
    frame.
  devices/tty/ldisc_prims.h and devices/tty/tty.c, the trusted parts
    of the terminal whose line discipline is the emitted
    devices/tty/ldisc.c (devices/tty/ldisc.lean). tty_emit(t, tok)
    writes one token to the terminal's output and touches no word of
    its queue: a value below 256 is that byte, TTY_EMIT_ERASE is
    backspace, space, backspace, and TTY_EMIT_CARET + c is ^ and c
    with bit 6 flipped; the model's log of tokens (the ghost array
    `olog`) is what was handed to it, in order. A flag's word in the
    model, `ifl[m]` or `lfl[m]`, is the C's `(flags & m) != 0`; `cc[i]`
    is c_cc[i]; the constants the proofs read by value (TTY_INPUT,
    TTY_LINES, the masks, the c_cc indexes, SIGINT, SIGQUIT, SIGTSTP)
    are devices/tty/tty.h's and syscall/syscall.h's. The emitted
    functions are called with the terminal's lock held and with a
    byte below 256, a buffer of at least n bytes, for a read the
    VMIN and VTIME the terminal held when the read's call began, and
    result words of the caller's own (tty.c: tty_input, tty_read, tty_poll,
    tty_ioctl); the theorems are of a function run alone
    (model/Seq.lean), and the lock that makes it so, the sleep, the
    wake, the signal's sending, VTIME's clock and the ioctls' copies
    of the settings are tty.c's, trusted. The emitted accesses are
    plain: every word is the terminal's, under its lock, or the
    caller's.
  devices/tty/tty_io_prims.h, what the emitted devices/tty/tty_io.c
    (tty_io.lean: tty_input) calls beside the lock and the
    discipline. tty_wake_readers(t) (tty.c) takes the sleep queue's
    lock for the terminal's channel, counts t->seq up, wakes every
    sleeper on the channel, releases, and notifies the poll queue; to
    the model it is the count alone, one step (ldisc_wait.lean,
    `wakeS`), and it touches no word of the terminal's queue or
    settings. proc_send_pgrp(pgid, sig) (proc/proc.c) is to the model
    a call with no effect on the terminal; that it delivers to the
    group is proc's. t->pgrp is proc's word, written under proc_lock
    and read by the emitted code as one atomic load under the
    terminal's lock. For tty_read (tty_rw.lean): proc_tty_check(t,
    sig) (proc/proc.c) answers 0 or an error and touches no word of
    the terminal's queue or settings; tty_now_ticks() reads the boot
    CPU's tick count; tty_vtime_left(...) (tty.c), called under the
    terminal's lock, reads t->len and the clock and writes only the
    three words its caller passes; tty_wait_readers(t, seq, ticks)
    (tty.c) is sleepq_wait on the terminal's channel and sequence
    word: it returns once the word differs from seq, compared under
    the sleep queue's lock, or earlier (the timeout, a signal's kick:
    SLEEPQ_INTR, a stray wake). To the model the first three answer
    anything. `ffl[O_NONBLOCK]` is `(f->flags & O_NONBLOCK) != 0`,
    files/'s word, read plainly. For tty_ioctl: proc_tty_ioctl
    (proc/proc.c) answers anything and touches no word of the queue
    or settings; tty_set_termios(t, buf) (tty.c) copies the caller's
    termios over t->tio, to the model the stores of the twenty-one
    words the discipline reads (ldisc_lock.lean, `storeTio`), the
    rest of the termios being words no proof reads; tty_get_termios,
    tty_get_winsize, tty_set_winsize and tty_fionread (tty.c) copy
    t->tio, t->ws and t->len out or t->ws in and touch no word of the
    model's. buf is the caller's copy of the ioctl's argument, of
    tty_ioctl_len(req) bytes (files/calls.c). For tty_write:
    tty_out(t, buf, n) (tty.c) hands the n bytes of buf, in order, to
    the terminal's output function (or the console's) and touches no
    word of the model's; tty_write's read of `lfl[TOSTOP]`,
    `(t->tio.c_lflag & TOSTOP) != 0`, is plain and outside the
    terminal's lock, as tty.c's was.
  devices/console/console_io_prims.h and devices/console/printk.c,
    what the emitted devices/console/console_io.c (printk.lean:
    console_write) calls beside the core lock. console_emit(c)
    (printk.c) hands the byte to every registered console's putc, in
    registration order, and console_flush() calls every registered
    console's non-NULL flush callback, in registration order; neither
    takes a lock or touches any word of the model's. console_lock is
    the console's core lock, printk.c's, of class console, which
    printk takes for the whole of one message (vprintk calls
    console_flush() before returning, covering printk, printk_nolock
    and panic; console_write calls it under console_lock before
    release). console_write is called with a buffer of at least n
    bytes (files/consdev.c's kernel copy; tty.c's tty_out its own);
    printk, printk_nolock and the format's walk stay trusted C.
  files/fifo.c owns attachment, open rendezvous, readiness and
    release of tmpfs and FUSE FIFOs under fifo_lock and the pipe lock
    as specified in files/INVARIANTS.md. files/tmpfs.c supplies S_IFIFO
    nodes through tmpfs_make. files/calls.c applies the umask and
    accepts only S_IFIFO for mknodat and mknod. The FIFO adapter
    uses pipe_alloc and pipe_free directly and shares the following
    operations with anonymous pipes. user/t_chroot.c exercises both
    ends, signals and frame recovery.
  files/pipe_alloc.c, the trusted making and freeing of a pipe whose
    operations are the emitted files/pipe.c (files/pipe2.lean: peek,
    commit, read, write, writeFault, release, readPoll, writePoll).
    pipe_ioctl_op holds the ring lock to sample len for FIONREAD
    on either end and on FIFO opens. The held file pins the ring.
    At most PIPE_SIZE bytes fit, so the count fits a signed int.
    Before publishing either end, pipe_create saves the read
    file's serial in the pipe. pipe_serial checks the two operation
    tables before reading this immutable word. A held end keeps the
    pipe live. Other tables give zero without a private data read.
    pipe_create is the model's `allocBody`: a `struct pipe` from
    the slab, zeroed, its lock ADAPTIVE_INIT (class pipe) and its
    call mutex (class file; LOCKORDER: no thread holds it with an
    open file's position lock), a frame for the ring (`p->ring` its
    direct-map address, PIPE_SIZE bytes), head and len 0, no record
    (rhead and rcnt 0), one read end and one write end, `closed` 0
    by an atomic store that drains this CPU's stores (the model's exchange, its last instruction: `closed` is
    counted by two closers at once and is no plainly stored word),
    both sequence words 0; or nothing allocated and ENOMEM. The two
    ends are two open files, each released once: the emitted
    release frees at the second count of `closed`, and that there
    are exactly two is this file's. pipe_free(p) frees the frame and
    the record and is the model's exchange of `plive` to 0; it is
    called only by the emitted release, by the closer whose count of
    `closed` made two, outside the pipe's lock and after its own
    release and wake have returned (and by pipe_create's own failure
    path, on a pipe nobody else has); a pipe whose
    maker set `drain` (a local socket's record pipe,
    files/unix_glue.c) has it called first, on the pipe as that last
    closer left it, with no lock: no other CPU reaches the pipe
    then, and none is inside a call of either lock (files/
    pipe2_safe.lean, free_alone, lock_outlives). The judge of the C
    against "A lock outlives its calls" (concurrency/INVARIANTS.md)
    is kept by the tag judge/p4 (PLAN.md, p4).
    The file_ops
    tables call the emitted functions with `f->priv`, the pipe of
    the open file the caller holds a reference to, a buffer of at
    least n bytes (files/rw.c's chunk, or its stage frame; a peek's
    k bytes) and nb nonzero exactly when
    O_NONBLOCK is in `f->flags`; the read end's table releases with
    rdr 1, the write end's with 0. Both ends' call_begin and call_end
    take and give back the pipe's call mutex (adaptive_acquire and
    adaptive_release on `p->call`), which is the model's lockC and
    unlockC around a file read and a file write (pipe2.lean's `test`,
    ops 5 and 6); the read end's peek and commit call pipe_peek and
    pipe_commit inside that hold, and the write end's write and
    write_fault call pipe_write and pipe_write_fault with cm 1, the
    model's pipe 1. Relied on, as the model has it: every read of a
    read end's file and every write of a write end's goes through
    files/rw.c's bracket (files/vfs.c, file_read_begin and
    file_write_begin), so the mutex is held where cm says; the local
    sockets' ends (files/unix_glue.c) are read by pipe_read and written
    by pipe_write with cm 0, the model's pipe 2, and never through
    rw.c.
  files/pipe_prims.h, what the emitted files/pipe.c calls beside the
    lock (adaptive_acquire, adaptive_release, through
    concurrency/adaptive_spec.lean). pipe_wake(c, seq) takes the
    sleep queue's lock for the channel, counts the sequence word up
    by an atomic add, wakes every sleeper on the channel, releases,
    and notifies the poll queue; to the model it is the fetchAdd
    alone, one step, and it touches no other word of the pipe.
    sleepq_wait(c, seq, sq, 0, 0) on a pipe's channel and its word
    is the model's `waitBody`: it returns SLEEPQ_INTR, or returns
    once the word, compared under the sleep queue's lock, may differ
    from sq; that it returns only so, and that a wake wakes whoever
    sleeps on the channel, is owed (PLAN.md, the pipe's row, g5).
    pipe_sigpipe() sends SIGPIPE to the caller's group (proc/proc.c),
    or, inside a call of an end's file (the thread's pipe_call set by
    pipe_alloc.c's call_begin), marks it owed (sigpipe_due), and
    call_end sends it once the call mutex is given back, since the
    proc lock is not taken under class file (concurrency/LOCKORDER);
    it touches no word of a pipe. The values the proofs read
    (PIPE_SIZE and PIPE_BUF, 4096 each; PIPE_RECS, 16) are asserted
    there. A pipe is a number in the model and its address in the C;
    the ring's cell `p * PIPE_SIZE + i` is `p->ring[i]`, a record's
    `p * PIPE_RECS + s` is `p->rlen[s]` and `p->rfill[s]`, a
    caller's buffer's cell `cpu * CHUNK + i` is `buf[i]`, each ring
    and buffer cell a byte; the model's lock `p + NP` is `&p->call`.
    The peek's `end`, a local the model's caller names, is passed back
    through the pointer `endp` before each return. The emitted
    accesses are plain but for the two sequence words and `closed`,
    atomic: every other word is the pipe lock's or the caller's.
  files/fd_alloc.c, the trusted making and freeing of a descriptor
    table and of a table's storage, whose operations are the emitted
    files/fd.c (files/fdg.lean; PLAN.md, c26b). fdslots_new(n)
    answers a storage of n slots, n FD_SMALL or FD_MAX, that no one
    else has, every slot's file NULL and its flag and mark 0, or
    NULL (the model's `storeNew`: a storage not out made so, its
    words zeroed); fdtable_new() and fdtable_new_big() a table no
    one names, its lock free, its count 1, its size FD_SMALL or
    FD_MAX and its storage such a storage, or NULL with nothing
    kept (`newBody`); fdslots_free(s, n) takes back a storage its
    caller alone has, and fdtable_free(t) a table whose last share
    is gone and whose slots are empty, with the storage it names.
    A table and a small storage are the slab's; a full storage is a
    slot of the storages' arena, four pages each mapped from a
    frame of its own and zeroed, unmapped as one batch at its free.
    That a storage handed out is in no other hand and its memory
    no other object's is the slab's and the arena's theorems under
    this file's reading (files/INVARIANTS.md). Each function
    executes a locked instruction (an atomic add of a count, or a
    lock's acquire) before it hands out or takes back anything:
    files/fdg_foot.lean's x86-TSO argument relies on it for the
    caller's pending stores. The values the proofs read (FD_SMALL
    = 64, FD_MAX = 1024) are files/fd.h's. A table and a storage
    are numbers in the model and addresses in the C; a storage's
    word `x * FD_MAX + i` is `x[i].file`, `.cloexec` or
    `.reserved`, and a table's `stor` and `cap` are `t->slots` and
    `t->size`.
  files/eventfd_alloc.c, the trusted making and freeing of an
    eventfd whose operations are the emitted files/eventfd.c
    (files/eventfd.lean: read, write, poll), and sys_eventfd2. An
    eventfd is a `struct eventfd` from the slab, its count initval
    as an unsigned int and its sequence word 0, made together with
    its one open file (file_new: O_RDWR, FILE_STREAM, no vnode) and
    installed by fd_install (emitted, files/fdg.lean); the record is
    freed by the file's release and nowhere else, so it outlives
    every operation, each of which runs under a reference to the
    file. The file_ops table calls the emitted functions with
    `f->priv` and nb nonzero exactly when O_NONBLOCK is in
    `f->flags`; a read's count is handed back as eight bytes and a
    write's eight bytes taken as a number, by memcpy to and from
    the file layer's chunk; lengths are checked there (a read of
    fewer than eight bytes and a write of other than eight: EINVAL).
  files/eventfd_prims.h, what the emitted files/eventfd.c calls.
    eventfd_wake(e) takes the sleep queue's lock for the eventfd's
    channel, counts the sequence word up by an atomic add, wakes
    every sleeper on the channel, releases, and notifies the poll
    queue; to the model it is the fetchAdd alone, one step, and it
    touches no other word of the eventfd. sleepq_wait(c, &e->seq,
    sq, 0, 0) is the model's `waitBody`, as the pipe's. The values
    the proofs read (EFD_MAX, EVENTFD_INTR) are asserted there. An
    eventfd is a number in the model and its address in the C; both
    words are atomic in the emitted accesses.
  files/unix_glue.c, the trusted half of a local socket (AF_UNIX;
    files/INVARIANTS.md, "file_ops", local socket; PLAN.md, n2f).
    The smallest statement that covers it:
    (a) Ends. A socket calls files/pipe.c only on a pipe one of
    whose end files it holds a reference to for the length of the
    call: rx, crx, keep_rd, keep_crd and keep_wr are set at the
    making and taken only by the socket's release (no operation is
    inside a file being released: files/fdg.lean's count); tx and
    ctx are read, and taken by shutdown, under the socket file's
    position lock, the reader taking its own reference (file_get)
    before the lock is released and putting it after its call. No
    pipe function is called with that lock held.
    (b) Records. Every write to a record pipe is of the eight bytes
    of a `struct unix_msg *` the writer allocated and, once the
    write has answered eight, never touches again; every read of
    one asks for eight bytes; pipe_free's walk (unix_drain) reads
    whole records between head and head + len. FIONREAD holds the
    ring lock to sample stream len or inspect queued records. Each
    pointer stays live until unlock. At most PIPE_SIZE / 8 lengths
    of at most UNIX_MSG_MAX fit in a signed int. The query never
    follows a control record or takes a cell. A message's address
    is removed at most once (files/pipe2_bytes.lean), by the
    one that frees it: a receive, a datagram disconnect, the
    receiver's release, or the walk at the pipe's free.
    (c) Cells. A file passed by SCM_RIGHTS is looked up with a
    reference (fd_file) and that reference is given to a cell by
    flight_park, or put when the park or the send is refused; a
    cell's file leaves it only by flight_take (then fd_install,
    whose slot takes the reference, or file_put) or flight_drop;
    msg_free drops every cell of the message before freeing it,
    and every message made is queued or freed on every path
    (sock_ops' call_end frees what a call still holds). A local
    socket is never parked (unix_is_sock: ETOOMANYREFS), which is
    what keeps a pair's release from depending on a message.
    (d) The call's state and the read stage lie in the calling
    thread's exec buffer's pack and are read only after sock_call
    has made the state this call's (files/sockcall.c).
    (e) Bounds: a message is at most UNIX_MSG_MAX bytes and
    SCM_MAX_FD cells, each one slab allocation; a direction holds
    at most PIPE_SIZE / 8 records; the release frees what was sent
    to the socket and not received, and the two releases free the
    pair, its pipes and every message.
    The answers (which errno, which poll bits, SIGPIPE) are compared
    with the reference kernel by user/t_unix.c and are otherwise
    read. sys_socketpair is sys_pipe2's first half in C: two files
    made, two slots reserved (fd_reserve; a failure gives a first
    slot back and puts both files), the record kept by pipe2_keep
    for the emitted sys_pipe2_commit and sys_pipe2_abort.
    Local names (n2f.3), read and judged by
    user/t_unixname.c:
    (f) A new stream or seqpacket socket is one half of a pair
    with no ends. Its `state` bits are only set (but US_BUSY):
    US_NAMED after `addr` is written, US_BOUND after `rec`, US_CONN
    after every end and `peerpid`; every operation that touches an
    end, the peer's words or the record tests the bit first, so a
    read, write, poll, shutdown, option or release of a socket not
    connected reaches no pipe. US_BUSY is taken by fetch-or by the
    one bind, listen or connect that changes the state and cleared
    at its end; one that finds it set is refused.
    (g) The discipline of files/unixname.lean's test. A record is
    claimed (unix_name_alloc, the token the socket's address, which
    is not 0 and is no other live socket's), bound, listened on,
    unbound, drained and freed only by the socket that claimed it,
    and bound once (US_NAMED, under US_BUSY); unix_name_free follows
    either a bind that answered an error on a record never
    published, or unix_name_unbind and unix_name_drain until it
    answered 0, in sock_release, which runs at the file's last
    reference with no other call on the socket in flight (files/
    fdg.lean's count). unix_name_accept is called with the listener's
    own record while the caller holds the listener's file.
    (h) Embryos. connect makes the pair's pipes (ends_make, as
    socketpair's), sets the other half up whole (its name the
    listener's, US_NAMED and US_CONN, its peer's pid) and counts it
    in the pair's refs before unix_name_connect may queue it; what
    is queued is that half's address. A connect that is not queued
    unmakes the ends and the count itself: nobody saw the half. A
    cell's embryo is handed to exactly one of: unix_accept, which
    makes its file (half_file; the file's release is then the
    half's) or, with no memory for one, releases it; the
    listener's drain, which releases it (sock_drop with the reset
    the reference kernel gives a client never accepted). So a pair
    is freed when both halves are released, as cut 1's, and
    unixname_thm.lean's pair_count is of that count.
    (i) The primitives of files/unixname_prims.h are what that
    header says: unix_name_same, unix_name_publish and
    unix_name_unpublish use bound and the address under the name
    lock. A key compares type and either all abstract bytes with
    length or the public vnode address. unix_name_lookup runs
    under this lock, including when called by find_name. A second
    scan on a path miss distinguishes a live binding of another
    type. unix_name_wake counts seq up under the
    channel's sleep-queue lock, wakes the channel and notifies poll.
    (j) Waits. A connect at a full queue and an accept at an empty
    one read the record's `seq`, ask unixname.c again, and sleep
    (sleepq_wait on the record's channel, a static address) only on
    the value read, with no lock held; every change that could let
    them go on triggers unix_name_wake. The emitted calls are
    proved in unixname_thm.lean assuming continued local steps.
    Listen and shutdown supply their own wakes. The channel lock
    orders the sequence check and enqueue against the increment
    and wake of every sleeper. The counters do not wrap.
    (k) The name lock (unix_name_lock, class unixname since PEB-1118;
    shared pipe before, equal rank and cross-forbidden with pipe) is
    taken in thread context with no lock held, by unixname.c and by
    the trusted lookups. No lock nests below it. VFS calls,
    pipe operations and file_put run outside it.
    (l) addr_parse accepts at most UNIX_PATH_MAX input bytes after
    the family and reserves another byte for a path terminator.
    The reported address fits SOCK_NAME_MAX. Autobind tries
    UNIX_AUTOBIND_TRIES names.
    (m) make_path masks 0777 by the filesystem context's umask
    and checks the parent and mount before mksock. The binding
    takes the returned public reference, put after unpublication
    or on failure. Path lookups pin the vnode through the last
    use of the key. Reported peer names need only copied bytes.
    (n) A standalone datagram socket owns rx and keep_wr from
    creation. A published owner is live under the name lock.
    dgram_write takes both pipe references there, tries one whole
    record outside the lock and drops the reader before waiting
    with the writer held. It samples wseq before the try and
    repeats lookup after waking. The message owns a copy of the
    sender address. The lock protects the connected destination
    and its address snapshot. Endpoint numbers never wrap.
    (o) A datagram pair sets each destination to the opposite
    endpoint number before publication. The name lock serializes
    changes to these numbers with sender checks and getpeername.
    Zero means no peer. Disconnect leaves the pair count and ends
    intact. The caller's file pins the pair record even after the
    other end closes. A send to the original peer by number reads
    its closed bit under the name lock, then uses the caller's tx
    as in (a) after dropping that lock.
    (p) dgram_disconnected carries only the old endpoint number
    out of the name lock. The caller pins rx. Each rec_try takes
    one record under the pipe lock and msg_free runs with neither
    lock held, including across flight_drop. Send checks and pipe
    writes are separate, so a racing write can join the drain or
    arrive after it, even with an older peer check.
    After a nonempty drain the name lock protects a fresh lookup
    and the reverse destination check. For a reset, file_get pins
    the published peer's rx or the caller's keep_rd for a pair.
    After unlocking, pipe_wake advances rseq and wakes readers and
    poll before file_put. A datagram reader samples rseq before
    checking the error and queue and waits only on that sample.
  files/tmpfs.c (PEB-1117). tmpfs_mksock calls tmpfs_make with
    S_IFSOCK and exclusive insertion. It hands the public vnode
    to bind with the same mount accounting as mkfifo. Unlink and
    rename affect directory references alone. tmpfs_ent_out maps
    the kind to DT_SOCK and files/vfs.c leaves ordinary socket
    opens on file_for_vnode's ENXIO path.
  files/sockcall.c, the family-neutral socket calls' bodies
    (files/sock.h). It looks a descriptor up with a reference
    (fd_file) and puts it before it returns, at every step; it
    calls a family's operation only on a file whose file_ops names
    that family (sock_ops_of) and, after the first step, only when
    that is still the family the call began with; it keeps the
    call's state in the thread's pack past the record stage
    (SOCK_CALL_OFF; static asserts there and in
    files/netdev_glue.c), zeroed by sock_call at the call's first
    use and never read before, valid while thread.sock_serial is
    the thread's sys_serial. Before clearing the state, call_end
    uses inet_read_done to release UDP frames and finish a TCP
    read, replacing a partial payload count with EFAULT. The
    control bytes are one slab allocation of at most SOCK_CTL_MAX,
    freed by the call's end,
    and sock_ctl_in and sock_ctl_out panic on a chunk outside it,
    so the dispatcher's chunk (proved inside the control range the
    msghdr named: dispatch.lean's clauses at their sites) is inside
    the allocation as well; they reach user memory only through
    vfs_copy_in_chunk and vfs_copy_out_chunk (emitted,
    syscall/ucopy.lean). The msghdr and an option's value pass
    through the scratch area by the dispatcher's copies. From n2c
    an address passes the same way: sock_name_len,
    sock_msg_namelen, sock_devname_len, sock_name_n and
    sock_msg_nameout answer at most SOCK_NAME_MAX (128, or 15 for a
    device's name) and the dispatcher checks that bound and the
    range before its copy (dispatch.lean's clauses at the name
    sites); sys_bind, sys_send_name and sys_setsockopt_buf read
    that many bytes of the scratch area into a buffer of the bound
    (and panic past it); sock_name_out and sock_msg_nameout lay at
    most the call's namelen, which sys_getname or the family's read
    set and sys_getname checks against SOCK_NAME_MAX, in the scratch
    area for the copy out; a family's bind and getname get a buffer
    of SOCK_NAME_MAX bytes.
    From n2f.2: sys_listen; sys_accept reserves a descriptor
    (fd_reserve) before the family's accept and gives it back
    (fd_unreserve) when that answers an error; on 0 it holds the
    one reference to the new file in the call's state with the
    table and the slot, and exactly one of sys_accept_commit
    (fd_commit: the reference is the slot's) and sys_accept_abort
    (fd_unreserve and file_put) follows in the same call, as the
    dispatcher's arm has it (dispatch.lean, `accept`: nothing
    between but the address's three sites, which touch the scratch
    area and the user's memory); each panics with no file kept. The
    peer's address is at most SOCK_NAME_MAX bytes of the state's
    `name` (checked), laid in the scratch area by sock_name_out as
    getpeername's.
  files/sock_glue.c's two connects (n2f.2): sys_connect (the
    address of SOCKADDR_IN_LEN bytes) and sys_connect_name (n bytes,
    at most SOCK_NAME_MAX, panicking past it) look the descriptor
    up with a reference and put it; a file of the daemon's is
    connected as before (inet_connect reads SOCKADDR_IN_LEN bytes
    of the scratch area and refuses a shorter address by its length
    before it trusts a byte past it); another family's by its
    sock_ops' connect on a copy of the area's first n bytes, the
    rest zero. sock_families gains AF_UNIX (files/unix_glue.c's
    unix_make).
  files/epoll_alloc.c and the epoll part of files/calls.c, the
    trusted half of an epoll whose operations are the emitted
    files/epoll.c (files/epoll.lean: ctl, waitUser). An epoll is a
    `struct epoll` from the slab and a frame of slots, zeroed (no
    slot in use), its lock ADAPTIVE_INIT, made with its one open
    file and installed by fd_install; record and frame are freed by
    the file's release and nowhere else. sys_epoll_ctl gets both
    files, makes its checks and calls epoll_ctl_slot with the
    target's `serial` (files/vfs.c's file_new: a count of the files
    ever made, never zero, never reused) and puts both; an ADD
    answered ENOSPC is made once more after epoll_wait_user with
    peek and zero over the whole list (max EPOLL_WATCH_MAX), the
    scan that takes stale registrations out, the two calls each a
    run of the model's test (PLAN.md, e4). sys_epoll_pwait holds the epoll's file across
    epoll_wait_user. epoll_probe(fd, ev, &pid, &pgen) is the model's
    three loads of `ftab`, `fgen`, `frdy`: the caller's descriptor
    looked up (fd_lookup, emitted), the file's serial, its `gen`
    operation read before its `poll` operation, the reference put;
    it holds no lock at its return. Each file's `gen` (a pipe end's
    wait word, an eventfd's, the terminal's readers') is counted up
    before the poll queue is notified of the event; that is each
    waker's order (pipe_wake, eventfd_wake, tty_wake_readers).
    epoll_event_put packs an event at the scratch area's start;
    epoll_block(sq, deadline, forever) is poll_wait under the
    deadline, the model's `blockBody`; poll_seq and poll_notify are
    the model's load and count of `pseq`. An epoll is a number in
    the model and its address in the C; slot j's word is
    `ep->slot[j].word`, every access atomic.
  files/blkdev.c, files/initramfs.c, files/vfs.c and files/calls.c.
    Trust newc mode and rdev decoding, nodev enforcement, the
    254:0 open check, block dispatch for explicit I/O and sync,
    and file_pos_word selection. The negotiated read-only bit
    stays fixed after probe. Every block write checks it before
    transfer and returns EPERM if set. Seek and transfer cap
    positions at the signed byte capacity. The emitted loops
    supply kernel chunks of at most SYS_WRITE_MAX bytes. Each
    ioctl result fits scratch. Check arg against USER_TOP minus
    the result width before copy_out_scratch (4 or 8 bytes).
  files/netdev_glue.c and files/netdev_prims.h, the trusted half of
    /dev/net0 whose program is the emitted files/netdev.c
    (files/netdev.lean: open, release, take, send, poll). The driver's
    calls are devices/virtio/virtio_net.h's and keep the contracts
    n1i stated there, which netdev.lean models as bodies: a recv takes
    one frame or none atomically under the driver's lock and returns
    its whole length, NET_FRAME_MIN..NET_FRAME_MAX, copying at most
    cap bytes; a send of a checked length takes a transmit buffer
    (NET_OK) or refuses NET_FULL, never waits; the sequence word is
    counted up, the sleepers woken and poll notified after each frame
    queued and each transmit buffer returned, the queue's change
    first; virtio_net_wait(sq, 0) is the model's `waitBody`. A wrong
    readable or netdev_tx_room costs a spurious EAGAIN or a wake
    later, never a lost one: the waits test with recv and send. The
    major's open refuses (ENXIO) unless the device is up, takes the
    count by netdev_open and only then installs the file's own table
    (FILE_RECORD set), so a refused open's put runs no release; the
    release is netdev_release, by the file's last put. A read's
    frame is taken into the reading thread's stage, the exec buffer's
    pack (execve's and select's otherwise, each in a call of its
    own), at the first chunk of a call (thread.stage_serial differs
    from thread.sys_serial), and the call's later chunks copy out of
    it by memcpy into the file layer's chunk, at most n bytes each,
    0 once it is out. A write hands netdev_send the chunk or the
    stage the file layer gave it. The ioctls NETDEV_GETMAC (6 bytes),
    NETDEV_GETMTU (4 bytes) and NETDEV_GETTXCOUNT (8 bytes, the
    driver's tx_frames) write the scratch area the dispatcher
    sized by sys_ioctl_len (files/calls.c), which asks
    netdev_ioctl_len after the terminal's. A record file's writev
    (syscall/dispatch.lean, `gather`): sys_fd_record answers 0
    unless the descriptor names a FILE_RECORD file open for
    writing; else the room of the stage it takes, at most the
    file's msg_max (<= RECORD_MSG_MAX, a panic otherwise): the
    pack's RECORD_SCRATCH bytes when msg_max or the iovec sum
    is no more than RECORD_SCRATCH or the sum exceeds msg_max,
    otherwise the sum in ceil(sum / FRAME_SIZE) frames. The sum
    comes from vfs_copy_in_chunk on the vector in writev's saved
    registers or sendmsg's saved msghdr. It is a sizing hint only.
    The dispatcher checks each append against the room actually
    taken. On allocation failure it frees every frame it took and
    returns ERR(ENOMEM). It puts the reference fd_file took before
    answering. record_put copies k
    bytes of the thread's chunk buffer, which vfs_copy_in_chunk
    has just filled, to the stage at the offset the dispatcher
    proves inside the room (`record_put_inside`), panicking
    otherwise, across a frame boundary in two pieces.
    record_too_long answers the file's msg_toolong. sys_write_record
    looks the descriptor up again, hands the stage's first tot bytes
    to write (up to RECORD_SCRATCH) or write_msg once, under
    nothing but the file's own locks, after every user copy, puts
    the file, and answers EBADF with nothing written if the
    descriptor no longer names a record file open for writing, or
    that file's msg_toolong if its messages are shorter than tot.
    record_done frees the frames the call took; the dispatcher
    calls it once on every path after a room is answered
    (`record_done_once`). No lock is held across a user copy: the
    frame allocator's lock is taken and released inside
    sys_fd_record and record_done, outside every copy.
    A plain write of more than PIPE_BUF to a gather_write file
    uses the same frame allocator. record_begin checks n against
    msg_max, and stage_frames checks against RECORD_MSG_MAX before
    taking frames. record_append copies each aligned piece into its
    own frame, checking the remaining room. record_end hands over
    the message only if all n bytes arrived. It converts a short
    prefix on a copy fault to EFAULT and frees all frames on every
    return. No other call on this thread uses the pack meanwhile.
  files/sock_glue.c, files/sock_prims.h and files/sock_glue.h, the
    trusted half of the socket layer whose table is the emitted
    files/sock.c (files/sock.lean: alloc, free, notify, abort,
    wait) and whose requests travel on a connection of the emitted
    files/fuse.c, unchanged (PLAN.md, n2b; doc/netsock.md). The
    UDP IP_RECVERR flag is socket-local. A set normalizes four
    copied bytes to a boolean. Relaxed atomic loads and stores
    suffice because the flag publishes no other data. The
    1.4 FIONREAD query checks the daemon minor and takes exactly
    four reply bytes. UDP is bounded by NETSOCK_DGRAM_MAX. TCP adds
    an acquire load of unread (at most one stage frame) only if
    the sum fits INT32_MAX. Neither case touches the stage frame.
    The emitted code owns every word of a table (st, word, wseq, pin,
    pout, down) and the ticket counter netsock_ctr, one for every
    table. sock_wake(n, i) is the model's count of `wseq[i]`: the
    word counted up under the channel's sleep-queue lock, everyone
    on the channel woken, poll notified; it touches no other word.
    sleepq_wait on `wseq[i]` is the model's `waitBody`. sock_free is
    called once an id, by the socket file's release (the one holder:
    files/vnode.lean's last put), which the model's `mine` stands
    for; sock_notify only with 1 <= sq <= SOCK_SEQ_MAX and a mask
    below SOCK_SEQ_STEP (ns_notify's checks, of the whole message,
    before it); sock_wait only by a caller holding a reference to
    the socket's file. A table and its blocks are slab objects with
    a reference count: the device's open file, each socket file and
    a caller of ns_get hold one; ns_get takes its reference between
    two counts of a gate the device's release waits on after it has
    exchanged the live table for none, so no table is freed under a
    reader of the pointer. One open of /dev/netsock at a time
    (ns_busy, a compare-and-swap). The release aborts the
    connection, then the table (sock_abort), in that order. A
    request is fuse_request's: its reply is at most `cap` bytes and
    its error in (-512, 0], and every reply is checked here against
    its request (a body of another length than the opcode's, a SEND
    count of 0 or over the payload, an SO_ERROR outside 0..4095:
    EIO); nothing of a reply is used as an index, a length or an
    address. A TCP reader reserves the socket by acquire exchange
    on receiving. The owner alone accesses stage and start. No
    lock spans a wait. A contender waits interruptibly on that
    word, sharing a deadline with its readiness wait, or returns
    EAGAIN if nonblocking. Release stores zero before wakeup.
    sk_recv serves the oldest unread prefix first. Otherwise it
    allocates one FRAME_OWNER_STAGE frame before RECV and caps
    the reply at NS_STAGE (2048). Errors and EOF free the frame.
    sk_read_op pins the file for a positive result. With staged_read
    set, every chunk comes from the same frame. sk_commit_op counts
    successful copies only, at most tcp_len in all. The start plus
    tcp_len fits the original reply, including across short reads.
    inet_read_done runs once across all iovecs. An incomplete
    payload gives EFAULT and retains every byte. A complete one
    advances start by tcp_len even if later metadata copyout fails.
    MSG_PEEK leaves the original bytes at their source in either
    case. The frame is freed when empty or at final file release.
    The reservation ends before the file pin is dropped. Poll
    samples unread atomically. Transitions to or from zero advance
    read_gen before poll_notify. The sum of read_gen and the slot
    wait word is assumed never to wrap. A stream
    write's SEND is built in one slab object of FUSE_ARG_MAX bytes,
    freed before the call returns. sys_connect reads SOCKADDR_IN_LEN
    bytes of the scratch area, which the dispatcher's site filled
    from a checked range (`siteConnectIn`). The family's sock_ops
    (files/sock.h) are shutdown and getsockopt, each one request
    with its reply checked as above, and from n2c (the wire's 1.1,
    sent only to a daemon whose NOTIFY_INIT said minor 1 or more,
    kept in the table's `minor`, written before `ready` publishes
    it) setsockopt, bind, getname, send_check, recv_check and
    send_empty, each one request or none. From PEB-1065 (sent
    only at minor 2 or more) listen and accept. NOTIFY_INIT is
    claimed first (`ready` from 0 to 2 by a compare-and-swap),
    then `minor` is written, then `ready` is 1; a socket is made
    only at 1, so a refused second NOTIFY_INIT writes no version.
    listen is one request with no body; SK_LISTEN is set on its
    success and never cleared. accept takes the child's id from
    sock_alloc before its request, never while it sleeps, and
    gives it back (sock_free) on every path that makes no file;
    where a reply came and no file was made it sends CLOSE
    first. Where the request itself failed no CLOSE is sent: an
    abandoned ACCEPT's child is the daemon's to release
    (doc/netsock.md, 4), and a daemon that does not only keeps
    an endpoint of its own. A reply is taken only at its exact
    length, with 16 address bytes of AF_INET and a mask within
    NETSOCK_EV_ALL, before sock_notify at sequence 1. The child
    holds one reference to the table, counted before the file
    is returned, and the listener's timeout marks; sys_accept
    (files/sockcall.c) owns the file from there. accept sleeps
    by sk_wait on the listener's word, as a receive does. A
    datagram socket is a
    record file over the same table. With minor 2 or higher
    DG_SEND and DG_RECV use a fresh transfer id per attempt, from
    an atomic counter assumed not to wrap. DG_ABORT is a best-effort
    no-reply request on failure. A receive stages a 24-byte header
    and up to NS_STAGE payload bytes per reply in the pack. The
    whole length is checked against NETSOCK_DGRAM_MAX, the address
    length against 0 or 16, every part against the exact remaining
    length cut to NS_STAGE, and every continuation against the
    first source and length. Two full parts fit each frame. Larger
    records use at most RECORD_PARTS frames and a slab descriptor
    in the call's ownership, released by dg_read_done on all exits.
    Minor 1 uses one RECVFROM and discards what exceeds NS_STAGE.
    A send uses one slab of FUSE_ARG_MAX bytes, freed on return.
    Up to NS_INLINE bytes use SENDTO, larger writes require minor
    2 and use DG_SEND. The kernel checks for empty prefix replies
    and the whole count with zero padding at completion. The
    destination it sends is the call's state as sys_send_name
    filled it, its first 16 bytes. GETSOCKNAME's and GETPEERNAME's
    replies are taken only at their exact length, 16 address bytes
    of AF_INET. UDP's recv_check takes recvfrom's room from the
    saved rdx or recvmsg's from fuse_iov_room (readv's checked
    chunk copy of at most WRITEV_IOV_MAX entries). This limits
    staging only. The dispatcher checks the ranges anew for the
    copies. With zero room recv_check stages the header itself.
    MSG_TRUNC can return the header's uint32_t length only after
    the copies, never as a chunk count. files/fuse_glue.c also
    gives this file fuse_conn_new (conn_new), fuse_dev_read (the
    descriptor's read, its file's O_NONBLOCK passed in),
    fuse_dev_write (dev_write) and fuse_call_room (call_room).
  files/fuse_glue.c and files/fuse_prims.h, the trusted half of a
    FUSE connection whose program is the emitted files/fuse.c
    (files/fuse.lean: send, take, reply, abort, poll, mount). The
    emitted code owns the connection's words; this half owns a
    slot's fields. fuse_wake_readers(c) and fuse_wake_slot(c, i) are
    the model's count of `rseq` and `seq[i]`: the word counted up
    under its channel's sleep-queue lock, everyone on the channel
    woken, and for the readers poll notified; they touch no other
    word. fuse_wait_readers(c, sq) is sleepq_wait on `rseq`, the
    model's `waitBody`. fuse_wait_slot(c, i, sq) is sleepq_wait on
    `seq[i]` and, when that answers SLEEPQ_INTR, one uninterruptible
    wait of at most FUSE_SIG_TICKS: it returns once the word may no
    longer be sq, or within FUSE_SIG_TICKS of a kick, and the emitted
    loop tests again whatever it answers. fuse_fatal() answers
    nonzero exactly when the calling thread's group has a fatal
    signal, is exiting or is being replaced by an exec (the words
    proc/signal.c's `leaving` reads), each of which kicks the
    group's threads out of their waits (proc/proc.c, kick_threads),
    or during the last thread's drops (proc still set, space
    cleared by proc_thread_exit), or for the thread named by the
    boot selftest. During final mapped writeback, fuse_glue.c
    instead checks the thread's monotonic deadline. fuse_prims.h
    uses timed waits for FUSE_EXIT_WRITEBACK_TICKS per
    drain plus a tick and local copy and scheduling time.
    The model takes any answer. fuse_pause() sleeps
    a tick.
    fuse_slot_fill, fuse_slot_out, fuse_slot_in and fuse_slot_result
    access slot i only in a phase giving the caller ownership
    (`own_excl`). fuse_slot_out copies at most FUSE_INLINE_MAX
    bytes. For WRITE, fuse_request checks the frame slice against
    the message length, at most FUSE_IO_MAX. Only waiting senders
    can lend frames. During READ, fuse_slot_out takes one frame_share
    per overlapping page, at most eight. The sender never modifies
    them again. In the same phase it stores 1 to a waiting sender's
    fuse_req.taken through a pointer fuse_slot_fill kept beside the
    payload: fuse_send leaves READ only through SENT, so the request
    is still the sender's memory, and the exchange that enters SENT
    drains the store before the sender can read it. A request with
    no reply has no such pointer (its bytes are there instead) and
    none is followed. The page pointers live in the reading thread's
    permanent exec buffer, in the pack. fuse_dev_read takes at
    most one request per call and drains it in bounded chunks.
    If the fd changes between vectors, fuse_stage distinguishes
    this stage from netdev's. files/calls.c's file_transfer stops
    a switch to a socket and fuse_dev_read checks sock_serial
    for the reverse switch, so neither reuses the other's pack.
    Before another syscall can use the pack, hal/user.c calls
    fuse_read_done for a nonzero fuse_npages. It drops every pin
    with frame_drop, even on a copy fault or an EINVAL after
    fuse_take, when the stage serial has yet to be set.
    fuse_slot_in copies at most the sender's cap
    (<= FUSE_IO_MAX) from the reply's struct record_msg (its `buf`,
    passed through the emitted fuse_reply; the write's one part or
    a gathered writev's frames, at most FUSE_REPLY_MAX bytes), each
    checked where the request is made (fuse_request) or in
    fuse_slot_in. A sender's buffers are its own until fuse_send
    returns, and fuse_send returns only with the slot's word freed
    or never its request's. Only pinned pages can be read later.
    A request with no reply has its argument in the slot. A
    connection starts with one reference at mount. Clone checks
    the low 32 request bits and copies one uint32_t into scratch
    after checking the user range. fd_file pins the source for
    the check of fuse_ops and the acquire load of file.priv.
    One release CAS publishes a mounted connection per open file.
    Losing mount frees its private allocation. Losing clone undoes
    its device count and reference with the source still held.
    Device counts are bounded by open files plus in-flight clones.
    The last device release aborts. Each caller of fuse_request
    holds a reference and fuse_conn_put frees at zero.
    A read's first chunk refuses EPERM before mount, then reads the
    call's room from the thread's saved user frame (user_frame:
    read's third argument; readv's iovecs, copied again from user
    memory by vfs_copy_in_chunk into the thread's chunk buffer,
    which the file layer fills only afterwards) and refuses less
    than FUSE_MIN_READ_BUFFER or 80 plus the advertised max_write.
    fuse_slot_in publishes this value with release ordering after
    fuse_reply_init accepts the reply, before the daemon returns.
    A reader already asleep across INIT checks the actual length
    too and answers an oversized request with EIO. Others take the
    thread's stage (the exec buffer's pack, under
    thread.stage_serial, as the frame descriptor's); later chunks
    copy out of it. The write checks the reply's header as Linux's
    fuse_dev_do_write does and hands the piece to fuse_reply. The
    misc major's open (files/netdev_glue.c) hands minor 229 to
    fusedev_open. FUSE_DEV_IOC_SELFTEST is ENOTTY unless the kernel
    was booted with "fusetest"; under it, 2 and 3 start a kernel
    thread that sends one request (the mount is mount(2)'s, u1d).
    fuse_selftest runs the interface against a kernel thread at
    boot and panics on a wrong answer. fuse_conn_dead(c) reads the
    abort word once, with no lock (files/fuse_mount.c's hint).
  files/mountcall.c, files/vfs.c and the fs_ops hooks for mount(2)
    and umount2(2) (PEB-1245, files/INVARIANTS.md, fs_ops).
    mount_type_in and mount_data_in hand the pointer the dispatcher
    checked to the emitted copy_in_str unchanged, with EXEC_STR_MAX
    and the thread's chunk buffer, SCRATCH_LEN and its scratch area
    (each at least that many bytes: ucopy_prims.h's static asserts),
    and read nothing else of the user. Before the walk sys_mount
    saves the NUL-terminated data on its stack (strlen at most
    SCRATCH_LEN - 1, empty when absent). Except on remount it
    resolves the type from the chunk buffer. fs_find_user reads
    the fixed registry, matching only types with user_mount and
    accepting a nonempty suffix after a dot only for subtype
    types. The target walk precedes all these errors. Remount
    takes precedence over refused flags, then type errors, then
    no_cover on directories (proc). The hook borrows the saved
    options and the walk pins the target through the call.
    files/fuse_mount.c (PLAN.md, u1d). ff_user_mount passes the
    saved length and source and subtype bits to the emitted
    fuse_opts_parse. It checks required options before the file
    descriptor and holds the connection from fuse_file_mount to
    fuse_conn_put. It checks for a busy directory before claiming
    the connection and aborts a claimed connection on a directory
    mismatch or vfs_mount failure. The filesystem's mount sets
    rdonly from ST_RDONLY before publication. It takes a reference
    to the connection for the instance, makes the root with the
    filesystem's and the mount's references, and starts the kernel
    thread that sends INIT and stores its outcome once (fuse_mount.c,
    init_thread: the instance outlives it, the unmount waiting for
    init_gone; a wrong answer aborts the connection); busy is
    fusefs_held's count under the node table's lock (files/
    INVARIANTS.md, fs_ops), and its answer of 0 stores the
    instance's DESTROY mark, read later by the same thread; unmount,
    run by vfs_umount after busy said no and the record was
    unpublished, sends DESTROY when the mark is set and INIT was
    taken (fusefs_destroy: fuse_request with no argument and a reply
    cap of 0, its answer ignored, its wait the connection's,
    killable), then aborts the connection,
    waits for the INIT thread, drains the table, finds the root's
    count 1 and no slot taken (a panic otherwise), puts the
    instance's reference and frees the instance. sys_umount2 holds
    the root across the optional expire and force_unmount hooks.
    It drops the reference on an expire error or passes it to
    vfs_umount, which consumes it. mount_stflags turns
    mount(2)'s flags into statfs's ST_* bits as the reference
    kernel's path_mount and flags_by_mnt do (u1e2), stored once in
    the instance at the mount. The type "tmpfs" (PLAN.md, w2g):
    tmpfs_user_mount calls tmpfs_args_of (files/tmpfs.c, below)
    with the saved string and length. It answers EINVAL for
    refused options, then ENOTDIR for a non-directory target.
    Otherwise it passes the parsed arguments including the flags
    to vfs_mount. tmpfs_expire and fusefs_expire check for other
    holders before exchanging the mount's expiry mark for 1.
  files/fuse_vnops.c and files/fuse_fs.h, the operations of the
    filesystem "fuse" (PLAN.md, u1e; files/INVARIANTS.md, vnode_ops,
    file_ops). Each operation builds the inline argument on its
    stack. WRITE appends at most SYS_WRITE_MAX bytes there or
    lends an immutable slice from a record_msg. fuse_mount.c sets
    a positive batch limit from INIT (zero means one page, upper
    bound FUSE_IO_MAX). Each operation follows Linux 6.12's fuse.h
    (static asserts where a
    structure has padding), calls fuse_request holding no lock, and
    hands the reply's buffer and the count fuse_request gave, and
    nothing else, to fuse_reply.c's reader of that shape. READ
    fills a direct chunk or one unpublished frame capped at its
    capacity. READDIR uses the open file's FUSE_DIR_BUF bytes.
    READLINK uses PATH_MAX_KERNEL bytes with cap one fewer and a
    NUL stored after the count. MKNOD, MKDIR, LINK and SYMLINK use
    the entry reader and check the type. MKNOD takes a regular
    file, socket or FIFO type and at most 12 permission bits.
    rdev and umask are zero. A full entry's node id is
    available for FORGET even when the reader rejects its attributes.
    UNLINK and RMDIR set the reply cap to zero. A hit rejected for
    a type change records its immediate FORGET in the vnode's atomic
    forgotten count while holding a reference. Eviction subtracts
    that count from the entries fnode_get took, once only the table
    holds the vnode. node_for makes a vnode with one reference
    that nothing else names and gives it to fnode_get;
    what fnode_get does not keep it frees unreferenced; a child
    takes its reference to its parent after it is in the table, the
    caller's walk holding the parent meanwhile. ff_release runs for
    a vnode fnode_evict gave up and its caller put: it frees the
    vnode and puts the parent. fusefs_held reads the table's words
    and each vnode's count under the table's lock and compares each
    with the table's one and its children's. pos_begin and pos_end
    release and retake the file's pos_lock, which the file layer
    took and will release (files/calls.c), around a mark stored
    under it; a waiter on the mark is sleepq_wait on that word,
    uninterruptible, for FF_SIG_TICKS at a time, and leaves when
    fuse_fatal says its thread is dying. fuse_reply_prims.h's
    fuse_rd8, fuse_rd32 and fuse_rd64 read exactly the 1, 4 and 8
    bytes at the address given (a memcpy: no alignment assumed),
    which is what fuse_reply_run.lean's trace records of each read.
    fusefs_statfs (u1e2) sends STATFS with no argument for the
    held vnode's node into an 80-byte buffer with that cap, and
    copies only what fuse_reply_statfs took. WRITE uses only the
    count accepted by fuse_reply_write. FLUSH, FSYNC and FSYNCDIR
    take no reply bytes and cache ENOSYS by atomic stores. The mount
    copies ST_RDONLY into m->rdonly before publication.
  files/vfs.c's vfs_statfs, files/calls.c's statfs_of, vn_statfs and
    file_statfs, files/initramfs.c's ifs_statfs (u1e2): the struct
    statfs zeroed, the filesystem's fs_ops.statfs called on a vnode
    the caller holds (ENOSYS without one), frsize and ST_VALID as
    Linux's statfs_by_dentry; a file with no vnode answered without
    a call (pipefs's, anon_inodefs'); the 120 bytes copied into the
    thread's scratch area, at least STATFS_LEN (a static assert of
    the structure's size in vfs.h), for the dispatcher's copy out.
  files/wcount.h (`[PEB-1198]`). The signed vnode word starts at
    zero. Each successful CAS takes one unit on the permitted side.
    Locked adds return units. The callers pair every unit with a
    live reference, including rollback, as specified in files/ and
    proc/INVARIANTS.md. The image wrappers call the emitted vnode_get
    and vnode_put. The separate word is outside proc/mm.lean and
    files/vnode.lean. files/wcount.lean proves the atomic model.
  files/vfs.c's file_for_vnode takes a filesystem's own file_ops for
    a regular file and a directory (vnode_ops' reg_fops, dir_fops)
    after its own refusals (EISDIR, EROFS), and refuses a character
    device node of a filesystem that sets nodev (EACCES) before the
    device table is read: a daemon's device node opens no device.
  concurrency/adaptive.h and lockorder.c, the class fuse (files 6,
    concurrency/LOCKORDER): after mount in the enumeration and in
    the checker's key, so a node table's lock is taken under the
    mount lock (an unmount's busy) and never the reverse;
    ADAPTIVE_NCLASS is 15, within NSLEEPQ (then adaptive_prims.h's
    static assert; since the lending switch lendlock2.h's, since
    the hand-off switch gatelock2.h's, of
    equality), and the band of a class's chains is still one.
  concurrency/adaptive.h and lockorder.c, the class tmpfs (files 7,
    concurrency/LOCKORDER): after fuse in the enumeration and in the
    checker's key; originally shared by a tmpfs's name lock and its
    nodes' locks at ADAPTIVE_NCLASS == NSLEEPQ == 16. Since PEB-1118
    NSLEEPQ is 32 (scheduler/sleepq.h), gatelock2.h asserts
    ADAPTIVE_NCLASS <= NSLEEPQ, and the two cap-forced shares are
    split at equal rank with cross-forbidding in lockorder.c:
    unixname (files 3, unix_name_lock) beside pipe, and tmpnode
    (files 7, struct tmpfs_node::lock) beside tmpfs (ADAPTIVE_NCLASS
    was then 18). Nesting either way still panics. PEB-1254 adds
    blk (files 8) for disk_lock, after both tmpfs classes.
  files/procfs.c and files/procfs.h, the filesystem type "proc"
    (PEB-1211; files/INVARIANTS.md, "The /proc filesystem";
    syscall/ABI.md), mounted read-only on /proc at boot and by
    mount(2). Trusted whole: nothing of it is emitted. A lookup
    makes a vnode that holds its parent and owns its link text; an
    open owns a snapshot of its bytes or directory entries, freed
    at the file's last put. What it reads of a process it reads
    under proc_lock, pinning the mm or the descriptor table there
    and dropping proc_lock before locking either (the mm only while
    replacing_mm is clear: proc/proc.c brackets exec's swap). No
    lock is held across vfs_path_of; tmp_name's walk takes the
    tmpfs's name lock alone; no node holds a process, a table or an
    mm past the call that made it. For stat and status it samples
    thread states atomically under proc_lock. A pinned mm supplies
    the VMA walk for stat and maps. A proc_lock snapshot of the
    leader's name supplies comm, cmdline, stat and status.
    Each copied VMA pins its own backing for the reverse walk.
    sys_sysinfo (PEB-1222) fills 112 scratch bytes from boot
    time, frame counts in bytes and the live thread count under
    proc_lock. The emitted dispatcher checks and copies the result.
  files/flock.c and files/flock.h, advisory locks (PEB-1212;
    files/INVARIANTS.md, "Advisory file locks"; syscall/ABI.md):
    flock(2) and fcntl's three record requests. Trusted whole:
    files/fcntl.lean's lock_tr proves the request's lookup and put
    and takes posix_lock's answer as arbitrary. A vnode's list of
    ranges, the list of sleeping requests and a file's flock_v are
    under mount_lock. Only close tests the atomic list head for
    NULL outside that lock (PEB-1217). Edits publish the final
    head with release ordering. A grant checks the slot under the
    table lock and holds it through publication. The table lock's
    owner exchange orders slot removal before close's acquire
    load. On a nonempty sample file_close_put reloads the head
    under mount_lock and drops the table's records on the vnode
    before the put. Every kmalloc is before
    the first change to the list. A wait samples the vnode's
    lock_seq under mount_lock, releases every lock and sleeps on
    that word; every removal or conversion advances it and wakes.
    A flock entry pins its vnode until its removal; the pin is put
    outside mount_lock.
  FUSE paging (PEB-1259). files/fuse_vnops.c and fuse_fs.h own
    one slot per resident offset and the epoch and size of each
    regular node. Trusted to drop locks for IPC, pass the actual
    saved and current epochs to cache_publish, pad the final frame
    and discard stale or duplicate fills. proc/sys.c retains the
    file. Each invalidation
    scans 32 buckets plus at most one slot per resident frame,
    with at most one matching reverse walk per slot and a separate
    walk for shrink. frame_table.c alternates queue preference
    for faults and exec allocations. A buffered read supplies
    its own node, pinned by the file. Only a node still linked
    under frame_lock can be taken for this scan.
    For PEB-1257, hal/user.c and proc/sys.c retry denied writes
    through the pager. VMA access bounds the retry. vm/space.c
    trusts FRAME_OWNER_FUSE to identify a canonical frame, keeps
    shared write access at fork and copies private bytes with
    atomic loads. proc/mm_alloc.c drains retired mappings unlocked.
    The msync primitive walks at most USER_VMA_MAX records per
    lookup and advances at least one page per sync. The file
    and object pins must outlive the call.
    Under page_lock the FUSE code tracks one dirty bit per slot
    and one writable file pin per dirty node. A batch has at most
    one entry per resident frame. Each entry requires one reverse
    walk and at most FRAME_SIZE requests for a positive max_write.
    The sweep and shootdown must finish before clearing dirty.
    A concurrent fault can set it again during IPC. Both reclaim
    checks require a clean slot outside writeback.
    fuse_mount.c starts one fusewb at registration. Trust the
    worker to take one vnode pin per queued node, keep the mount
    busy through vnode_put and publish completion last. Enqueue
    and dequeue are constant time. mountcall.c runs sync outside
    mount locks with the root held, after any forced abort.
    FUSE FIFO operations under frame_lock take constant time.
    A scanner visits at most 32 heads, pins a frame and rechecks
    identity and counts under page_lock. Last release transfers
    storage to any active scanner before dropping the parent.
    On a local fill allocation failure cached_read releases
    page_lock before frame_reclaim. No position lock or builder
    reservation crosses the scan. A successful scan retries the
    lookup. Otherwise direct_read bounds the reply by the caller's
    remaining span, EOF and page end. cached_read checks the epoch
    and exact byte count before accepting that reply.
    Last close checks the handle's pressure flag after all readers
    have left. A trim uses the same invalidation bound and skips
    nodes with gate intent, fork builders or reverse links.

  Clean archive eviction (PEB-1208). hal/user.c and proc/sys.c forward
    allocation failures in thread context. memory_management/page_alloc/
    frame_table.c checks the caller's free frame threshold before
    one unlocked batch. Faults and exec use USER_FRAME_RESERVE.
    Buffered FUSE reads double it for fork and copy on write.
    files/initramfs.c
    supplies FIFO and bucket links, immutable provenance, scanner pins,
    ordered count loads and both gate transitions around cache_sweep.
    These adapters implement the inputs and effects of files/reclaim.c.

  The shared page cache's trusted parts (PEB-1207; doc/
    shared-pager-design.md; files/INVARIANTS.md, "File paging";
    proc/INVARIANTS.md, "File mappings"; vm/INVARIANTS.md, "Shared
    file translations"). files/vfs.c's cache_init, cache_enter,
    cache_wait, cache_changed and cache_wake: an object's odd ID,
    given once, and its gate, a sequence word under the object's
    lock that a waiter sleeps on with no lock held. files/tmpfs.c's
    tmpfs_page_get, tmpfs_dirty, begin_change, revoke and
    tmpfs_growth, and files/initramfs.c's ifs_page_get: a page
    handed out carries one frame reference taken under the
    object's lock; a size change sets intent, waits for fork's
    builders, advances the epoch and calls the sweep with no files
    lock held. proc/mm_alloc.c's rmap_link, rmap_remove,
    cache_sweep and the builders' reservation, and proc/sys.c's
    proc_fault, edit and futex_keys: the reverse links, the sweep
    that pins an mm by mm_try_get under the object's lock and
    unmaps under the mm's, the fault's publication under mm,
    object and space in that order, and the futex key read in one
    section of the mm's lock with the edit sequence saved.
    vm/space.c's space_unmap_match, space_header_get and
    space_header_put, memory_management/page_alloc/frame_table.c's
    frame_count_inc (a count that would wrap panics), and
    scheduler/sleepq_prims.h's sleepq_stale, sleepq_compare and
    sleepq_move_key. Emitted and proved beside them: the decisions
    in files/page_cache.lean, proc/rmap.lean, proc/futex.lean,
    proc/vma.lean, proc/pager.lean, files/rw.lean (file_growth)
    and vm/space.lean (space_file_prot), mm_try_get
    (proc/mm.lean), and the sample and the checked requeue
    (scheduler/sleepq_checked.lean). That the C records are the
    models' (proc/rmap_model.lean) is trusted.
  proc/sys.c, sys_futex and futex_deadline (PEB-1261). Trusted to
    reject a failed word range before key lookup or access, validate
    the copied timespec and saturate it at INT64_MAX nanoseconds,
    select the clock and round up to ticks. Fault retries are capped
    at UACCESS_COW_TRIES. Each wake batch takes at most FUTEX_BATCH
    waiters. The waiting thread publishes its nonzero mask before
    enqueue and preserves it across requeue. The mask expression
    in scheduler/sleepq.lean's next_on is trusted to read that field
    under the bucket lock and test intersection in constant time.
    The model allows either answer. The wrappers in sleepq.h pass
    zero to disable filtering for ordinary kernel wakes.
  files/tmpfs.c, the tmpfs's glue, and the core's paths to a
    filesystem that can be written, in files/vfs.c, files/calls.c
    and proc/exec.c (PLAN.md, w2b; files/INVARIANTS.md, "The tmpfs";
    syscall/ABI.md). tmpfs.c: the primitives of tmpfs_dir.c and
    tmpfs_pages.c are as files/tmpfs_prims.h says. Since w2d
    (2026-11-17) a directory is handed to tmpfs_dir.c as its vnode
    (its storage node since x-tmpfs-busy: "The count of uses", below),
    a node has a `state` and a `parent` word that tmpfs_dir.c alone
    writes under the tmpfs's lock, the mount's root is made a
    directory by tmpfs_dir_root, ".." is tmpfs_dir_parent's answer,
    create and unlink pass kd 0 and wd 0, mkdir and rmdir pass 1,
    and return the emitted function's error. release (the storage
    node's since x-tmpfs-busy) calls orphan
    at the count's zero, frees the node and its frames, then puts
    the parent reference with neither tmpfs lock held. The remove's
    tmpfs_unlinked wrapper sets the exact removed node's ctime
    after the name lock's release and before putting the name's
    reference (its body as modeled is vnode_put; the attributes are
    outside the directory model). There is no earlier lookup's
    node taken for the removed one: test/tmpfs_unlink/run.py forces
    that replacement race on these C bodies. readdir answers no
    entry for a removed directory, and the parent's inode for a
    live directory's "..". As before: (a name compared
    and copied whole, at most NAME_MAX bytes; a new frame zeros and
    its owner the tag asked, none at USER_FRAME_RESERVE free; a
    frame freed is one the caller alone has). A node and a name's
    record are kmalloc'd by the one caller that then holds them,
    outside every section, and freed by the one that holds them: a
    record by the create that found the name taken or the unlink
    that took it out, a node by release, which frees its index's
    frames first and which only vnode_put's zero calls. The name
    lock is taken inside the seven emitted functions only; a node's
    lock by lock and unlock for the core and around the three
    sections of tmpfs.c itself (an open's truncation, a release's
    detach, getattr's read of the size); the two never together. A
    file's size is written under its node's lock only. read and
    write turn a byte range into pages, one run a page, each inside
    the caller's buffer and inside one frame; a write past
    TMPFS_FILE_MAX is EFBIG. The mount's root is made with the
    mount's reference and inode 1, its limit half of frame_total;
    statfs samples room and the limit separately (PEB-1196).
    The options, the node count and the unmount (PLAN.md, w2g).
    tmpfs_args_of hands the emitted tmpfs_opts_parse the string and
    the length its caller gives (a string's strlen, which the
    dispatcher's copy bounds at SCRATCH_LEN - 1, or the boot's empty
    one) and turns its answer into pages as shmem_parse_one does:
    bytes rounded up to a page, a percentage p of frame_total as
    DIV_ROUND_UP(4096 * p * frame_total / 100, 4096) computed as 40 *
    A + 96 * A / 100 with A = p * frame_total (p at most
    TMPFS_PCT_MAX, the parser's bound, so no product passes 64 bits
    while frame_total is below 2^37), pages as given; the limits not
    given half of frame_total; the root 1777, uid and gid 0, unless
    given. The mount takes only a struct tmpfs_args (EINVAL for any
    other source), and a limit of 0 is none: `limit` is then
    frame_total, which `used` cannot reach before the reserve, and
    statfs answers 0 for the blocks. A node is charged to the
    mount's `charged` under the name lock below `nlimit` (none at 0),
    and counted in its `nodes`, before it is allocated (since w2f a
    hard link's name is charged too, below), and given back by its
    release before the
    parent's put (which stays the release's tail call), so the mount
    is touched after it only through a node still held or counted;
    the root is
    charged at the mount. A create or mkdir refused at the limit
    answers a name that is there (EEXIST with O_EXCL or mkdir, else
    its node, by tmpfs_dir_lookup) before ENOSPC.
    The count of uses (PLAN.md, x-tmpfs-busy and x-tmpfs-held-emit;
    files/INVARIANTS.md, "A tmpfs's busy answer is a count"). A
    node is two: the storage node, the filesystem's own record
    (`own`, which is what tmpfs_dir.c is handed and what tmpfs_nd
    finds the node from; a record's node word and a parent word
    name one; its nlink is the records), and the vnode (`v`, at its
    head), the one in the rest of the kernel's hands, in use while
    its count is not zero. The three functions that keep `held`,
    the count of the nodes in use, are emitted and proved
    (files/tmpfs_held.c from files/tmpfs_held.lean:
    tmpfs_hand_out, tmpfs_held_release, tmpfs_held_busy), with
    files/tmpfs.c, files/vfs.c and the emitted vnode.c and mtabd.c
    as their test. What is trusted of tmpfs.c is that it is that
    test, line by line (files/INVARIANTS.md's Relies on). (1)
    node_of and node_own tell the vnode and the storage node apart
    by their tables of operations and panic on the wrong one, so
    no count is moved on the wrong word and tmpfs_hand_out's `n`
    is the node of both. (2) Every vnode an operation of
    tmpfs_vops answers through *out is &n->v after hand_out(n),
    which calls tmpfs_hand_out(n->tf, n) and nothing else, holding
    one reference on n's storage node (a lookup's or a parent's,
    taken by tmpfs_dir.c inside the name lock's section; a
    maker's, node_new's) and no lock; nothing else here stores a
    vnode's count but tmpfs_mount (the root's 1, by an exchange,
    after `held` 1, an exchange too since x-tmpfs-held-emit, as
    the model's are; before the mount's record exists). (3) The
    vnode's release (tmpfs_vnode_release, tmpfs_vops.release)
    calls tmpfs_held_release(n->tf, n) and nothing else: the mount
    is read from the node before the call, since the node may be
    freed inside it. (4) The storage node's release
    (tmpfs_release, tmpfs_storage_ops.release) is what vnode_put
    of &n->own calls at zero: it panics where the vnode's count is
    not zero (release_reads_zero: it is), takes the orphan's
    parent word under the name lock, frees the node and puts that
    parent's storage reference last, with no lock. (5) busy
    (held_beyond) is tmpfs_held_busy(tf), called by tmpfs_busy
    under the mount lock (files/mtabd.c's mount_remove: LOCKORDER's
    tmpfs after mount) and by tmpfs_expire, whose answer nothing
    acts on but a mark. (6) That the emitted vnode_put calls a
    vnode's release once for each zero of its count, with no lock,
    and that the rest of the kernel takes a tmpfs vnode's count
    from zero nowhere and calls an operation of one only across a
    reference to a vnode of its mount (vnode_get is of a vnode
    held: files/vnode_inv.lean, get_live; mount_root_get of a
    published mount's root, under the mount lock).
    unmount, after busy said 0, the record unpublished and its two
    references to the root put (`held` 0, or a panic), walks the
    tree by each node's `scan` word, down to each directory and up
    by its parent word, takes each record's and each parent word's
    reference off its storage node's count, and frees each record,
    each node's frames (the index detached under its node's lock,
    then tmpfs_tree_free) and each node, a directory after its
    names, panicking at a node whose storage count or vnode's count is
    not then zero and where `nodes`, `charged` or `used` is not 0 at
    the end; nothing else can
    reach the mount by then. tmpfs_expire: EBUSY where
    tmpfs_held_busy says in use, else the mount's mark exchanged
    (EAGAIN the first time). start.c's mount of /tmp goes through
    tmpfs_args_of with the empty string and ST_RELATIME.
    vfs.c: a regular file's write goes to the vnode's write with
    the position, or the end for O_APPEND, and moves the position
    by the count taken, at most n (a panic otherwise);
    file_for_vnode refuses a writing open of a file whose
    filesystem has no write (EROFS), asks the filesystem's open once
    the file is made, and frees the file where that refuses.
    calls.c: pos_lock takes a regular file's data lock under its
    position lock and pos_unlock releases it first; open_resolve
    sys_unlinkat, sys_mkdirat and sys_rmdir walk to the parent
    (vfs_lookup_parent), put
    the directory's reference on every path, hand the filesystem
    the name the walk stored and its length, with no "." or "..",
    no empty name and no name before a slash but as their comments
    say, and answer Linux's errors in the order user/t_tmpfs.c
    measured; the dirfd is Linux's int (its low 32 bits, sign
    extended), mkdir's mode is masked by umask, and open_resolve
    hands back one reference or none. open_atflags suppresses the
    last follow for O_NOFOLLOW or O_CREAT with O_EXCL and no O_PATH.
    For a create with a trailing slash open_resolve walks only to
    the parent and drops its reference on success. This leaves a
    final link's atime untouched (user/t_tmplink.c).
    mkdir drops the caller's
    setuid/setgid bits and keeps sticky; a setgid parent's group,
    read under its node lock, is inherited by a new file and a
    directory, and its setgid bit by a directory.
    exec.c: image_read takes the vnode's data lock around its read
    where the filesystem has one. start.c mounts a tmpfs on the
    initramfs's /tmp before the first user thread and panics where
    it cannot.
    The attribute calls (PLAN.md, w2c). tmpfs.c: tmpfs_frame_zero
    zeroes [z, FRAME_SIZE) of the frame and nothing else, z at most
    FRAME_SIZE; a truncation (tmpfs_truncate, under the node's lock)
    asks the emitted cut for page pg = the first wholly at or past
    the new size and zeroes page pg - 1 from size % FRAME_SIZE, then
    stores the size last, and frees what the cut detached after the
    release; setattr sets the KATTR_* fields it is asked, the type
    bits of the mode never, the ctime always, in one section of the
    node's lock; every time a node holds, and its owner, group,
    permission bits and page count, is written under its node's lock
    only (a directory's at a create or an unlink, after the name
    lock's section; an unlinked node's ctime while the name's own
    reference still holds it, after the name lock is released);
    a time is clock_ns's
    CLOCK_REALTIME or one utimensat gave. vfs.c: a regular file's
    read and write go through file_pos_word, the calling thread's
    pread64 or pwrite64 offset while exec_buf::pio_on, else the
    file's position. calls.c: the attribute calls hand the
    filesystem's setattr a vnode they hold a reference to and put it
    on every path; ftruncate only of a regular file open for
    writing; pread64 and pwrite64 set pio_on and pio_off around one
    emitted copy (rw.c), holding only the data lock if present, and
    clear pio_on before the put, on every path; open_resolve masks a
    create's mode by the context's umask word, read with one load.
    proc/sys.c's clock_ns is exported (proc/proc.h).
    The links (PLAN.md, w2f; files/INVARIANTS.md, "Links").
    In tmpfs.c symlink makes an S_IFLNK | 0777 node. Before
    insertion link_text sets the immutable size and copies the text
    with its NUL. Short texts use kmalloc. At TMPFS_SHORT_LINK
    bytes or more, page zero holds the text and pages is one.
    The bound including the NUL fits a frame. Make and find run
    under the private node's lock. Failure drops the node. Release
    and unmount call free_contents, which frees only short texts
    directly and returns the page via the ordinary index teardown.
    In vfs.c walk_push calls readlink with zero capacity on a
    followed link with that operation. tmpfs_readlink copies at
    most the capacity and applies the mount's atime policy under
    the node lock.
    Neither operation changes the text or its lifetime.
    tmpfs_dir_insert's
    `nw` obligation (PEB-1105). tmpfs_make passes nw 1 only
    for a node returned by node_new. Its allocation and field
    initialization publish no pointer. The new node stays private
    until tmpfs_dir_insert publishes it. The maker calls hand_out
    on that node only after successful insertion. tmpfs_link
    passes nw 0. Link refuses a directory (EPERM)
    and a node of another tmpfs or filesystem (EXDEV), charges one name
    to `charged` below `nlimit` (at the limit a name that is there is
    EEXIST, else ENOSPC), counts it in the node's `xnames` before the
    insert, and hands the insert the node with kd 0 and nw 0 (no
    unlocked nlink read: tmpfs_dir_insert refuses a node whose nlink is
    0 under tf->lock with ERR(ENOENT)); where no name was made,
    :632-635 free e and give back one of xnames via xname_giveback on
    the same undo path as a removed directory.
    tmpfs_unlinked gives one of the removed node's xnames back, if it
    has one, before putting the name's reference; release gives back
    what is left of them. So every link's charge is taken out of
    `charged` once. busy counts references from outside and no
    names (above), so a node of several names is one node to it;
    unmount frees a file at its last record (its nlink counted down,
    nothing else reaching the mount) and panics where `charged` is
    not 0 too. statfs's free nodes are `nlimit` less `charged`, floored at zero.
    Rename (PEB-1060). calls.c checks the low 32 flag bits and
    walks each copied path to its parent, keeping both references
    through the operation. It refuses cross-mount, dot, root and
    read-only cases before dispatch to the filesystem. tmpfs.c
    passes the storage nodes, actual slash suffixes and no-replace
    bit to tmpfs_dir_rename. The mounted word is that of the public
    vnode. After the name lock is released tmpfs_renamed stamps the
    parents and pinned source and puts the temporary reference. It
    calls tmpfs_unlinked for a replaced name and frees its record.
    calls.c: vfs_path2_in hands copy_in_str the chunk buffer and
    EXEC_STR_MAX (E2BIG answered ENAMETOOLONG); sys_linkat and
    sys_symlinkat read link's old path and symlink's text there and
    the new path in the path buffer, walk the old path from its
    dirfd (lookup_at: its last link followed only for
    AT_SYMLINK_FOLLOW; AT_EMPTY_PATH with an empty path the file
    the descriptor names), the new to its parent (new_name, over
    parent_of), put every reference they take on every path, hand the
    filesystem the name the walk stored, never ".", ".." or an empty
    one, and answer Linux's errors in the order user/t_tmplink.c
    measured; EXDEV where the two vnodes' mounts differ, EPERM for a
    directory, before the filesystem's link. open_resolve, where a
    create (not O_EXCL, not O_NOFOLLOW) answers a link, hands it to
    create_through, which walks the link's text to its parent from
    the link's directory (vfs_lookup_parent), creates the last name
    there, follows a link found again at most SYMLINK_MAX times
    (ELOOP), and puts each link and directory once on every path,
    the link only after the create has copied the name that points
    into its text.
    A read-only mount (PLAN.md, x-tmpfs-rdonly; files/INVARIANTS.md,
    "A read-only tmpfs"). vfs.h: struct mount's rdonly word and
    vnode_rdonly, which reads v->mnt (NULL: not read-only) and its
    word with plain loads. vfs.c: mount_alloc stores 0 in the word
    of every record it claims; file_for_vnode refuses a writing
    open of a regular file on a read-only mount (EROFS) after a
    directory's EISDIR. tmpfs.c: tmpfs_args_of sets ST_RDONLY for
    the parser's sbro 1 (never clears it), and sets or clears
    ST_SYNCHRONOUS and ST_MANDLOCK for sbsync and sbmand 1 or 2,
    over the bits its caller gave; tmpfs_mount stores rdonly from
    ST_RDONLY before it hands back the root, so before mount_add
    publishes it; a read's atime is not moved on a read-only mount.
    tmpfs.c: tmpfs_user_mount hands tmpfs_args_of
    mount_stflags(flags), whose bits now hold ST_MANDLOCK for
    MS_MANDLOCK, and stores nothing over its answer. calls.c, each
    asking vnode_rdonly of the vnode the reference kernel's check
    reads: open_resolve, and create_through for a create through a
    dangling link, of the parent before a create (ENOENT kept for
    open_creates' EROFS); can_link and can_symlink of new_name's
    parent, after its EEXIST and ENOENT; open_truncates of the file;
    remove_at of the parent after the path's dots and before the
    lookup; sys_mkdirat of the parent after the lookup's EEXIST;
    setattr of the vnode, before the filesystem's setattr, which it
    then does not call; read_only (access's W_OK) of anything but a
    character device. A tmpfs's changing operations have no other
    caller.
    A tmpfs's remount (PLAN.md, x-tmpfs-remount; Linear PEB-1109;
    files/INVARIANTS.md, "A tmpfs's remount"). mountcall.c: sys_mount's
    remount arm (MS_REMOUNT, before the refused flags' and the type's
    checks, so MS_BIND and MS_MOVE beside it are ignored as the
    reference kernel ignores them): the target walked first, then
    mount_rooted_at's answer — EINVAL for no mount's root and for any
    mount without a remount hook, else tmpfs_remount with the
    data string and mount_stflags(flags); the type string unused.
    tmpfs.c: tmpfs_remount parses the data by the emitted parser and
    tmpfs_args_fill (tmpfs_args_of's body, split for it), reads the
    rdonly word under the mount lock, and for a mount becoming
    read-only stores the word with an exchange and reads the writer
    open's count after it, EBUSY with the word put back on a count not
    zero, before checking either limit. EINVAL also restores the word.
    Trusted for PEB-1237 (mountcall.c, tmpfs.c). mount_stflags
    gives strict priority over noatime and noatime over relatime.
    With no atime option on remount it passes TMPFS_KEEP_ATIME.
    Under mount_lock tmpfs_remount replaces that private bit with
    the old atime bits before publishing stflags. Under the node
    lock accessed reads stflags with acquire ordering for files,
    directories and links. It skips read-only mounts, ST_NOATIME
    and directories with ST_NODIRATIME. Only ST_RELATIME gates
    the update on the age of atime or its order with mtime and
    ctime. tmpfs_getdents releases the node lock before readdir.
    Its done starts at zero and grows by dirent_pack's answer
    within n. Only a packed entry advances the cookie. Directory
    read returns EISDIR and SEEK_CUR uses seek_pos as in dir_ops.
    Trusted for PEB-1247. O_PATH drops O_NOATIME in files/vfs.c.
    F_SETFL in files/calls.c changes only O_APPEND, O_NONBLOCK
    and O_NOATIME. A zero-byte directory read returns EISDIR.
    Under the data lock a scalar zero-byte read passes NULL
    and length zero to the vnode read. Neither tmpfs.c nor
    files/initramfs.c touches the buffer or moves the offset.
    Empty iovecs bypass this step. tmpfs reads and getdents
    skip accessed for O_NOATIME. proc/exec.c passes false for
    a direct image read.
    Trusted for PEB-1196 (files/tmpfs.c). At mount used is zero,
    room equals limit, the root alone is charged and bnone selects
    frame_total for a missing page limit. After publication the
    emitted page program alone changes used, room and limit.
    tmpfs_remount serializes with mount_lock, rejects a finite limit
    over none and holds the name lock across the charged test and
    commit for nr_inodes. Every later name_charge holds the same
    lock through its add. Concurrent returns only subtract. The
    caller passes tmpfs_resize a goal no larger than TMPFS_OPT_MAX,
    including removal to frame_total (bounds above). The private
    balance plus goal thus fits uint64_t. Resize is last to fail,
    restoring all room taken and leaving limit alone on EINVAL.
    Only success commits bnone, nlimit and stflags. At teardown
    tmpfs_unmount also checks room equals limit. tmpfs_statfs reads
    each word once, caps free blocks at the sampled total and
    subtracts charged only where it fits. The arithmetic is
    statfs_bounds, the use of it here is read. The writer count is
    `wopen`, moved by locked adds and subtracts only: raised at
    tmpfs_open, which reads the word after the raise and answers EROFS
    giving the unit back on it (the protocol of files/INVARIANTS.md,
    both sides full barriers, x86's locked instructions); given back
    at tmpfs_file_release, the release of the tmpfs's regular file's
    table (tmpfs_vops's reg_fops), called by files/vnode.c's file_put
    at the file's last reference. vfs.c: the core's regular file's
    read, write and lseek exported as vfs_regfile_* for that table;
    FUSE uses file_pos_word directly. What is read, not proved:
    that the locked add and exchange
    are the full barriers the protocol's argument needs (x86's locked
    instructions are), that every failure after a raise meets the
    release or an explicit undo (files/INVARIANTS.md enumerates them),
    and that files/tmpfs_remount_sim.py's model of the two sides is
    the C's.
  files/calls.c's file_ioctl handles FIONBIO on the file held by
    sys_ioctl after its O_PATH check. sys_ioctl_len returns zero,
    so the dispatcher passes arg unchanged and makes no copy back.
    The trusted check arg <= USER_TOP - sizeof(uint32_t) bounds
    the four bytes passed to the emitted copy_in_scratch. Only a
    complete copy changes flags, by a release atomic OR or AND of
    O_NONBLOCK or its complement. No reference count changes.
    The size lookup and emitted sys_ioctl both narrow requests by
    their uint32_t parameters. FIONREAD also has dispatch size zero.
    A successful operation initializes four scratch bytes before
    the same address bound and copy_out_scratch. Regular files use
    the low word of size minus position under the position lock,
    with the data lock on tmpfs. A FUSE GETATTR runs before either
    lock. No lock spans the user copy.
  files/memdev.c's random_read passes the kernel buffer and n to
    random_bytes and returns n. read_chunk checks n <= SYS_WRITE_MAX,
    bounded by RANDOM_REQUEST_MAX at compile time. No lock spans
    the call. The generator's leaf sections still take at most 16
    steps each (random/INVARIANTS.md). No new interrupt masking
    affects INTR_OFF_MAX. random_poll and random_ioctl return
    constants. Writes reuse mem_write without changing RNG state.
  files/memdev.c's null_ioctl, MEM_GETFRAMES (files/mem.h; PLAN.md,
    m2): /dev/null's own request, ENOTTY for any other. It writes
    MEM_FRAMES_WORDS words to the scratch area the dispatcher sized
    by sys_ioctl_len (files/calls.c, which asks mem_ioctl_len after
    the terminal's): frame_nfree; for each owner tag 1 to 15 the
    entries of the frame table whose owner word reads it; then
    kstack_nfree, thread_cache_free and thread_live; each a relaxed
    atomic load of an aligned word. It writes no kernel word and
    takes no lock: one pass of frame_count steps, preemptible, so no
    section or masked stretch grows with it. A word another CPU
    changes during the pass is read before or after the change, so
    the census is the table at one instant only while no CPU
    allocates or frees; its reader (user/t_frames.c) takes two reads
    that agree after the reaper's period. MEM_GETTOUCH (new
    2026-11-16, m5b), beside it: MEM_TOUCH_WORDS words, relaxed
    loads of space_first_writes, space_first_reads (vm/space.c)
    and xcall_user_flushes (concurrency/xcall_handlers.c); no lock,
    no kernel word written; its reader is user/t_touch.c.
    MEM_GETSCHED (new 2026-12-02, PEB-1137), beside them:
    MEM_SCHED_WORDS words, ticks_read and the sums over the CPUs
    of ccb.below_ticks and ccb.kept_ticks (scheduler/sched.c,
    sched_below_ticks, sched_kept_ticks: relaxed loads of words
    each CPU's tick stub alone writes) and, since 2026-12-11
    (PEB-726), of ccb.worse_picks (sched_worse_picks: a word each
    CPU's sched_enqueue_home alone writes, in a pass); no lock, no
    kernel word written; its reader is user/t_slice_c.c.
  arch/x86_64/hal/user.c's syscall_glue counts thread.sys_serial up
    before each dispatch, the thread's own word: a call in progress
    is named by it, and a restarted call is a new one. After read
    and readv, if the socket state belongs to this call, syscall_glue
    uses inet_read_done to release UDP frames and finish any TCP
    receive, even on a fault reading a later iovec. It returns
    EFAULT for an incomplete TCP payload despite earlier progress.
  files/vfs.c's MNT_EXPIRE mark (PEB-1104). mount_alloc clears it
    on each claim. walk_init records whether this is vfs_lookup_umount
    in the walk's own frames. walk_link, with the step's vnode held,
    clears a set mark on its mount by atomic exchange except on that
    walk. Neither word affects the walk's answer or references.
  files/vfs.c's mount records, mount lock and mount_busy, and its
    two callers of files/mtabd.c (files/mtabd.lean, the mount table
    after boot; PLAN.md, u1b). The records are a pool of MOUNT_MAX,
    static, linked into the table's list by vfs_init with the emitted
    mount_link before any other CPU reads the list, and never
    unlinked or freed: to files/mtab.lean's readers the list is a
    constant, to files/mtabd.lean a record is a number that names
    the same two words for ever. mount_alloc claims a free record by
    a compare-and-swap of its state (the model's claim: the same
    instruction) and answers ENOSPC with none; mount_free is an
    exchange of the state to 0, called only by the claimant of a
    record whose words are NULL (after a refusal, after
    mount_remove's 0). mount_lock is an adaptive lock of class mount
    (concurrency/LOCKORDER), taken by the emitted functions through
    the lock's specification. mount_busy(m) is the filesystem's
    fs_ops.busy, not zero where there is none: to the model any
    answer, so no theorem depends on it; that an unmount is not made
    while a vnode of the mount is referenced does, and is the
    filesystem's to make exact against its own lookups (files/vfs.h,
    fs_ops). vfs_mount over a vnode claims a record, has the
    filesystem mount with no lock held, and calls mount_add with
    that record, the vnode its caller holds and the root the
    filesystem made for the record, putting the root and freeing the
    record on a refusal; vfs_umount calls mount_remove with the
    record the root's mnt names and the root its caller holds, then
    the filesystem's unmount and mount_free: the calls
    files/mtabd.lean's test makes, in its order, read. vfs_pivot
    also moves covered references and mounted flags under mount_lock
    and updates matching context slots as in files/INVARIANTS.md.
    proc/proc.c copies a private context under proc_lock before
    publication. files/calls.c pins the pivot arguments and cwd_fd
    returns one vnode reference on success, none on error. The
    boot's judge
    is start.c's mount_selftest, with a filesystem of one directory
    of its own (its busy is one word's test, exact).
  files/vfs.c's vfs_path_of, name_in and listed_ino, getcwd's path
    (files/cwdcall.lean's use; files/vnode.lean's `pathOf` by its
    references, files/vnode_path.lean and files/calls_vn_path.lean
    where its loop stops and what it answers; PLAN.md,
    x-getcwd-vnode-path). vfs_path_of is `pathOf`, read: the root
    from the caller's context, a reference of its own to the vnode,
    each pass one more handed to vfs_step with "..", the parent put
    where name_in or path_prepend refuses, else the vnode stood on
    put and the parent stood on; both put after the loop. name_in
    reads the parent's entries by its readdir and takes no
    reference and no count: to the model a choice. The number it
    looks for is listed_ino's: the child's own, or, where the child
    is a mount's root, the covered vnode's (through every mount
    stacked there, at most MOUNT_MAX), since vfs_step's ".." crossed
    up to it before the lookup and the parent lists that vnode.
    listed_ino reads the root, covered and mnt words under
    mount_lock and nothing else, so a covered word that is not NULL
    names a vnode the mount still holds (mount_remove clears it
    under the lock and puts it after); a mount made or undone beside
    the call changes which number is looked for, not what is held.
    The bytes (path_prepend, path_root, path_out, ERANGE) are
    files/pack.c's, read. Its judge is user/t_getcwd.c: before
    listed_ino, every cwd at or under a mount's root answered
    ENOENT.
  files/vfs.c's resolves_unmasked, the assertion at the entry of
    path resolution (PLAN.md, x-tmpfs-busy; files/INVARIANTS.md,
    "No file is resolved in interrupt context"): vfs_lookup,
    vfs_lookup_root, vfs_lookup_parent and vfs_path_of each call it
    first, and it panics when the interrupt flag is clear, in every
    build. Trusted C, a check: one read of the flag (intr_enabled)
    before the function's own text, which is as it was. Nothing
    proved relies on it.
  files/vfs.c's file_stages_write and file_write_stage support the
    emitted write loop (files/rw.lean). Pipes, named FIFOs, record
    files and batched files such as FUSE regular files use the
    stage. The model draws zero or nonzero. file_write_stage(f, fr, k,
    n, &err) is file_write_chunk with the frame's bytes (frame_virt(fr),
    FRAME_SIZE, the caller's from its frame_alloc to its frame_free)
    for the chunk buffer and PIPE_BUF for SYS_WRITE_MAX: k above
    PIPE_BUF or no frame is a panic, and the implementation's count is
    checked against k (a panic above it), which is what lets rw.lean
    draw `got` below k + 1. The frame allocator takes a leaf lock
    and returns FRAME_NONE on exhaustion. rw.c frees the copy frame.
    In files/netdev_glue.c, record_begin checks that a batch holds
    a positive whole number of pages within RECORD_MSG_MAX.
    record_append allocates one page per aligned piece, copying only
    its valid prefix. At the limit or on exit batch_flush hands off
    the filled bytes, checks the returned count and drops each page.
    A short reply stops the loop. record_end reports committed bytes
    across batches or the first error if none were committed.
  files/vfs.c's file_read_peek and file_read_commit, the trusted
    halves of a read's piece (files/rw.lean's loop; PLAN.md, p3).
    For a file with a peek of its own (a pipe's read end, files/
    pipe_alloc.c) file_read_peek(f, off, k, want, first, &end, &fin,
    &err) is that peek into the chunk buffer, its count checked against
    k and end against 1 (a panic otherwise), fin 0, an error the
    call's; file_read_commit(f, n) is its commit. For any other file
    file_read_peek is the
    file's read into the chunk buffer with its count checked against
    k (a panic above it, which lets rw.lean draw `got` below k + 1),
    answering end 1 (one chunk per piece, off must be 0, a panic
    otherwise) and fin when the count is
    short of k. Past the first byte (first 0), read_ready lets
    FILE_RECORD and staged_read files finish the current record
    or reply without polling. All others with a poll operation
    need readable, hung up or in error to continue. Otherwise
    the peek answers 0 with fin, so a read waits only for its
    first byte. The poll and the read are not one
    step: another reader of the same file between them can still make
    the read wait, as before (a pipe's call mutex closes it for a
    pipe, whose peek answers itself). file_read_commit(f, n) counts
    a copied TCP chunk and otherwise does nothing for such a file
    (n above SYS_WRITE_MAX is a panic). To the
    model, end and fin are each a choice of zero or not and the commit
    changes no local.
  files/vfs.c's file_read_begin, file_read_end, file_write_begin,
    file_write_end and file_write_fault, the trusted bracket of a read
    and a write (files/rw.lean) and the answer to a write's copy in
    that faulted. The bracket calls the file's call_begin and
    call_end, if it has them (a pipe's call mutex). On a gather_write
    file and n above PIPE_BUF it also calls record_begin and
    record_end around the pieces file_write_stage gives record_append
    (files/netdev_glue.c above). file_write_end answers that result or
    passes through the loop's answer for other writes. The model
    draws this final result and the other bracket calls change no local.
    A batch above SYS_WRITE_MAX also uses the bracket. On a fault
    file_write_fault may submit the copied prefix from the frame or
    chunk for a batched file. rw.lean bounds it by k. Other files
    use write_fault (a pipe) or EFAULT as before.
  files/vfs.c's file_read_keep and file_getdents_keep, the trusted
    answers to a read's copy out that faulted (files/rw.lean's
    `faulted`; PLAN.md, p2). file_read_keep(f, pend, got, left), with
    0 < left <= got checked (a panic outside it), answers 0 for a file
    with a peek of its own (a pipe: the piece stays in it, whole, as
    files/pipe2_bytes.lean's `efault_keeps` has it); for any other
    file, with pend 0 checked, got - left, moving a positioned file's
    position back by left, or 0 for FILE_RECORD and FILE_WHOLE (an
    eventfd's: files/vfs.h); file_getdents_keep answers 0. To the model each is a
    choice below pend + got + 1. The position is written under the
    position lock sys_read holds across vfs_read_user
    (files/fdcall.lean); a stream's is not touched. Relied on:
    uaccess_copy_out's residue is exact, the bytes before it copied
    (hal/uaccess_site.S's landing reports the bytes not moved), so the
    count is the bytes the program got.
  memory_management/slab_alloc/slab_prims.h, slab_table.c and the two
    casts of slab.h, the trusted parts of the slab whose protocol is
    the emitted slab_alloc/slab.c. In the model an object is its
    address and a frame is named by its address in the direct map: a
    nonzero multiple of FRAME_SIZE, the frame of an address the
    address rounded down. slab_frame_base and slab_frame_of are
    frame.h's frame_virt and frame_of_virt, and what is assumed of
    them is that: the direct map's offset is a multiple of FRAME_SIZE
    and puts no frame at address 0 (boot/layout.h, PHYSMAP_BASE), so
    frame_virt of the entry frame_of_virt(p) names is p rounded down,
    two frames' pages are disjoint, and an object's alignment in its
    frame is its alignment as an address. kfree may be handed any
    number: for one that is not a direct-map address of a frame in
    the table slab_frame_of answers slab_no_frame, an entry outside
    the table whose owner word is 0 and is never written, and
    slab_frame_base of it is 0; the model's frame of such a number is
    one whose owner word is not the slab's, which is all the emitted
    code reads of it before its bad path. The model's `fown` and
    `faux` are the entry's `owner` and `aux`; `aux` is the slab's
    alone while the owner tag is FRAME_OWNER_SLAB. The model's
    `mhead`, `minuse`, `mprev` and `mnext` of a frame are the four
    fields of slab_meta_of(f), its entry in a table indexed as the
    frame table is, allocated zeroed by slab_table_init from the boot
    allocator (start_kernel, after frame_init and before
    boot_mem_release) and never freed; `pl` is slab_partial.
    frame_alloc (emitted, frame.c) is to the slab's proof one step
    that turns some free frame's owner word into the tag or returns
    FRAME_NONE, and frame_free one step that turns the word of a
    frame the slab owns back to 0: frame_c.lean's `one_owner` and
    `freed_once`, read as a specification, with no theorem yet
    joining the two programs; and every other owner of frames is
    assumed to leave a frame tagged FRAME_OWNER_SLAB alone (the
    model's other owners change only words that read 0 or their own
    tag). The lock, the eight list heads and the table are zero at
    boot, the proofs' start. slab_bad_free does not return; it is
    reached by a second free, an interior pointer and a pointer into
    a frame that is not the slab's, with nothing written, and never
    by a caller's own object. What is assumed of every caller is that
    it does not free a pointer that is not its own object and lies in
    an object another thread holds (memory_management/INVARIANTS.md,
    "Relies"). kmalloc and kfree are the casts
    between an object's address and a pointer. The emitted accesses
    to the lists and to a free object's first word are plain
    assignments under slab_lock; the owner word is loaded. Sizes and
    addresses are 64-bit in the C and natural numbers in the model
    (slab.lean, "Assumptions").
  vm/kva_region_prims.h and vm/kva_region_table.c, the trusted parts
    of the region allocator whose protocol is the emitted
    vm/kva_region.c. A record is a `struct extent` of the static pool
    kva_extent_pool, named in the model by a number from 1 to
    KVA_EXTENTS and in the C by its address, EXTENT_NONE the model's
    0. The constants the proofs read by value (PAGE_SIZE, KVA_BASE,
    KVA_SIZE, KVA_PAGES, KVA_EXTENTS) are asserted there against
    their headers. The lock, the two list heads and the count are
    zero until kva_region_init, which is the model's boot CPU: it
    donates each record of the pool once (kva_region_donate, emitted)
    and then frees the whole area as its first run, on the boot CPU
    after mmu_init_boot and before any caller of kva_alloc. The five
    bad paths (kva_alloc_bad, kva_free_bad_run, kva_free_bad_below,
    kva_free_bad_above, kva_region_bad_pool) do not return; the model
    proves the first four dead for callers that ask for at least a
    page and free exactly the runs they were handed, and the fifth,
    a free with the pool empty, dead while at most KVA_EXTENTS runs
    are out and the records are donated before the area is freed
    (vm/kva_region_pool.lean, pool_never_empty). Trusted, read:
    that kva_region_init donates all KVA_EXTENTS records before its
    kva_free, and that the kernel's runs out at once are at most
    KVA_RUNS_MAX = KVA_EXTENTS - 1 (vm/kva_region.h; the count of
    each caller is in vm/INVARIANTS.md, "The runs out at once"). The
    emitted
    accesses to the lists, the records and the count are plain
    assignments under kva_region_lock. Addresses and counts are
    64-bit in the C and natural numbers in the model: the area ends
    below 2^64 and the subtractions the lists depend on are of a
    smaller from a larger (kva_region.lean, "Assumptions").
  vm/slot_arena_prims.h and vm/slot_arena_table.c, the trusted parts
    of the slot arena whose protocol is the emitted vm/slot_arena.c.
    A slot is a number, 1 to the count, in the model and in the C
    (its address is arithmetic on it: slot_arena_va, emitted);
    SLOT_NONE is 0. The instance's base, size and count are the
    model's parameters, printed as a->base, a->size, a->count:
    slot_arena_init writes them, with the lock, the head and the two
    arrays of count + 1 words zeroed, once, on one CPU, before any
    other CPU uses the arena, and nothing writes them after; it
    refuses (panics on) a stretch that leaves the area, so base +
    count * size is at most the area's end and the addresses do not
    wrap. Its fill frees each slot of the arena once, count down to
    1, through the emitted slot_arena_free: the model's fill, which
    gives each slot once (a ghost) and frees it. It records the
    arena in a list of SLOT_ARENA_INSTANCES = 4 before the fill (three
    are made: the kernel stacks', the descriptor tables' full
    storages' and the boot
    selftest's), for
    the lock-order check (slot_arena_owns_lock, read-only, the count
    published by a release store). The bad path,
    slot_arena_bad_free, panics with the lock held and does not
    return; the model proves it dead for callers that free exactly
    the slots they were handed (vm/slot_arena_step.lean, bad_dead).
    The emitted accesses to the head and the arrays are plain
    assignments under the arena's lock. Slots and addresses are
    64-bit in the C and natural numbers in the model
    (slot_arena.lean, "Assumptions").
  Integer syscall arguments (PEB-1260, PEB-1264). Trust the x86_64 C ABI
    and compiler to take the low 32 bits for int32_t and uint32_t
    parameters and casts, with two's complement signed conversion.
    In proc/proc.c, wait4 and kill widen signed selectors to int64_t
    before negating them and reject INT32_MIN. Positive thread IDs
    are bounded by INT32_MAX and signals by NSIG. proc/sys.c uses
    the same low word for process, resource, signal and clock IDs.
    The descriptor parameters in syscall/dispatch_prims.h and
    syscall/syscall.h agree with the emitted file calls and with
    files/calls.c, flock.c, netdev_glue.c, sockcall.c, sock_glue.c
    and proc/sys.c. The table still checks the index against its size.
    syscall/dispatch.lean casts each dirfd to int32_t before widening
    to the resolver's word, preserving AT_FDCWD on either path of a
    two-path call. No narrowing here applies to user pointers or
    changes a proved copy bound.
  proc/proc.c, ITIMER_REAL (PEB-1243). Trust sys_setitimer and
    sys_getitimer to interpret exactly ITIMER_LEN bytes of thread
    scratch as two pairs of signed x86_64 words and never follow a
    user pointer. real_itimer snapshots and replaces the group
    timer under proc_lock. Saturation before conversion and the
    boot clock in microseconds leave room for deadline addition.
    Trust alarm_worker to read that clock once per pass and visit
    each table entry once under proc_lock, posting at most once per
    live group through post_signal and finish_post. PROC_MAX covers
    the same walk and kicks as a group signal. Remainder arithmetic
    skips missed periods in constant work. As for other waits,
    assume the sequence word does not wrap between test and sleep.
    Only a thread waits and acquires proc_lock. The sleepq timeout
    acts on the worker alone and holds no process pointer.

  proc/proc_table_prims.h and the callers in proc/proc.c, the trusted
    parts of the table of thread groups whose code is the emitted
    proc/proc_table.c. A group is a `struct proc` from the slab,
    named in the model by a number and in the C by its address, NULL
    the model's 0. The table's head and the ids' counter (all_procs,
    next_pid, defined in proc.c) are zero at boot, as the model's
    memory is, and with a group's pid and next_all are written by the
    emitted code alone, as plain assignments. What the proofs take
    from proc.c unproved: every call of the four functions is made
    with proc_lock held, and every other read of those words (the
    walks for kill, the process groups and the terminal) likewise; a
    group handed to proc_table_enter is fresh from kmalloc and on no
    list; a group is removed by one context only, its own last
    thread's exit when it has no parent, the exit of its parent with
    init gone, or the wait4 that reaps it, each of which the tree's
    words decide (proc.c's, still trusted: PLAN.md, proof backlog).
    The bad path (proc_table_bad_remove, a removal of a group not on
    the table) does not return; the model proves it dead for such
    callers and its own falls through writing nothing. The counter is
    64-bit in the C and a natural number in the model: it is assumed
    not to wrap.
  proc/proc_tree_prims.h and the callers in proc/proc.c, the trusted
    parts of the parentage tree and the groups' threads whose code is
    the emitted proc/proc_tree.c (proc_tree.lean, proved in
    proc_tree_thm.lean and proc_tree_tso.lean). Groups and threads are
    named in the model by numbers and in the C by their addresses,
    NULL and THREAD_NONE the model's 0. init_proc (defined in proc.c)
    is NULL at boot, as the model's memory is; with a group's state,
    nthreads, threads, parent, children and sibling and a thread's
    group_next it is written by the emitted code alone, as plain
    assignments. What the proofs take from
    proc.c unproved: every call of the seven functions is made with
    proc_lock held, and every other read of those words likewise; the
    group handed to proc_tree_enter is fresh from kmalloc and zeroed,
    on no list, and its parent is the caller's live group, or NULL for
    the one the kernel starts (proc_start_init, once, before any other
    group); a group's first thread is counted by proc_tree_enter and
    each later one by proc_tree_thread_in before it is made; each is
    listed by its creator with proc_tree_thread_join in the
    section that makes it runnable, and counted out and unlisted by
    itself, once, in its exit; the group reaped by proc_tree_reap is a
    zombie child of the caller that the same section's scan found;
    proc_tree_exit is called by the last thread out of its group, in
    the section that counted it out, once. The exit's two calls out of
    the model, defined in proc.c: proc_tree_orphaned (proc.c's
    kill_orphaned_locked for a child just given to init, and, where
    that child is a zombie already released, init's SIGCHLD and the
    wake of init's channel: pending-signal words and a wake_seq,
    under proc_lock) writes none
    of the tree's words, in the model a primitive that writes nothing;
    proc_tree_free drops the table's reference to a record the exit
    took off the table (proc.c, proc_put), in the model the
    allocator's exchange of `used`; the record itself goes at its last
    reference, which may be an exiting last thread's own or a vfork
    parent's, and after the table's drop nothing reaches it but that
    thread's second section (proc_thread_exit) or the vfork wait's
    read that reference was taken for
    (proc/INVARIANTS.md, "A group's record outlives every wake of
    it"), so the C's free comes no sooner than the model's.
    The two bad paths (proc_tree_bad_child, proc_tree_bad_thread) do
    not return; in the model they are primitives that write nothing.
    The thread count is 64-bit in the C and a natural number in the
    model; it is at least one when counted out, the caller being a
    thread of the group.
  Private paging (PEB-1204). Trusted C in proc/sys.c and
    mm_alloc.c maintains VMA ordering, offsets, ownership and lock
    scope. vm/space.c tests the whole leaf under space before
    publishing a private frame. HAL user.c captures CR2 before
    unmasking and passes the denial reason to signal.c. Only an
    absent leaf can enter proc_fault. concurrency/lockorder.c checks
    the adaptive and core sets at pager entry. The file variants
    of uaccess_wrap.c record residue at leave and restrict retry
    to space during a copy_attempt. files/calls.c and vfs.c supply
    preparation, rollback and lock boundaries. initramfs.c,
    tmpfs.c and fuse_vnops.c supply bytes into an exclusive frame
    and clear the suffix. No new hardware assumption.

  proc/mm.c's primitives and callers: proc/mm_alloc.c and
    proc/mm_prims.h (NEW 2026-11-25, PLAN.md, p7; extended for
    struct mm::exe, `[PEB-1121]`), trusted C with no
    hardware in it. The mm (proc/mm.h; PLAN.md, m6) is a counted
    record of a space, its optional executable image vnode (`exe`),
    one adaptive lock (class mm) and the user
    half's bookkeeping (the break, the mmap area's next address and
    count and the slab-backed mapping list). Its
    four functions, mm_new, mm_fork, mm_get and mm_put, are
    proc/mm.c, emitted from proc/mm.lean and proved
    (proc/mm_thm.lean, proc/mm_c.lean; proc/INVARIANTS.md, "The
    mm's count", has the theorems). Trusted, each a contract of
    that model: mm_alloc (kmalloc of the record,
    zeroed, the lock's initialiser, then the count 1 by a
    sequentially consistent store, the model's exchange: a record
    nobody names, with no space and no exe, one reference; NULL with
    nothing kept). mm_free drains any partial list and frees the
    record. It is called by
    mm_put at the count's zero after the exe and space are put, and
    by the emitted mm_fork on a copy nobody else was shown; the model
    also clears the count there, a dead record reading zero where the
    C's memory is not read. mm_account_copy stores four fields
    under the source lock held by mm_fork (`fork_excludes_call`).
    mm_fork_space pins the copy before calling space_fork.
    mm_release_space calls space_put before dropping pins.
    The emitted code also calls files/'s
    vnode_get and vnode_put (emitted, files/vnode.c; vnode_get is
    lock-free and called under mm->lock in mm_fork; vnode_put is
    called in mm_put with no lock held, at all mm_put call
    sites with interrupts and preemption on). The callers
    stay trusted as they were: proc/proc.c's do_clone (mm_get with
    CLONE_VM, mm_fork without, for a new group; a thread of the
    caller's group takes nothing), proc_start_init (mm_new over
    init's space and NULL exe), the last thread out's mm_put,
    proc/exec.c's exec_into and proc/sys.c's mm_lock.
    Before reading headers, exec_into calls mm_new with the
    image's space and vnode. It puts both if mm_new fails and
    puts the new mm on any later failure, including a lost race
    (see proc_exec_sole_thread below). A successful switch puts
    the old mm. The model's test is
    read from them, and what it takes from them is
    proc/INVARIANTS.md's Relies-on list under "The mm's count",
    read against the C on 2026-11-25: a reference from mm_get or
    mm_fork goes to one new group or is put once; a group's
    p->nthreads moves only under proc_lock, and the thread that
    takes it to zero takes p->mm off the group in that section and
    puts it once after; exec stores p->mm only as the group's one
    thread and puts the old value once, and an exec that does not
    get the group's mark puts the mm it made once and stores
    nothing; a thread reads p->mm only
    of its own group and uses it only inside the call that read
    it. Assumed besides, by reading, of the memory calls (m6):
    (1) a space with a group has exactly one mm: every
    space a group is given comes from mm_new or mm_fork, and
    nothing else takes a reference to a space but a bare thread's
    maker (boot/start.c's selftest spaces, which have no group and
    make no memory call); (2) every memory call of proc/sys.c
    (sys_brk, sys_mmap, sys_munmap, sys_mprotect and sys_madvise)
    takes its group's mm's lock
    before its first lookup of the space or of the bookkeeping and
    releases it after its last vm call, and reads and writes the
    bookkeeping only so. What was (3) and (4) here until p7, that
    a thread's unlocked read of its group's mm pointer stands for
    the whole call and that the mm outlives its lock's holders and
    waiters, are theorems of the model now (`call_holds_groups`,
    `lock_outlives`, `lock_outlives_c`), given the callers' list.
    From (1) and (2): what a call
    looked up under the lock (space_lookup, unmap_kind, the walks)
    stands until the vm call that takes it on trust, the emitted
    space_unmap_run and space_protect, which panic on a page not
    mapped and on one that is untouched (since x-space-entry-kinds,
    piece (a): they test the entry's kind themselves, so a caller
    that broke this would stop the kernel and map nothing), and
    space_map_zero, which panics on one that is; and
    the fork's walk and a trim never meet. proc/mm_calls.lean is
    (2) as a program, an entry none, untouched or mapped, and
    proves that consequence of it under sequential consistency: no
    call reaches a panic, and none runs the emitted space_protect
    or space_unmap_run on an untouched entry (with a lock a group
    both happen, proc/mm_calls_two.lean). Still read: that the
    program is sys.c's calls (it is not emitted; a page where the
    kernel has runs), that sys.c's calls and the fault are the
    only code that changes an entry's kind in a space with a
    thread, and x86-TSO. The bookkeeping is not in it. Until m6
    the lock and the bookkeeping were fields of struct proc, a
    group's: two groups on one space each had their
    own, and the judge user/t_vmshare.c panicked the kernel in
    nine boots of ten, and in one of them through the emitted
    space_protect run on an untouched word, which mapped a frame
    that was nobody's (PLAN.md, m6, "THE THIRD FAULT": assumed
    here, by reading, that only space_map_zero, space_zero_run
    and space_remap_zero make an entry untouched, each under the
    mm lock or in a space with no thread; given that, and that
    the model is the callers, `one_lock_never_untouched` is the
    theorem that no caller gets there).
  proc/proc.c's proc_exec_sole_thread and proc_leaving, and
    proc/exec.c's two calls of the first (CHANGED 2026-11-25,
    PLAN.md, x-exec-two-threads; proc/INVARIANTS.md, "One exec a
    group"), trusted C with no hardware in it. An exec's point of
    no return. Under proc_lock, a caller that finds the group
    leaving (struct proc's pending, group_exit or exec_pending not
    zero) is answered false with nothing written and does not
    wait; a caller that finds none of them sets exec_pending, the
    mark, kicks the group's threads (kick_threads) and blocks on
    the group's channel, uninterruptibly, until a section of
    proc_lock reads p->nthreads as 1, clears the mark there and
    answers true. exec_pending is written at those two places and
    no other; proc_lock decides between two callers, so one thread
    of a group at most is between the set and the clear, which is
    the model's compare-and-swap and exchange of the group's mark
    (proc/mm.lean's `exec`; `one_exec`, proc/mm_thm.lean). The
    caller answered false gives back what it made (exec_into: its
    mm, by mm_put, and the space with it; the unplaceable image's
    path has put its space already) and calls proc_thread_exit;
    proc_leaving is the same test alone, exec_into's on entry,
    before it makes anything. Assumed, by reading and by the judge
    user/t_execrace.c, not proved: that every other thread of a
    marked group leaves (proc/signal.c's leaving() at each return
    to ring 3; a kicked sleeper's return; the vfork parent's and
    the stopped group's waits on the channel test the same three
    words), so the wait ends. exec_into also gives the image's
    thread the group's pid as its id (t->utid, under proc_lock,
    where the lookups by id read it): the group's first thread
    has left by then if it was another. Until this the wait had no
    mark, each exec'er set exec_pending on every pass and two of
    them waited for each other for ever (PLAN.md, p7's finding):
    the judge's first race, in 15 boots of 15.
  The cross-call's glue, around concurrency/xcall.c (generated from
    xcall2.lean, proved there and in xcall2_irq.lean, read back from
    xcall.lean and xcall_irq.lean). hal/apic.c's two
    vectors: VECTOR_XCALL (0xF0, priority class 15, above every device
    vector) runs xcall_drain and EOIs, masked from entry to IRET, on
    the interrupted context, which does not run meanwhile (the
    discipline of xcall2_irq.lean); VECTOR_STOP (0xF1) halts masked.
    xcall.h's xcall2 (xcall passes a second argument of 0): the
    request is a local of its frame, handed to xcall_issue, which
    disables preemption before it publishes it and returns only when
    no CPU will read it again, so one CPU has one request at a time
    and the model's "request of agent c" is that frame.
    xcall_prims.h: xcall_member(cpus, t) is bit t of the set, for t
    below smp_online() and so below MAX_CPUS, the set's width (the
    proof holds for any set and any bound); xcall_run_self runs the
    handler on the initiator when it is a member; intr_disable and
    intr_set around the push, and around xcall_poll's walk of the
    chain it took, are hal/intr.lean's, and what they are relied on
    for is that no stub starts on this CPU between them.
    smp_send_xcall sends the cross-call IPI (hal/apic.c, below); a
    target that never takes it is a call that never returns, the
    bound IPI_MAX + INTR_OFF_MAX of concurrency/INVARIANTS.md, which
    no proof covers. xcall_handlers.c: xcall_run(op, arg, arg2) is
    the enumeration above and counts in ccb.xcalls (and, for a
    flush whose base is below USER_TOP, in xcall_user_flushes, one
    atomic add, read only by MEM_GETTOUCH; new 2026-11-16, m5b);
    the model gives
    the call one effect, that the handler has run, and one step (the
    owe store of xcall2.lean's pcs 44 and 65, under the call's text),
    so each request's H counts a handler's run once and its body is
    beside every cross-call bound (concurrency/xcall2_masked.lean,
    xcall2_call.lean): XCALL_TLB_FLUSH's at most TLB_FLUSH_RUN_MAX
    INVLPGs or one full flush (hal/mmu.c, tlb_flush_local_run), each
    other handler's straight line, no loop and no wait, by reading.
    smp_stop_others
    sends VECTOR_STOP to all but self once another CPU is online
    (before that this CPU's APIC may be off and the ICR write would
    fault inside panic); panic calls it first.
  hal/page.h. A page-table entry at level l with PTE_PS set (levels 1
    and 2) is a leaf covering PAGE_LEVEL_SHIFT(l) bits of address,
    aligned to itself; level-2 leaves need pdpe1gb. The base page is
    4 KB with 9 index bits per level, so arch-independent code's
    PAGE_SIZE is 4096 on this architecture and nowhere else written.
  hal/apic.c. CPUID.01H:ECX[21] reports x2APIC. Setting bits 10 and 11
    of IA32_APIC_BASE puts the local APIC in x2APIC mode, in which its
    registers are MSRs 0x800 + (offset >> 4). Writing the spurious
    vector register with bit 8 set enables the APIC. With the LVT
    timer in periodic mode at vector V, divider D and initial count N,
    the APIC delivers vector V to this CPU every N * D bus cycles
    while unmasked; the bus frequency is not known to the kernel, so
    the count is measured at boot, see T above. Writing 0 to the EOI
    register ends the current interrupt. Writing 0xFF to both 8259
    data ports masks every legacy IRQ. Writing the ICR with a
    destination APIC id in bits 63..32 and a vector in bits 7..0
    (fixed delivery, physical) delivers that vector to that CPU
    (apic_ipi_send; the reschedule IPI, whose stub sets need-resched
    and counts, sched_resched_stub), and with the all-but-self
    shorthand (bits 19..18 = 3) to every other CPU (apic_ipi_send_others,
    the stop).
  hal/apic.c, calibration. The 8254 PIT runs at 1193182 Hz; port 0x61
    bit 0 gates channel 2 and bit 5 reads its output; a channel loaded
    in mode 0 raises its output when its count reaches zero. The
    current-count register (MSR 0x839) reads the APIC timer's
    remaining count. Hence the APIC counts elapsed while the PIT counts
    down 11931 are the counts per period T (11931 / 1193182 s, which
    is 9.99931 ms and is called 10 ms), PROVIDED the CPU executes
    throughout: the two ends of the measurement are this CPU's
    instructions, and a stretch in which it executes none (a
    system-management interrupt; an emulator's thread off its host's
    CPU) is seen by nothing. The APIC timer is started before the
    PIT's count is written and read after OUT2 is seen high, so the
    PIT's period lies inside what the APIC timer counted whether the
    period begins at the gate's rise (the 8254) or at the write of
    the count with the gate ignored (QEMU's model of mode 0, seen by
    a probe): a measurement is never below the true count, and is
    above it by any such stretch. apic_timer_calibrate throws the
    first measurement away (under the emulator it is never clean)
    and then decides by what it sees. QUIET: if the next five all
    lie within 1/1024 of their smallest, the smallest is taken.
    LOUD: otherwise it makes at least 64 and takes the smallest
    once the next smallest is within 1/1024 of it; it makes up to
    CALIBRATE_MAX = 256, and panics if no two agree so (the
    smallest alone is not taken, since nothing would vouch for
    it). 1/1024 is wider than the clean measurements of one boot
    lie apart and narrower than lengthened ones were seen to bunch.
    Assumed, not checked: that measurements which agree so were not
    all lengthened, by nearly the same stretch. MEASURED, NOT
    PROVED (PEB-1189): on a host of seven emulators on four cores
    the stretches are alike, a turn of the host's scheduler, and
    lengthened measurements bunch within half a part in 100; the
    rule before this one (five or more, two within 1/64) took a
    period not clean in 37 boots of 517 there, to twice too long,
    none short; this rule, replayed on those boots' recorded
    measurements, in none, and in none of 120 on a host less
    loaded; the kernel with this rule, booted on that host, in 1
    boot of 433 (7 parts in 100 long: none of its 64 measurements
    was clean and its two smallest agreed), none short, no panic,
    and in none of 141 on a host less loaded. NOT PROMISED: a host
    that takes the CPU from the measurement often enough, by
    stretches alike enough, can still have a long period taken (it
    has been seen, the once above); every bound in periods T then
    holds in periods and a period is long. Hardware has no such host;
    there the stretch is a system-management interrupt's.
    (History. PEB-1175: with one measurement, a boot on a loaded
    host ran with a tick nineteen times too long; with the count
    written before the APIC timer's start, as it was, the emulator
    also gave measurements too short. PEB-1185: CALIBRATE_MAX was
    32, and a host so loaded that about one measurement in 32 was
    clean panicked a boot whose smallest was right.)
  hal/ctx.S and hal/ctxinit.c. ctx_switch(save, new) stores the
    caller's callee-saved registers and stack pointer at *save and
    resumes the context whose stack pointer is new, which continues
    after its own ctx_switch (or, for a fresh stack from
    ctx_stack_init, enters thread_start(entry, arg) with the stack
    16-byte aligned at the call). Interrupt state is untouched: the
    scheduler calls it masked. This is the realisation of the HAL
    "context switch" guarantee; S is its cost. Its stores are plain
    MOVs and PUSHes and it has no locked instruction: it neither
    drains the store buffer nor makes its own save visible to another
    CPU ("Memory model", above); model/Switch.lean's `switch` is this,
    model/Sem.lean's the same with every buffer empty.
  hal/entry.S, return path. After the dispatcher and before restoring
    registers, entry.S calls sched_irq_exit with interrupts still
    masked, on the interrupted context's stack; the scheduler may
    switch away there and the interrupted context resumes later by
    the same path. This is the realisation of "return from interrupt
    honours need-resched" (arch/INVARIANTS.md).
  boot/trampoline.S and hal/smp.c. A start-up IPI with vector V begins
    execution on the target at physical V << 12 in real mode. The
    trampoline, copied there, takes the AP through protected and long
    mode on the boot page tables and assigns it the next dense index
    by one atomic increment of ap_next_index (its claim). An index at
    or past ap_index_limit (MAX_CPUS) parks the AP, masked and halted
    in ap_park, before it touches a stack; any other gets a 16KB
    stack and calls ap_start(index) with interrupts masked. INIT then
    two start-up IPIs to all-but-self start every other CPU the
    firmware left in wait-for-SIPI (Intel SDM vol. 3, MP
    initialization); the delays that manual asks for (10 ms after
    INIT, 200 us after each start-up IPI) are INIT_WAIT_TICKS and
    SIPI_WAIT_TICKS, ticks of the boot CPU's own timer (ccb[0].ticks),
    so they rest on the calibration of T. Broadcast discovery knows
    no count of CPUs: a CPU is one that claims within AP_CLAIM_TICKS
    more of those ticks, after which smp_start closes the window by
    one exchange that sets ap_next_index to the limit, so every later
    claim parks. A started CPU writes its own word ap_up[index], once,
    by a release store, in ap_start after its records are set (the
    per-CPU base and CCB id, descriptor tables, local APIC and APIC
    id, kernel tables and kernel_cpus, idle thread, timer thread,
    timer started) and before its first unmask, so before any
    interrupt; the locks it takes before it (the console's, the
    thread allocation's core locks) are none the boot CPU holds
    while it waits, for smp_start holds no lock. The boot CPU reads
    each claimed index's word, with acquire loads, only after the
    close, waiting at most AP_UP_POLLS polls (a load and a PAUSE
    each, so no timer is involved), and panics naming the index when
    one does not answer; only then does it publish the count.
  A lock's class (concurrency/adaptive.h): a lock's chain is
    EMITTED since the lending switch (gatelock2.c since the hand-off
    switch, PEB-1144; adaptive_chain,
    adaptive_chain_of: the class plus one; the trusted
    adaptive_prims.h, whose function it was, is gone). What stays
    trusted of it: that every lock's cls field names its class in
    LOCKORDER's order, by reading the 23 initialisers
    (ADAPTIVE_INIT's argument; tools/adaptiveinit.py finds them and
    does not judge the class), and that cls is below
    ADAPTIVE_NCLASS, so the chain is in 1..NSLEEPQ (gatelock2.h
    asserts ADAPTIVE_NCLASS <= NSLEEPQ; NSLEEPQ is 32 and
    ADAPTIVE_NCLASS is 19 since PEB-1254).
  The lending record's glue, around concurrency/lend.c (generated
    from lend.lean): lend_prims.h's lend_changed, which the model
    gives no effect and which calls sched_relevel (runqueue3.c,
    emitted: a queued thread is moved to the level its counts say;
    the caller's own thread marks its CPU to reschedule), the
    caller's "own" being t == thread_self(), since 2026-12-04;
    threads/thread_alloc_unit.c, which zeroes
    a thread's record at birth and at recycling (counts equal), and
    ADAPTIVE_INIT (concurrency/adaptive.h), which gives every lock
    no inheritor: the two are the model's init. The inheritor and
    its level are the lock's words since 2026-12-04 (PEB-1099),
    by the generator's spelling (lend_gen.lean: the model's record
    index is printed as the lock). That every lock is initialised
    by ADAPTIVE_INIT is CHECKED OF THE SOURCE by every build since
    the lending switch (tools/adaptiveinit.py: each object and each
    struct's member of type struct adaptive has one construction by
    the macro, and no other text makes a lock or names its record);
    TRUSTED still, by reading each allocator: that the construction
    runs before the lock's first acquire and at every birth of the
    record that holds it, and that no record holding a lock is
    written whole afterwards. That a thread's counts are equal when
    its record is zeroed is checked at run time
    (thread_unit_reset panics on a thread that exits enrolled on a
    lock or lent a level). The model's word
    t * NPRIO + p of a count is the C's t->lent[p] or t->back[p]
    (lend_gen.lean, perLevel), which is the same word for p below
    NPRIO, as lend.h requires of a level. Its callers since the
    hand-off switch are gatelock2.c's block, wake and walk, emitted:
    the model's assumptions of its callers (the lock's chain lock
    held; the inheritor a thread not recycled while lent to) are
    theirs to meet, and lend.lean's theorems are of lend.lean's own
    program, not of gatelock2.lean's, which has the record's
    statements inlined in its own listing and proves what it needs
    of them there.
  The hand-off lock's glue, around concurrency/gatelock2.c
    (generated from gatelock2.lean by gatelock2_gen.lean; proved in
    the gatelock2 family, adaptive_gate2.lean its leaf): THE
    KERNEL'S ADAPTIVE LOCK AND ITS TURNSTILE SINCE THE HAND-OFF
    SWITCH (Linear PEB-1144, 2026-12-09). It took the place of
    concurrency/lendlock2.c (the lending lock, linked from the
    lending switch, PEB-1099, 2026-12-04), which had taken the
    place of concurrency/adaptive.c and turnstile.c; their glue
    lines are withdrawn with them, and this entry is lendlock2.c's
    with the gate. Trusted around it:
    turnstile_prims.h's sched_block (mask, schedule(SCHED_BLOCK),
    unmask) and turnstile_count; sched_wake; pause; corelock_acquire
    and corelock_release on SQ_LOCK of a chain; and thread_self()
    for the model's read of the current thread (gatelock2_gen.lean,
    `indexedE`: `current[cpu]` and `current[me]`, the two loads
    under one mask). threads/thread_alloc_unit.c gives every
    thread its own zeroed turnstile at birth, the model's init, and
    recycles it zeroed with the thread. The model's words are the
    C's fields by the generator's spelling, read once: a thread's
    on, ep, tpri, tchain, tsprev (threads/thread.h, zero at birth,
    the model's init; at recycling thread_unit_reset zeroes four
    and KEEPS ep, as lendlock2.lean's `recycle` does: a count that
    began again would make the walk's comparison of two readings
    of it unsound), its lost (threads/thread.h; any value at birth,
    read only after the thread's own store in its present acquire,
    neither zeroed nor kept by the model's `recycle`) and its base,
    which is prio; the lock's gate (concurrency/adaptive.h,
    THREAD_NONE by ADAPTIVE_INIT, the model's init); a turnstile's lhead and ltail for the
    model's heads and tails at `turnstile * NPRIO + level`, and
    waiters for its count (concurrency/turnstile.h, zeroed with
    the turnstile); the lock's ts for the model's `lts`. That
    LEND_LEVELS is NPRIO is gatelock2.h's assertion, and
    ADAPTIVE_SPIN_MAX is gatelock2.h's macro, the model's SPIN_MAX
    (1000; the census compares them). turnstile_wakeone takes the
    release's `hg` as its parameter (the model's one frame reads the
    release's local; the release reads only `more` after the
    call). turnstile_block
    writes over its parameter b (the model's `b = base[self]`); the
    chain is read again before the sleep. With them,
    turnstile_block enrols the current thread on l's turnstile at
    its level, lends along the holders and blocks with l's chain in
    ccb.block_lock and no other chain's lock held (lend_walk
    releases a hop's before it returns), so the scheduler publishes
    BLOCKED and then serves the chain lock; and turnstile_wakeone,
    with the gate in hand or retaken, pops the first thread of the
    best level, hands it a turnstile and the gate if it has lost,
    and wakes it, and without the gate pops nobody and walks. ASSUMED BY THE MODEL OF THOSE PRIMITIVES, as the
    previous lock's model assumed: the block is "publish BLOCKED,
    then serve the chain lock"; the wake makes the thread RUNNING
    (in the kernel, RUNNABLE on a run queue at its level: the
    scheduler is not in the lock's program, concurrency/
    INVARIANTS.md, "The adaptive lock's contract", THE JOIN). NOT
    MODELLED: that the model's threads and locks are indexes and
    the C's are pointers; a 64-bit `ep` that does not wrap; a
    thread record that is never returned to the slab (a walker
    reads the ep, on and tchain words of a thread that may since
    have exited and been recycled: the kept count is then past
    the one it read, and it ends).
    ADAPTIVE_CHAIN_END is ADAPTIVE_NCLASS + 1 = 20 in the C (19 until
    PEB-1254) and NCLASS + 1 = 4 in the model, whose theorems are of
    3 classes (tools/census.allow has the line and why): no theorem
    is of the kernel's nineteen.
  tools/adaptiveinit.py, a build's check of source text and no
    proof (above, "The lending record's glue"; since PEB-1118 also
    asserts that any class shared by more than one declaration is
    listed in SHARED_CLASSES with its non-nesting argument).
  memory_management/boot_map.c and boot_alloc_prims.h, the trusted
    half of the boot allocator whose regions, bump and hand-over are
    the emitted memory_management/boot_alloc.c (boot_alloc.lean: no
    page freed twice, none of the image, the module or a boot
    allocation, whatever the map says). The multiboot memory map's
    type-1 entries are RAM; the kernel image is
    [KERNEL_LMA, _kernel_end); physical addresses below 1 GB are
    readable and writable at phys_to_virt (boot/boot.S's tables).
    boot_mem_init sets the module before it adds a region and adds
    every region before it starts the bump, at the image's end
    rounded up to a page; boot_alloc_pages zeroes what boot_bump
    returned; start_kernel calls boot_mem_release once, on the boot
    CPU, after sched_init and before smp_start, and no
    boot_alloc_pages after it. boot_frame_release is frame_free of
    the frame at the page's number, marked owned by boot first; the
    four primitives that panic do not return; the header's
    _Static_asserts hold the constants to the numbers the proof is
    over. The frame table, lock and counters (page_alloc/frame_table.c)
    start zeroed. Before release, frame_init fixes frame_count at
    the highest region end in pages for PFN indexing. It sets
    frame_total from boot_mem_total, the sum of the disjoint region
    lengths plus the first module, assumed loaded in RAM and cut
    out of all regions. Both count whole pages from 1 MiB up to
    PHYSMAP_MAX, so frame_total is below 2^27. The image and bump
    allocations remain in the sum. Only region pages enter the free
    list, so frame_nfree never exceeds frame_total. proc/sys.c uses
    frame_total for writable overcommit without MAP_NORESERVE.
    space_reserve needs only the tighter free count for its tables.
    boot/start.c sets mem_poison_on from the whole token poison=1
    before boot_mem_release and never changes it. The trusted hooks
    in page_alloc/frame_prims.h and slab_alloc/slab_prims.h use
    memory_management/poison.h. They rely on the direct map and the
    emitted ownership checks. In Lean each call is a skip. Page
    contents are outside the frame model. A free slab link is never
    poisoned while linked. Only the new holder overwrites that word
    after removal, as any holder may. No hook changes the tables.
    Each check or fill spans at most one page, in whole words for
    the diagnostic read. Carving visits at most 256 slots and skips
    each link. No hook acquires a lock or masks interrupts on the
    returning path. A mismatch calls panic and never returns.
    frame_bad_free (page_alloc/frame_prims.h)
    does not return. vm/kstack.c: a stack is KSTACK_PAGES frames,
    each written to zero before it is mapped (PEB-1168),
    mapped through kva_map above an unmapped guard page in a slot of
    the stacks' slot arena (vm/slot_arena.c), handed to at most one
    live thread at a time from a cache under a core lock, and
    unmapped as one batch through kva_unmap_run when freed, its
    frames zeroed and freed and then its slot; the arena,
    kstack_slots = thread_cap + KSTACK_BOOT slots of KSTACK_PAGES +
    1 pages over one stretch from vm/kva_region.c never given back,
    is made and the first KSTACK_BOOT stacks mapped by the boot CPU
    after boot_mem_release and thread_cap_init; the count is stored
    once there, and a cap of 0 or past THREADS_MAX is a panic, the
    arena's two arrays being static, of KSTACK_SLOTS_MAX + 1 words
    (files/fd_alloc.c's fdtable_init the same of fdtable_slots =
    thread_cap + 1 and FDT_SLOTS_MAX). Trusted, read: it frees only
    slots it was handed, each once, the one it reads off the stack's address
    being the one it took (so slot_arena_step.lean's bad_dead is of
    its runs, and the arena's bad path dead); it maps and unmaps only
    the pages of slots it holds, so with slot_once (a slot out is in
    one hand) and va_apart (two holders' slots do not meet) each page
    of the stretch has one owner, vm/INVARIANTS.md's rule for a
    run's holder; and its slots out at once are at most kstack_slots,
    the boot's and one for each thread unit made after it, past which
    the arena answers no slot and kstack_alloc no stack
    (vm/INVARIANTS.md, "The runs out at once", has the reading).
  threads/thread_alloc_unit.c and thread_alloc_prims.h, the trusted
    half of the thread cache whose list, thread_alloc and thread_free
    are the emitted threads/thread_alloc.c (thread_alloc.lean: a
    record is handed out once, is not on the cache while out, the
    count is the list, and thread_unit_new is called only under
    thread_may_block()). Trusted: thread_unit_new returns a unit in
    no one else's hands (a record and a turnstile from the slab,
    slab_thm.lean's objects_disjoint; a stack; two frames), zeroed
    but for those four pointers, its exec buffer's pread64 words
    (pio_on, pio_off: threads/thread.h) zero, the frame's other
    bytes as frame_alloc left them, or THREAD_NONE; thread_unit_reset
    zeroes a record keeping them and, since the lending switch,
    the record's enrolment count (t->ep; above, "The lending
    lock's glue"), and panics on a turnstile in use and, since
    the switch, on a thread enrolled on a lock (t->on) or whose
    lending counts differ at any level,
    and neither writes a word of the cache; so thread_alloc returns a
    zeroed record (every
    word 0 but ts, stack and tid, and in a recycled record ep,
    which only the lending lock reads: BLOCKED, on no queue, list or chain,
    the initial state of thread.lean, wakebatch.lean, runqueue2.lean,
    turnstile.lean and gatelock2.lean) that no other CPU can name until its creator
    publishes it; thread_may_block is true only of a thread that is
    not idle with preemption and interrupts on (there is no bad
    path since 2026-11-15: at the cap on threads, or with no unit to
    be had, thread_alloc answers THREAD_NONE, in the model and in
    the C; scheduler/sched.c's thread_new and
    thread_create_user_frame, trusted, panic on that answer (and the
    second on a start block thread_user_start_new did not give), and
    are
    the creators that run before any user program can: bring-up's
    (the reaper, the timer, serial and keyboard threads), the boot
    exercise's (vmtest, A to F, sleeper, spawner, remote, the two
    ring-3 threads) and init's first thread, a fixed number within
    THREADS_KERNEL, the least the cap can be, and all made before
    init exists;
    thread_create_try, trusted, answers THREAD_NONE with nothing
    made, for a creator that runs once user programs exist, of
    which the boot exercise's spawner is the one (PLAN.md, X13);
    proc/proc.c's clone asks thread_alloc
    itself before it makes anything, answers EAGAIN on THREAD_NONE,
    then asks thread_user_start_new for the start block and answers
    ENOMEM on NULL, and hands a record (and a block) it does not use
    after all to thread_free (thread_user_start_free), never a
    thread: the caller holds it, as the cache's proof asks;
    thread_create_user_frame_in allocates nothing, so a clone that
    had both makes its thread: PLAN.md, m4);
    thread_unit_name stores a tid from the counter; thread_cache_init
    pushes THREAD_CACHE_BOOT units, each made once; the cache's lock,
    head and count and the live count are zero at boot;
    thread_cap_init (PLAN.md, t2) stores thread_cap once, a number
    at least THREADS_KERNEL and at most THREADS_MAX by the rule of
    "Constants", THREADS_MAX, and panics if called again; start.c
    calls it once on the boot CPU, after boot_mem_release and before
    fdtable_init, kstack_init, thread_cache_init and smp_start, and
    nothing else writes the word, so it is one number from the
    first thread_alloc on, which is what thread_alloc.lean takes it
    for (the program's parameter `cap`: the emitted compare reads
    the word plainly, with no lock and no atomic, as it reads a
    constant); that every
    thread but the idle threads is a record thread_alloc returned,
    and that the reaper's thread_free and clone's are the only ones
    (so the live count is the live threads: thread_alloc_cap.lean
    proves it of the model's lives). The record's reap_next is the
    cache's while the record is cached and the zombie list's while it
    is out (thread_life.c), and the emitted accesses to it, to the
    head and to the count are plain assignments under
    thread_cache_lock. thread_exit and the reaper's pass, thread_reap,
    are no longer trusted: threads/thread_life.c is generated from
    thread_life.lean, and that a record reaches thread_free only
    after its thread's final switch-out is published, off every run
    queue, owned by no CPU, in no wake, and once, is
    thread_life_thm.lean's (recycle_published, recycle_unlisted,
    zombie_states), with scheduler/loop.lean's invariant brought to
    that program by a simulation. Trusted still, around it:
    thread_free (emitted; its reset is thread_unit_reset, trusted)
    zeroes the record it is handed and caches it, touches
    no other, and its effect on that model is that the record may be
    made a thread again; reaper_main calls thread_reap and keeps no
    reference to a zombie between calls; thread_zombies,
    thread_reaping and thread_reap_busy are zero at boot;
    intr_disable masks, so thread_exit runs to its switch on one CPU;
    thread_exit_returned does not return. The discipline the theorem
    was proved under is a theorem too (threads/thread_wakers_thm.lean,
    wakers_allowed), from the shape of each wake; what is trusted of
    the wakers is the next entry.
  The wake list's drain in batches, around scheduler/wakelist.c
    (generated from wakebatch.lean; PLAN.md, X12b). Trusted:
    wakelist_rearm (scheduler/wakelist_prims.h) is the model's prim
    of that name, smp_send_resched(this_ccb()), the reschedule
    interrupt to this CPU: sent inside a pass, masked, so latched and
    taken when the thread switched to unmasks, where its stub sets
    need-resched and the return from interrupt enters the scheduler.
    scheduler/loop_ipi3.lean's discipline reads the call as a start
    of this CPU's clock (`rearms`), and that reading is this line.
    ccb.wake_rest (scheduler/ccb.h) is the model's second word of
    the heads' array for this CPU (wakebatch_gen.lean, `indexedE`):
    a word of the CPU's own block that nothing but the emitted
    wakelist_drain on that CPU reads or writes, THREAD_NONE at boot.
    DRAIN_BATCH in scheduler/wakelist.h is the number
    scheduler/wakebatch.lean's symbol of that name has (16). The
    bounds in steps are stated in DRAIN_BATCH (whole3_live.lean,
    `batch_le`: the program's batch, 2, is at most it); the count
    of passes, PASSES_MAX (whole3_pass.lean), is proved of the
    program's batch of 2 only, and with the kernel's 16 it is read,
    not proved.
  scheduler/sched.c's make_runnable (PLAN.md, sp2, 2026-12-01): where
    a new unpinned thread is made runnable. The CPU is the creator's
    next turn over smp_online() (thread.h, place: the creator's own
    word, 0 in a record handed out, so a creator's first thread goes
    to the CPU after its own and each later one to the CPU after the
    last's). On the creator's CPU it calls make_runnable_here.
    On another it calls sched_stub_wake(t, ccb_at(d)) with
    preemption off, just as thread_create_on does. It performs
    the wake CAS on a record no other CPU can name, pushes it
    onto the target wake list and sends a reschedule interrupt.
    Trusted, by reading: that d is below smp_online(), so a
    CPU that drains its list (hal/smp.c counts a CPU online once its
    records are set and it is entering its idle loop, whose every pass
    drains; an interrupt sent before it unmasks stays pending); that
    the turn is read and written
    by the running thread alone and that the choice for an
    unpinned thread is placement only, which no proof reads. Nothing
    emitted, nothing proved anew. What it does not give is in
    scheduler/INVARIANTS.md, "A thread's home".
  scheduler/sched.c's user_thread_start, CLONE_CHILD_SETTID's store
    (PEB-1164): a new thread's first act stores the thread's id at
    the child's word (copy_out_word, syscall/ucopy.c's emitted
    four-byte store, whose fault path is hal's) when the clone asked
    for it, before the thread's first instruction in ring 3, as the
    reference kernel's schedule_tail stores task_pid_vnr at the new
    task's first run (kernel/sched/core.c), its error discarded: a
    store that cannot land is ignored. Trusted, by reading: the
    first act runs in the thread's own context, interrupts on and
    the preemption count 0 (thread_start, after sched_finish),
    holding no lock (the record is zeroed, thread_alloc's), so the
    copy's enter, its fix-up and its bounded copy-on-write retries
    (hal/uaccess_wrap.lean) run as in a system call, and the space's
    lock the COW path takes is no adaptive lock taken masked
    (concurrency/lockorder.c, arch/x86_64/INVARIANTS.md's guarantee
    that adaptive_acquire and adaptive_release are never masked);
    the word and the id are the start block's own, made by the
    parent's clone_prepare and never another thread's; and the store
    precedes proc_return_to_user, so a thread whose group is leaving
    stores too, as the reference's does before any signal is acted
    on. The store is not at the return to ring 3 (hal/user.c,
    user_return_prepare), which runs masked. Nothing emitted,
    nothing proved anew. The judge is user/t_clonetid.c's new cases
    (proc/INVARIANTS.md, "The tid word before the child").
  scheduler/sched.c (PEB-1252). A zeroed thread record has a null
    pinned_cpu. thread_create_pinned calls make_runnable_here
    directly. After allocation, masked from the wake CAS through
    the first enqueue, it binds the thread to the current CCB.
    By reading, the CCB is permanent and the pointer immutable
    until record reuse. The winner of thread_wake in sched_stub_wake
    reads it before publication and uses it when set for both the
    wake list and the local request or remote reschedule IPI.
    No lock or wait is added. bind_pin and wake_destination prove
    these two local decisions on the model statements. The C
    correspondence and persistence of the pin are trusted.
    hal/stub_post.lean counts the choice
    in the stub bounds. hal/masked_ends.lean counts binding in
    MAKE_RUNNABLE_MAX. intrcheck charges binding and the enqueue
    check within ENQUEUE_HOME_MAX. The handoff proof assumes the
    interrupt is routed to the same CPU. A handler woken from a
    remote lock wait must still share that CPU's mask with its stub.

  scheduler/sched.c's enqueue_here (PLAN.md, G8p). Creation calls
    it from make_runnable_here. Drain and yield call it through
    sched_enqueue_home. Each runs masked and panics before linking
    a pinned thread on the wrong CPU. It selects this CPU's pinned
    or stealable queue and calls sched_enqueue_lent (runqueue3.c,
    emitted), which reads the base and lending counts under the
    queue's lock. Requeue keeps that queue and only the local loop
    picks its pinned queue (scheduler/INVARIANTS.md). By
    reading: that every thread's prio is below NPRIO (thread_fill's
    callers), that a record's counts are 0 when it is handed out
    (thread_unit_reset zeroes it) and that the counts are written
    by concurrency/lend.c alone (since the lending switch, called by
    the hand-off lock, concurrency/gatelock2.c) and by the test
    below. t->epri is written at creation and read by nothing now.
    Since PEB-1099's S6 it also ends the thread's last stay's count
    of loans taken back: a load of t->qback, a compare with and
    perhaps a store to this CPU's ccb.qback_hw, a store of 0 to
    t->qback, then the call. Since 2026-12-11 (PEB-726) it also
    counts for a judge: a load of t->state before the call and, of
    a thread that was RUNNING (the pass's outgoing one, the pass
    having stored its pick in ccb.current), two loads of qlv after
    it, the picked thread's and t's, a compare and perhaps an
    increment of this CPU's ccb.worse_picks. No theorem reads the
    count; the picked thread is this CPU's and on no list, t may by
    then be another CPU's, so the count can be off by such a race.
    The loads after the call and the increment are AFTER the
    queue's lock is released (sched_enqueue_lent has returned): in
    no lock's tenure, and no tenure's count moves by them.
    ENQUEUE_HOME_MAX now charges these masked steps on each
    home enqueue (PEB-1128). ASSUMED: t's qof
    is 0 at the clear, so
    no requeue is writing the word. OF THE MODEL THIS IS A THEOREM
    since 2026-12-05 (Linear PEB-1171): scheduler/whole4_lh.lean,
    queues_sound, fourth statement (EnqueueFresh), of every state
    the loop reaches with any number of lenders beside it at no
    more than NCPU = 4 CPUs: a CPU of the loop from its enqueue's
    choice of the thread to the enqueue's exchange has a thread
    whose qof is 0 and that is on no list. STILL BY READING ONLY:
    that this clear, which is C outside the listing, sits inside
    that window (its callers hand it a WAKING thread or the pass's
    outgoing one, and it runs before the emitted enqueue's
    exchange); and the same on more than four CPUs, the kernel's
    MAX_CPUS being 8 (PEB-1177). What else IS a
    theorem, of the requeue's program: a requeue that looks again
    under the lock and finds qof changed writes nothing
    (runqueue3_zero.lean, requeue_zero). The mark is this CPU's
    alone, its callers masked. The emitted enqueue is not touched
    and knows nothing of the word.
  scheduler/lender_prims.h's sched_mark_runner and lend_back_panic
    (PEB-1099's S6; Linear PEB-1169, (b)): the two primitives the
    emitted relevel and requeue call (scheduler/runqueue3.lean,
    `.prim`, a step that writes nothing in the model).
    lend_back_panic is a panic with the thread's id and its count,
    and nothing at all on a boot whose exercise makes loans by hand:
    it reads sched_loans_by_hand (scheduler/sched.c) first, a word
    start.c stores 1 in on the boot word "requeue" before any
    thread runs and nothing else writes (tools/lendersites.py pins
    the names). Since 2026-12-09 LEND_BACK_MAX is 1, so on every
    other boot the panic is live.
    sched_mark_runner(t), called when the lender's requeue answers
    0: for each online CPU one aligned load of its ccb.current with
    no lock; at the one whose current is t, and never the caller's
    own, lend_epri(t, t->prio) and one aligned load of each queue
    head better than that level, and smp_send_resched to that CPU
    if one is not THREAD_NONE. Assumed, read: it takes no lock,
    writes no word of any model (the ICR's wrmsr apart), and has no
    loop on another CPU's state: at most smp_online() + 2 * NPRIO
    loads and the scan's NPRIO trips. Its reads may all be stale;
    what a stale read costs is in scheduler/INVARIANTS.md, "A
    runner the requeue cannot reach": nothing proved leans on it.
    Its length is in the lender's walk, inside the hold of the
    walk's chain locks (sleep-queue class), preemption off,
    outside every masked stretch (lender_leave has run): in no
    bound here, INTR_OFF_MAX does not move, and the walk's bound
    must count it: gatelock2_bound.lean's counts lend_changed as
    one step, so no bound has the look or the requeue's call yet
    (Linear PEB-1187). smp_send_resched there: one wrmsr,
    no lock, as sched_stub_wake calls it today from wakers that
    hold a sleep-queue lock with preemption off. Two words beside
    it, test's: ccb.look_sends, added to at each send (this CPU's
    alone, preemption being off), and sched_look_off, read first,
    which the boot word "nolook" sets so that the boot's judge
    sees the tick's rule alone (start.c; no other writer, by
    tools/lendersites.py).
    Checked of the source by every build: one caller each
    (tools/lendersites.py).
  scheduler/sched.c's thread_create_pinned and the word
    sched_pins_below_top (Linear PEB-726): a pinned thread is of
    level 0. The creation panics, naming the thread and its level,
    if the base asked for is not 0 and the word is 0; the word is
    set by start.c at four boot words alone, "selftest=stale",
    "selftest=wakepass", "storm" and "requeue", whose exercises
    pin threads at levels 1 and 2 on purpose, before any thread
    is made, and is read here alone (tools/lendersites.py, every
    build). TRUSTED, read: one load and a compare in thread
    context, no lock. Why: the pick takes the pinned queue first
    among the levels within its limit and the tick orders the two
    queues by level alone; with every pinned thread at level 0
    they agree (scheduler/INVARIANTS.md, "Preemption is bounded").
    No theorem reads the word or the rule.
  boot/start.c's wakepass case (kthread_wakepass and the
    kthread_wp_ threads; Linear PEB-726), started only by
    "selftest=wakepass" on the command line (the boot test's case
    of that name): test code. On another CPU than the judge's, all
    pinned, a level-1 thread that computes, a level-2 thread that
    computes behind it and twelve level-2 threads parked by
    schedule(SCHED_BLOCK) with interrupts off, as the storm's are;
    the judge wakes them with sched_stub_wake under
    preempt_disable, the storm waker's call. It reads thread state
    words, ccb.current, ccb.idle, ccb.resched_ipis and
    ccb.worse_picks of another CPU, and qlv of the thread it finds
    current there (a look classed by level: a worse level or the
    idle thread fails, a peer or a better thread does not), with
    no lock, for its line alone, and a parked
    record's state after the thread may have ended (a count's
    control, never a pointer followed). It writes no word of the
    scheduler's.
  boot/start.c's requeue exercise (kthread_rqx, kthread_rqx_mover,
    kthread_rqx_yielder, kthread_rqx_pin; PLAN.md, G8p), started
    only by "requeue" on the command line (the boot test's case of
    that name): test code that played the lender before the tree had
    one (since the lending switch, PEB-1099, every blocker on an
    adaptive lock is one), kept as the exercise of the requeue from
    several CPUs at once. A mover pinned on each CPU adds 1 to lent[1] of a thread
    of the exercise's own, calls sched_requeue_lent (runqueue3.c),
    adds 1 to back[1] and calls it again; the threads yield for
    ever. Beside concurrency/lend.c it is the only writer of a
    lending count, and of its own threads' alone; its threads never
    exit, and it
    writes the counts of no other thread. Its end-of-round look at a
    thread's qlv is under that queue's lock (corelock_acquire on
    RQ_LOCK, class rq, nothing else held). After it, the movers
    stopped and every loan counted back, a quiet stretch with no
    requeue in which every yielder must run, RQX_QUIET ticks at
    most (RQX_MARGIN * SLICE_TICKS * (RQX_THREADS + RQX_BUSY): the
    FIFO bound over every thread of the yielders' level in the
    boot, with a margin for work at levels 0 and 1, which that
    bound leaves out; Linear PEB-1143). A yielder that has not run
    is read twice, RQX_LOOK ticks apart (rqx_look_at): its state
    and qof by one load each, every CPU's current by one load, and,
    where qof names a queue, that queue's lists under its lock
    (class rq, nothing else held), nothing printed until the lock
    is released. On no queue and current on no CPU both times, the
    line says LOST, which the boot test fails. LOST too, at one
    look: qof names a queue, under that queue's lock, and none of
    its lists holds the thread (qof is written only under the lock
    of the queue it names, and a tenure links what it names before
    its release). A qof that names no queue of an online CPU, which
    an unpinned thread's never does, is printed as read and called
    neither. Otherwise the line
    says where it is queued and behind what, which the boot test
    calls out of time. How many rounds a yielder has gone without
    running beside the movers is printed and judged by nothing: a
    requeue that changes a queued thread's level links it at the
    tail of the new one, so the movers send a queued yielder behind
    its base level's other threads thousands of times a round, and
    no bound says when it runs. It pays for its units as
    the storm does (storm_pay). By reading; no model has it, and
    runqueue3.lean's test moves the counts as it does (any add).
  boot/start.c's storm (kthread_storm, kthread_stormer,
    kthread_stormed, kthread_stormpin, storm_pay; PLAN.md,
    X12b), started only by "storm" on the command line (the boot
    test's case of that name; its load slows init's exercise), parks
    STORM threads by schedule(SCHED_BLOCK) under a mask
    and wakes them by sched_stub_wake from one thread pinned to
    another CPU: a waker of threads that never exit, which touches a
    thread only by that call. The storm's CPU waits masked for the
    pushes, half a tick at most by the time-stamp counter: the
    test's own masked stretch, in no bound. Before it makes a
    thread it pushes a fresh unit on the thread cache
    (thread_unit_new, thread_cache_push: threads/
    thread_alloc_prims.h, the boot fill's two calls, from a
    thread), so that its threads do not leave the cache empty for a
    creator that is not a thread; a unit so pushed has never been
    handed out, as the boot fill's have not. By reading; no model
    has it.
  The wakers (threads/INVARIANTS.md, Relies, has all eight). Trusted,
    of the three that are not emitted and of the glue: sched_wake and
    sched_stub_wake (scheduler/sched.c) make thread_wake's
    compare-and-swap on the thread they are handed. Only the
    winner reads the pin and pushes the WAKING thread. The
    creation paths in sched.c wake only the record thread_alloc
    returned to the creator. sleep_wake (time/callout_glue.c)
    wakes the thread that armed the callout for
    itself and blocked under the same mask, once, callout_run_due
    having unlinked it. And of the stub's targets: ccb.timer_thread
    (time/callout_glue.c), serial_thread (hal/serial.c), kbd_thread
    (hal/keyboard.c), net_thread (devices/virtio/virtio_net.c)
    and worker (devices/virtio/virtio_blk.c)
    are each set once to a thread that runs handoff_loop, which
    never returns, so none calls thread_exit.
    callout_cancel returns with the function neither running nor to
    run (proved of the emitted callout.c's program:
    time/callout_thm.lean, `cancel_sync`), so no timeout's kick
    outlives its wait;
    a kick's caller hands sleepq_kick a record (records are never
    returned to the slab), and the kick wakes only what it finds on a
    list.
  time/callout_glue.c, the callouts' primitives
    (time/callout_prims.h). Trusted, of what the emitted callout.c
    calls and of what calls it: the mask keeps a caller of
    callout_set on its CPU from its read of cpu_id to the release;
    callout_lock[c] is one core lock per CPU and nothing else takes
    it; callout_running[c] is one word per CPU that nothing but the
    emitted callout.c reads or writes, and so are callout_scan[c]
    (the pass's cursor) and callout_min[c] (the hint), but that
    callout_due reads the hint; all are zero at boot (a NULL
    cursor; a hint the first tick has reached, so the first tick's
    stub posts and the first pass sets it); CALLOUT_BATCH and
    CALLOUT_NEVER in time/callout.h are the numbers
    time/callout.lean's symbols of those names have (16; 2^64 - 1,
    which no tick count reaches); a callout's `prev` word is the
    emitted code's alone, as `next` is; a callout has one owner at a
    time, who sets it only knowing it unarmed and cancels only what
    it set (the model's claim word: sleep_ticks' callout is on its
    stack, set once and cancelled, unmasked, after the wake and
    before the frame dies; a thread's sq_timer is its sleeper's
    alone, scheduler/sleepq.c); a canceller holds no sleepq lock and
    is unmasked; a function, called outside the list's lock since
    X12a, returns (it does not block) and does not follow the
    callout's pointer; the timer thread is pinned, so the word it
    names and clears is one CPU's, and it holds a preemption count
    from before the release to past the clearing (two prims of the
    emitted pass), so it is not switched away from while the word
    names a callout: that a count above 0 keeps a thread on its CPU
    is corelock_prims.h's, read;
    callout_due reads the hint without the lock and the stub acts
    rightly on any answer (the model reads any value there; that
    the word it reads is no later than a listed deadline between
    passes is callout_thm.lean's hint_low, of the program, and that
    a pass does not return with a listed callout due is
    run_due_clean; a stale low hint costs a pass that finds nothing
    due); a callout's function takes no callout lock and arms no
    callout.
  concurrency/lockorder.c, the lock order checked at run time
    (permanent, lockorder.h; PEB-1129). Trusted
    C around the emitted calls, bound to every caller of
    adaptive_acquire, adaptive_release, thread_exit,
    user_return_prepare, intr_dispatch, corelock_acquire,
    corelock_release, corelock_serve and xcall_issue by ld.lld's
    --wrap (the root Makefile; entry.S's two calls among them).
    Nothing proved relies on it: it is a check, of the order
    lockorder.h states (the mixed order of a core lock under an
    adaptive one included, the scheduler layer's core classes
    exempt from it as LOCKORDER's leaves). Relied on only for
    this, by the tests that run with it: each wrapper calls the
    function it wraps once, with the same argument, and does nothing
    else but read ccb.current and the interrupt flag, read
    boot_cpu_unmasked (boot/start.c's word, false until the
    instruction before the boot CPU's first unmask and true for
    good after it: the one exemption of the masked test of an
    adaptive acquire and release, restricted to classes
    ADAPTIVE_FRAME, ADAPTIVE_SLAB and ADAPTIVE_KVA since PEB-1122,
    concurrency/INVARIANTS.md, "No lock above the core is touched
    masked"; tools/bringupcheck.py verifies start.c is the sole
    writer of boot_cpu_unmasked and pins every pre-unmask adaptive
    site and path in build/kernel.elf), read and write
    the current thread's lock_classes and lock_entries
    (threads/thread.h, the record's last two words, written only by
    that thread or by a stub on its CPU while it is current), read
    and write its own CPU's record of the core locks it holds
    (lockorder.c's own storage, written masked by that CPU alone),
    read the list of slot arenas made (vm/slot_arena_table.c,
    slot_arena_owns_lock, the class slotarena's instances), mask and
    restore the interrupt flag around those, raise the
    preemption count around an acquire's check and lower it after
    the acquire, never to zero, or panic (lockorder.h lists what
    panics; since 2026-11-28 also a run-queue-class lock taken over
    more than RQ_UNDER = 1 core lock, and a serve of a lock that is
    not the one core lock the CPU holds, which the scheduler's
    checked bound relies on: scheduler/whole4_pass.lean); so with
    the check passing
    the kernel's behaviour is the unwrapped kernel's, but for masked
    stretches of a few dozen instructions in the wrappers. The link
    takes kstack.o as a copy with kstack_lock made global
    (llvm-objcopy --globalize-symbol), its sections unchanged
    (console_lock is global in printk.c). The
    wrappers of user_return_prepare and intr_dispatch unmask nothing
    and return masked when the function they wrap does (entry.lean's
    call sites' assumption), and intr_dispatch's counts on the thread
    it read before the call, which a stub does not switch from.
    Trusted of the two panics of 2026-11-28 (a run-queue-class lock
    taken over more than RQ_UNDER = 1 core lock by a CPU whose
    lender word is not set, or by a lender over more than
    RQ_UNDER_LENT = 2 or over one that is not a sleep-queue lock,
    or by a lender with interrupts on, since PEB-1099's S6; a serve
    of a lock not
    held alone): that no path reaches them, a user program's included,
    so they are assertions of the design and never an answer to a user's
    call. By reading (R, 2026-11-28, the lines named; PLAN.md, G8p, Part
    2, the depth assertion, has the measurement of 110 boots beside it
    and the requeue stress, user/t_requeue.c):
    (1) Where a queue's lock is taken. In a pass (loop.c: sched_pick at
    52, the drain's and the outgoing thread's sched_enqueue_home, 112
    and wakelist.c 41), or in make_runnable_here for local
    creation, including every pinned thread. Remote creation
    takes no queue lock. Also, since the lending
    switch (PEB-1099), in a lender: sched_requeue_lent (runqueue3.c;
    called by sched_relevel, which lend_changed calls after every
    change of a thread's lending counts, under the lender's chain
    locks: RQ_UNDER_LENT, below; and by the boot's own test) and
    the test's own thread (start.c 1444). runqueue2.lean's enqueue and
    requeue, which nothing called since G8p, are no longer printed
    (and since PEB-726 the second family prints nothing: the pop
    and the pick are runqueue3.c's). A WAKE TAKES NONE:
    sched_wake and sched_stub_wake (sched.c) win the state by
    a CAS, push the thread on a wake list (lock-free) and set need-
    resched or send the reschedule interrupt; the enqueue is the drain
    of a later pass. So a wake under any number of locks takes no
    queue's lock, and the question is only what a CPU holds where a pass
    begins and where a thread is made.
    (2) What a core section calls. Every acquire of a core lock in the
    tree and the calls between it and its release were listed (a script
    over every .c and .h, 63 sections; its output read). Outside the
    scheduler's two classes a section calls leaf helpers only (the port
    reads and writes of pci.c, virtq_alloc, virtq_offer, virtq_reap and
    virtq_free, console_emit, console_flush, the kva pool's and the slot arena's report
    of a bad free, a panic): none takes a lock, blocks, yields, makes a
    thread or copies from user memory. One function returns holding a
    core lock, sleepq_acquire, and each of its eleven callers is the
    same three lines: acquire, sleepq_wake_locked, release. Under a
    sleep-queue lock the calls are the queue's own list routines, the
    wake (1), the futex's copy-in (preemption off, a fault there is
    reported and takes no lock) and proc_signal_ready (a read). So a CPU
    holds two core locks in exactly two places: sleepq_requeue between
    its second acquire and its first release when the bucket indices differ, and
    a blocker's pass, its sleep queue's lock and one queue's lock at a
    time.
    (3) Where a pass begins. Not by preemption under a core lock: an
    acquire's first statement raises the CPU's preemption count
    (corelock.c 18) and the release's last lowers it (35), and the two
    involuntary entries are a release whose count reaches 0
    (corelock_prims.h 38) and an interrupt's exit that finds it 0
    (sched.c 377); a pass itself holds the count at 1 from its entry to
    its exit (loop.c 37, 73, 124), so a release inside it enters
    nothing. Core locks do not mask: a tick or a reschedule interrupt
    does arrive inside a section, its stub sets need-resched and takes
    no lock, and its exit finds the count above 0. By a call:
    sys_sched_yield (sys.c 917), sched_yield (the boot's test alone),
    the idle loop, a thread's exit (thread_life.c 24 to 32, which says
    it holds no sleep-queue lock), the handoff loop of a timer or
    interrupt thread (handoff.c 38), sleep_ticks (callout_glue.c 95,
    after callout_set has released), the storm test's park, and the two
    blocks, sleepq_block (sleepq_prims.h 30, from sleepq_wait_any under
    its one lock) and the turnstile's (turnstile_prims.h 20, called
    by gatelock2.c's turnstile_block under its lock's one chain
    lock: lend_walk, called just before, has released the lock of
    any chain it took at a hop). By (2) none is called inside a
    core section, so the first seven hold none and the two blocks hold
    exactly their lock.
    (4) The requeue, a user's call (FUTEX_REQUEUE, proc/sys.c). By
    reading the caller, wakes and distinct-channel moves are batched.
    A same-channel request caps wakes at THREADS_MAX and gives the
    final batch the entire move count once. This scan holds one lock.
    Holding both locks sleepq_requeue calls sleepq_wake_mask_locked
    with filtering off, next_on, unlink, the sleep queue's own enqueue
    (sleepq.c 32, a list insert, not the run queue's) and dequeue_wake,
    whose sched_wake is (1): its preempt_enable lowers the count from 3
    to 2 and enters nothing. A tick or a reschedule interrupt inside it
    finds the count 2. The first release leaves 1, the second 0 and
    then, with nothing held, the pass the wakes asked for.
    (5) The others asked about. The timeout: sleepq_timer_fn is a
    callout's function, called by callout_run_due in the timer THREAD
    (the tick's stub only posts the handoff, callout_glue.c 78 to 83)
    after the callout lock's release; sleepq_kick takes one sleep-queue
    lock, wakes by (1), releases, and the pass begins at the count's 0.
    sleep_wake the same with no lock. A cross-call's handler runs in a
    stub and is lock-free by its rule; if it interrupted a section, the
    exit finds the count above 0. The reaper (thread_reap) holds no lock
    across thread_free and wakes nobody; thread_free's own sections are
    (2)'s. Thread creation: make_runnable (sched.c 168 to 185; PLAN.md,
    sp2, 2026-12-01) chooses a CPU with preemption off, and either
    calls make_runnable_here, which masks and enqueues, or makes a stub
    wake onto the other CPU's list, which takes no lock (1); its
    preempt_enable is a release whose count reaches 0 only where the
    caller's was 0, which is (3)'s involuntary entry and no new one. Its
    callers are thread_create and its kin, which allocate first (an
    adaptive lock under a core lock already panics), and proc.c 547,
    after the fork's allocation; by (2) no core section calls any. What
    the four sites hold when make_runnable_here takes the queue's lock
    (sched.c 191, 263, 287, 300, through make_runnable): no core lock;
    the measurement, made before sp2 when every creation enqueued here,
    saw the
    record at their releases hold one entry, the lock itself. A user's
    clone reaches the second (proc.c 544 to 547) just after its
    adaptive_acquire of proc_lock, which panics with a core lock held,
    and nothing between takes one; the other three are the kernel's own
    threads' and init's, after an allocation.
    So no path, a user's or the kernel's, takes a queue's lock above one
    core lock or serves a lock not held alone; the panics are of a
    kernel that broke (2) or (3), which is what an assertion is for.
    RQ_UNDER = 1 was of the kernel with lending off. RE-STATED
    (PEB-1099, 2026-12-04) for the kernel that lends: a lender calls
    sched_requeue_lent under what its walk holds, its own lock's
    chain lock and at a hop one more, above it (concurrency/
    LOCKORDER, "Lending", has why they ascend, from lend_walk's
    text). So a LENDER may take a queue's lock over
    RQ_UNDER_LENT = 2 core locks if both are sleep-queue locks; a
    pass or a stub keeps RQ_UNDER, so (1) to (5) above stand as
    they are for every path they name. A lender is a CPU inside
    the lender's bracket, scheduler/lender_prims.h (TRUSTED, since
    PEB-1099's S6): lender_requeue is lender_enter (intr_disable,
    then the store of 1 to this CPU's ccb.lender; a panic if it
    was set), the emitted sched_requeue_lent, and lender_leave (a
    panic if the word is not set; the store of 0; intr_set of the
    flag lender_enter returned, so it never enables of its own
    accord). The emitted relevel's call prints as lender_requeue(t)
    and the model inlines the requeue there: THE BRACKET IS THREE
    LINES OF TRUSTED C BETWEEN TWO EMITTED FUNCTIONS, READ, IN NO
    LISTING AND NO THEOREM (the model has no interrupt flag, so
    the mask would be in no theorem in an emitted form either).
    Assumed of it: the word is set only between the two calls, on
    the CPU that made them, which cannot change between them, being
    masked; no pass and no stub sets it. Checked: of the source, by
    every build, that sched_requeue_lent has the one caller,
    lender_requeue two (the emitted relevel and the boot's
    exercise) and nothing else writes the word
    (tools/lendersites.py); at run time, that a run-queue lock
    over more than RQ_UNDER is taken only with the word set and
    interrupts off (lockorder.c, core_check: of a lender at a hop;
    a lender at its own lock holds one chain lock and is not on
    that path, so its mask is this text alone). The lender's
    masked stretch, new in the list of stretches with no pass: the
    bracket's two ends, the lent admission (within ADMISSION_MAX,
    lockorder_cost.lean, admission_lent_le), the wait for the
    ticket (up to n + n - 1 other parties), the requeue's
    section (requeue_section_bounded: REQUEUE_SECTION_MAX, six
    steps longer since the count of loans taken back is in it,
    scheduler/INVARIANTS.md), the record and the drop
    (recordPath, which has no loop; QUEUE_DROP_MAX, by rq_drop,
    the run-queue lock being the newest entry at a lender's depth
    too). It is a stretch with no pass in INTR_OFF_MAX since 2026-12-14
    (Linear PEB-1165; hal/intr_off_max.lean, Alone.lend and lend_call):
    LEND_BRACKET_MAX + LEND_CALL_MAX_OF with the compiled prices,
    28 + 2 092 at n = 4. The call uses the lender theorem and the
    bracket is build-checked ("Compiled masked paths"). The two
    sleep-queue drops
    after it are unmasked and in no bound. What reaches
    the allowance since the lending switch: every block on an
    adaptive lock (turnstile_block's lend_walk, one chain lock at
    the first hop and two at a later one), so a user's call does;
    and the boot's requeue exercise (start.c,
    rqx_relevel_as_lender, a thread, two sleep-queue
    locks in index order), which is the one measurement of the
    two-lock case: no boot or differential program is known to
    make a chain of two blocked holders.
  lib/strstr.c. Trusted C, the one routine of lib/string.h not
    emitted: strstr(h, nd) returns h if nd is empty, else the first
    address in h, before h's NUL, at which strncmp(h, nd,
    strlen(nd)) is zero, else NULL; it reads no byte past h's NUL
    or past the bytes strncmp reads. It stays C because it returns
    a pointer into a string it is given as const, which the printer
    (model/Print.lean) cannot spell. lib/string.c's other five
    routines are not trusted text: emitted from lib/string.lean,
    each proved of its bytes alone on a CPU (lib/string_run.lean),
    built with the kernel's -ffreestanding -fno-builtin, and their
    object calls nothing (llvm-objdump -dr shows no call and no
    relocation). The compiler's own memcpy and memset calls (struct
    copies and clears) reach those two emitted bodies.
  proc/exec.c, argument staging. exec_begin clears the frame
    pointers in the thread's pack area. Only this call uses it.
    pack_str passes the checked pointer unchanged to copy_in_str
    with EXEC_ARG_STR_MAX and a private frame of that size.
    append_str counts the NUL against EXEC_ARG_MAX (128 KiB).
    Each vector gets a frame of offset and length pairs on first
    use. The dispatcher supplies indices below EXEC_ARGV_MAX.
    The used byte count covers every allocated data page even
    on partial failure. exec_end frees those pages, both slot
    frames and the input frame if present. The dispatcher runs
    it after staging on success or error, as does the kernel's
    init path. exec_into runs it before nonreturning exits.
    exec_make_room checks the reserve before allocating staging
    frames, the new space, ELF scratch and each initial stack page.
    It runs at most one reclaim batch per check, with no locks
    or fork reservations held. Allocation can still fail.
  proc/exec.c, script resolution and null vectors.
    ucopy_word_in supplies a zero word for address zero only in
    SYS_execve, identified by the saved syscall number. Only the
    first argv or envp word can have that address. Other words
    pass to uaccess_copy_in with the checked range unchanged.
    resolve_scripts reads at most 256 bytes into the ELF scratch
    page. parse_script terminates both strings within that prefix.
    At most five rewrites reach the loader. discard_first copies
    forward from higher offsets within the old used count, then
    frees pages beyond the new count. All remaining offsets were
    at least the discarded length. prepend_script reserves room
    for the null slot before shifting within the argv frame.
    append_str bounds every new string against the shared pack.
  proc/exec.c, the loader's primitives (proc/exec_load_prims.h).
    exec_image_size reads the vnode length or, for FUSE, the size
    from image_handle's GETATTR. That call also supplies current
    execute bits before the FUSE open. exec_read_ehdr and
    exec_read_phdrs fill only the requested buffers at the given
    offsets or fail. FUSE uses a private open file and its position
    lock. Local reads take the data lock where present. elf_eh_ and
    elf_ph_ getters report fields as read, _w and _x as bits.
    elf_ehdr_valid checks the fixed header fields. elf_bias gives
    zero for ET_EXEC or the chosen page bias for ET_DYN.
    exec_read_phdrs scans only the interpreter table just read,
    bounding each nonempty end by subtraction before addition.
    The reserved range starts at the bias or lowest fixed page,
    above the main heap allowance, and ends by USER_MMAP_TOP.
    exec_interp saves one main name range. load_one checks both
    ends of the string after reading that range into the reused
    header page. elf_load opens the interpreter like the main file
    and drops its temporary hold after the second walk. Each walk
    releases its own temporary open. Only the main file goes into
    mm->exe. The interpreter supplies the first RIP if present.
    exec_segment converts the effective permission to PROT_READ
    with optional write or execute. It supplies private records to
    proc/sys.c's mm_image_insert for each nonempty interval, file
    first with the absolute limit and optional FUSE handle, then
    anonymous. The trusted list edit preserves offsets and pins
    on splits, drains retired records and skips PTE work in this
    unpublished mm. On error mm_put releases even a partial list.
    The stack record reserves USER_STACK_SIZE (8 MiB) before
    any stack PTE exists. USER_MMAP_TOP leaves one guard page
    below it for the loader and proc/sys.c's placement checks.
    sys_prlimit64 reports the reservation. fault_attempt handles
    absent stack pages as private anonymous memory, with the
    zero frame on read and a private frame on write.
    exec_load_set saves
    its arguments and the program header size. exec_into, on
    ERR(EINVAL) from the loader, makes the caller its group's only
    thread and ends it with SIGSEGV (proc_fault_exit). Of what the
    emitted exec_stack.c calls (proc/exec_stack_prims.h):
    build_stack computes the lowest initial address from the
    packed byte count, random bytes, aligned vectors and shift.
    exec_stack_frame skips whole pages below it and keeps a
    writable frame at each remaining index. exec_str_size is the size
    of the string in the pack's slot, terminator counted;
    exec_stack_put and exec_stack_random copy to the given
    addresses. exec_stack_word, exec_stack_auxv and exec_stack_done
    subtract VECTOR_SHIFT from vector addresses and rsp. This
    trusted translation reserves seven more pairs and EXEC_STR_MAX
    bytes for AT_EXECFN below the random bytes. Static assertions
    check the size, alignment and worst case stack use. stack_write
    panics outside that layout. exec_stack_note and exec_stack_noted
    reuse each slot for the user address after copying its
    string from the staged pages. The primitives
    header's static assertions are that the numbers exec_load.lean
    holds (the sizes, PAGE_SIZE, USER_TOP, USER_MMAP_TOP, the
    errors) are the C's.
  proc/sigmask_prims.h and proc/sigtake_prims.h, the signal words.
    Trusted, of what the emitted sigmask.c calls: sigmask_put writes
    t->sigmask as given and sigmask_get reads it; sigset_or and
    sigset_minus are `|` and `& ~` (the proof asks nothing of their
    results); sigmask_save, sigmask_saved_p, sigmask_saved and
    sigmask_unsave are the mask kept across a wait and its flag. Of
    what the emitted sigtake.c calls, each under proc_lock:
    sig_thread_has, sig_group_has and sig_blocked read bit sig - 1 of
    the thread's pending word, the group's and the thread's mask, as
    0 or 1; sig_thread_take and sig_group_take copy the sender's
    slot of that signal (t->sigfrom, as SI_TKILL, or p->sigfrom: the
    model's word `tf` or `gf`) to the caller's record, then clear
    that bit and no other; sig_handler reads the action's handler
    word, sig_resethand its SA_RESETHAND flag as 0 or 1, and
    sig_handler_reset stores SIG_DFL in the handler word;
    sig_is_init answers 1 when the group's pid is INIT_PID and 0
    otherwise, and writes nothing;
    sig_take_sender and sig_take_action copy the signal and its
    action to the caller's record and write nothing else;
    sig_action_old and sig_action_put copy an action out of and into
    the table (sig_action_old is also sig_fault_action's copy of a
    fault's action to proc_fault_signal's record); sig_group_from and sig_thread_from store the sender
    given in the signal's slot (p->sigfrom, t->sigfrom: the model's
    word `gf` or `tf`) and nothing else, and sig_group_set and
    sig_thread_set set that bit of the pending word and no other.
    A pending word is written only under proc_lock and
    read whole, so its sixty-four bits are the model's sixty-four
    cells; a mask is written by its thread alone. The headers'
    static assertions are that the numbers the Lean holds (NSIG, the
    six signals named, SIG_DFL, SIG_IGN, the two bits, SIG_BLOCK and
    the rest) are the C's.
  proc/sigfatal_prims.h, the group's fatal signal. Trusted, of what
    the emitted sigfatal.c calls under proc_lock: sig_fatal_get reads
    p->pending and sig_fatal_put stores the value given in it and
    nothing else, by a release store that proc/signal.c's leaving()
    pairs with an acquire load. Its static assertion is that NSIG is
    the Lean's.
  proc/exitmark_prims.h, the exit's released mark. Trusted, of what
    the emitted exitmark.c calls under proc_lock: proc_state_get
    reads p->state and proc_released_get p->released, and
    proc_released_put stores 1 in p->released and nothing else, all
    plain, the words being written and read under proc_lock alone.
    Its static assertion is that PROC_ZOMBIE is the Lean's. That
    proc/proc.c's exit makes the group's three puts before its one
    call of proc_released_set, and that sys_wait4 reaps only on
    proc_collectable's answer, is read (proc/INVARIANTS.md, "A wait
    follows the release").
    The idle thread is the record in the CCB, written by sched_init on
    the CPU running it before it takes interrupts.
  hal/smp.c, smp_online. Returns, with an acquire load, 1 until
    smp_start publishes the count of CPUs claimed by a release store,
    once, after every index below it has written its ap_up word; so
    every CPU it counts has its records set, and the indices it
    counts are dense. It only grows. The scheduler's steal rounds
    (scheduler/loop.c, from loop.lean) are bounded by it and index
    queues modulo it.
  Per-CPU base (hal/cpu_prims.h cpu_set_percpu_base,
    threads/thread_prims.h cpu_id). Writing IA32_GS_BASE makes %gs:0
    read the first word of the CPU control block; loading the GS
    selector clears it, so the base is set after gdt_init. cpu_id() is
    that word, this CPU's index.
  hal/trap.c. A registered handler for a vector runs on the
    interrupted context with interrupts masked, exactly once per
    delivery, with the frame entry.S built. A CPU exception (vector
    below 32) whose frame's cs has RPL 3 goes to user_fault
    (hal/user.c); a page fault at CPL 0 goes to uaccess_fixup, which
    continues at the landing when CR2 is below USER_TOP and rip is a
    user-access site; every other CPU exception at CPL 0 stops the
    other CPUs (smp_stop_others, so the unlocked dump is not
    interleaved), prints the frame and panics (root INVARIANTS.md,
    "Kernel-mode faults"); an external vector (32 and up) with no
    registered handler likewise stops the other CPUs, prints the
    vector, CPU and frame (printk_nolock, trap_frame_print) and
    panics without returning (PEB-1172: returning without apic_eoi
    would leave its APIC priority class and below masked on that
    CPU). Not trusted text since 2026-11-12:
    hal/trap.c, the function intr_dispatch, is emitted from
    hal/trap.lean and held to it by hal/Makefile's check. Proved of
    its program, for any answers of the calls: of the three calls
    handed the frame to write, fn(f) is made only with a handler
    registered, user_fault(f) only with none for an exception from
    ring 3, uaccess_fixup(f) only with none for a page fault
    (VECTOR_PF) from ring 0 (writer_calls); a round that reaches the
    body's end made exactly one of the three writers, on its path
    (dispatch_post); so with no handler an exception from ring 0
    returns only as a page fault uaccess_fixup landed, that call the
    one writer of the frame (kernel_fault), every other one is
    at the exception panic, which does not return (panic_held,
    panic_stays), and an unregistered external vector never returns
    and is at the stray panic with no writer made
    (stray_never_returns, stray_panic_held, stray_panic_stays).
    With hal/uaccess_fixup.lean (its one write is f->rip = land, the
    table's landing) that is the frame entry.lean's fault_lands takes
    as `hd`. Read of it: the texts `f->cs & 3`, `f->vector`,
    `intr_handlers[vec]` and `cpu_id()`, that no call but the three
    is handed the frame to write (trap_frame_print takes it const),
    and that panic does not return.
  hal/trap_glue.c, the dispatch's trusted remainder
    (hal/trap_prims.h): the exception names (trap_exception_name),
    the dump (trap_frame_print, unlocked, printk_nolock), and the
    handler table, which intr_register writes at bring-up and
    intr_dispatch reads plainly (hal/ioapic.h: a vector's handler is
    registered before its line is unmasked).
  hal/user_entry.S. syscall_entry is IA32_LSTAR (hal/user.c): on
    entry rcx is the user rip, r11 the user RFLAGS, RFLAGS has IF,
    TF, DF, NT and AC clear (IA32_FMASK), rsp is the user's. It executes
    SWAPGS, parks rsp in ccb.user_rsp through %gs, loads rsp from
    ccb.kstack_top (asm_offsets.h names both; ccb.h asserts them),
    pushes a struct trap_frame with ss USER_SS, the parked rsp, r11
    as rflags, cs USER_CS, rcx as rip, error 0 and vector
    FRAME_SYSCALL, then the registers as entry.S does, saves no
    floating-point state (hal/fpu.c: the registers stay live in the
    CPU), executes STI,
    and calls syscall_glue(frame) with the stack 16-byte aligned: the
    dispatcher runs in thread context with interrupts on. Then CLI,
    sched_irq_exit (the thread may be switched out and resume on
    another CPU), user_return_prepare(frame), the registers restored
    from the frame, rcx and r11 reloaded from the frame's rip and
    rflags, rsp from the frame's rsp, SWAPGS, SYSRETQ: the user sees
    its registers as it left them but rax (the result) and rcx and
    r11 (the instruction's own). Interrupts stay masked from CLI to
    SYSRETQ, so nothing lands on the user stack. user_enter(rip, rsp,
    arg) masks, aligns rsp, pushes the frame an entry from ring 3
    would have left (ss USER_SS, rsp, rflags IF, cs USER_CS, rip,
    every register 0 but rdi = arg), calls user_return_prepare and
    jumps to entry.S's intr_return_user. user_return_to(f) masks,
    makes f the stack pointer and does the same: how exec and init's
    first thread enter ring 3 from C.
  hal/uaccess_site.S. Not trusted text: emitted from hal/uaccess.lean
    by uaccess_gen.lean, and held to the model by hal/Makefile's
    check on every build (2026-11-11; until then these routines were
    hand-written in user_entry.S and the model read beside them).
    uaccess_copy_in_raw(dst, src, n) and uaccess_copy_out_raw(dst,
    src, n) are one REP MOVSB each with rcx = n, between STAC and
    CLAC when smap_enabled; each instruction's address and the
    address after it are an entry of the .uaccess_fixup section,
    gathered by kernel.ld between uaccess_fixup_start and
    uaccess_fixup_end: the two user-access sites (root
    INVARIANTS.md). A fault in one leaves rip at the instruction and
    rcx the bytes not copied (REP MOVSB resumes per iteration), so
    the landing returns rcx; the handler's path back is iretq, which
    restores RFLAGS.AC as it was at the site, and the landing
    executes CLAC. Only hal/user.c calls the raw copies.
    Proved of the two routines as a machine (hal/uaccess.lean: the
    sixteen instructions, the table's two entries, the trap, a
    user-half access free to fault at every byte): called with one
    side inside the user half and the other a mapped kernel buffer,
    a copy never panics, reads only inside its source range and
    writes only inside its destination range, changes no other byte
    (copy_safe); returns in rax the count not copied with the bytes
    before it moved and AC clear, 0 with no fault or not 0 with
    exactly one, landed, on a user address at the first byte not
    copied (copy_returns); and ends within n + COPY_STEPS steps, the
    fault not retried (copy_bounded). Unchecked, the same routine
    reads a mapped kernel byte as user data, or panics on an address
    between the halves (unchecked_reads_kernel, unchecked_panics).
    The table, proved complete over the list of sites
    (hal/uaccess_table.lean, `image_complete`): its first column is
    exactly the pcs of the instructions that address memory through
    a pointer register, in order, and each landing is the
    instruction after its site. Hence, of any image with a complete
    table: a step that reads or writes through a pointer is at a
    listed site (touch_is_site); a page fault on a user address at a
    site continues at that site's own landing (Complete.lands),
    which is how the copy theorems' premise holds (Complete.routine,
    image_routines); and nothing else is landed, a fault of another
    kind, on a kernel address or at any other instruction being a
    panic (Complete.only, trap_fatal, fault_at_site). The generator
    imports both files, so a site without its entry, or a failed
    theorem, means no assembly. The axioms left, each read: the
    printer's text for an instruction is that instruction
    (uaccess_gen.lean, `Instr.asm`, seven mnemonics, and its
    labels) and the assembler encodes it; kernel.ld gathers
    .uaccess_fixup whole and no other file adds to it; trap.c is
    the model's trap (a page fault at CPL 0 to uaccess_fixup, any
    other exception a panic: emitted and proved since 2026-11-12,
    hal/trap.lean's kernel_fault and panic_held, of an exception with
    no handler registered; that the registers and RFLAGS come
    back by iretq with rip the landing is entry.lean's fault_lands,
    proved); the hardware facts above; the cmpb of
    smap_enabled and the ret do not fault; and no instruction
    outside these two routines addresses user memory (every other
    kernel access to it is a call of uaccess_copy_in or
    uaccess_copy_out). syscall/dispatch_copy.lean joins these
    theorems to the dispatcher's: at each of its sites any copy
    inside the checked range has them (copies_stay). The callers of
    the two wrappers are emitted C and nothing else but the boot
    exercise (boot/start.c's probes of a space it built): the ten
    bodies of syscall/ucopy.c, each proved to ask only for a copy
    inside the range its arguments name and no longer than its
    kernel buffer (syscall/ucopy.lean, copies_within;
    syscall/ucopy_sites.lean carries a dispatcher's site through
    its body to this machine); hal/sigframe.c, below; and the sleep
    queue's read of a futex word (scheduler/sleepq.c: four bytes at
    the address its caller gives, which is the word the dispatcher
    checked, handed through proc/sys.c unchanged: read, not proved).
  hal/user.c. syscall_init_cpu, per CPU after cpu_set_percpu_base:
    EFER.SCE, IA32_STAR = 0x13 << 48 | 0x08 << 32 (so SYSCALL loads
    CS 0x08, SS 0x10 and SYSRETQ CS 0x23, SS 0x1b, on AMD too: the
    base has RPL 3, where 0x10, until 2026-12-01, left SS 0x18 there,
    and KVM on an AMD host reset soon after the first programs ran),
    IA32_LSTAR = syscall_entry, IA32_FMASK = IF | TF | DF | NT | AC (NT because
    ring 3 can set it with POPFQ and an IRETQ executed with NT set
    faults, SDM vol. 2, IRET: a call that left by the interrupt
    return, into a handler or a new image, panicked the kernel until
    2026-11-12; user/t_sigret.c, "nt"), IA32_KERNEL_GS_BASE
    = 0. Hence in every kernel context IA32_GS_BASE is this CPU's CCB
    and IA32_KERNEL_GS_BASE is 0, and in ring 3 the reverse: the
    crossings are the SWAPGS pairs in entry.S and user_entry.S, and
    a thread migrates between CPUs only in the kernel.
    user_return_prepare(frame), masked, with frame->cs of RPL 3:
    panics unless the current thread has a space and a stack and
    preemption is enabled; sets the TSS's rsp0 and ccb.kstack_top to
    the thread's stack top (t->stack + KSTACK_SIZE); space_switch to
    the thread's space if ccb.space is another (the lazy install,
    threads/INVARIANTS.md, "Attachment is explicit"); last,
    fpu_user_return (hal/fpu.c) and IA32_FS_BASE = t->fs_base, the
    thread's TLS base. So every entry
    from ring 3 lands at the top of the thread's own kernel stack, on
    whichever CPU the thread returned to ring 3 from, and the
    thread's root is loaded while it is in ring 3; before any of
    that it calls proc_return_to_user(frame) (proc/signal.c), which
    ends the thread instead when its group is leaving and may
    rewrite the frame to enter a signal handler; that call unmasks
    while it works, so the CPU is read only after it; and a frame
    whose rip is at or above USER_TOP is never returned through
    (IRETQ and SYSRETQ fault in ring 0 on a non-canonical rip): the
    thread's group gets SIGSEGV instead. user_fault(frame), for
    a CPU exception at CPL 3: reads CR2, unmasks (this is the
    thread's context: its stack, preemption on), and, for a page
    fault below USER_TOP of a thread with a space, first asks the
    space (vm/space.c, space_fault, with the error code's write and
    fetch bits, 1 and 4, as the kind): if it answers that the access
    is possible now (a copy-on-write page made the thread's own, or
    a fault the entry no longer warrants), masks and returns to the
    entry code, which runs the instruction again; a page fault
    invalidates the faulting translation in this CPU's TLB (SDM vol.
    3, 4.10.4.3), so the retry walks the tables as they now are.
    If the space answers SPACE_FAULT_NOMEM (a write the program may
    make, to a page whose frame is shared, and no frame for it:
    PLAN.md, m5) it prints and ends the thread's group with SIGKILL
    (proc_fault_exit), which no handler takes and which is asked
    of no disposition: the reference kernel's OOM killer's signal.
    Otherwise it either hands
    the fault to the group's handler for the signal the vector means
    (SIGSEGV for a page fault, SIGILL, SIGFPE, SIGBUS;
    proc_fault_signal rewrites the frame, and user_fault masks and
    returns to the entry code) or prints and ends the thread:
    through proc_fault_exit with that signal when it has a group,
    else counting in user_killed and thread_exit()ing.
    uaccess_fixup(frame): CR2 below USER_TOP and rip equal to a
    site's address moves rip to the site's landing and returns true.
    Not trusted text since 2026-11-12: hal/uaccess_fixup.c is
    emitted from hal/uaccess_fixup.lean and held to it by
    hal/Makefile's check, and its answer is proved to be
    hal/uaccess.lean's `fixup` over the table, for any table
    (walk_is_fixup: the first entry whose site is the frame's rip,
    its landing the value written; none for CR2 at or above
    USER_TOP or a rip no entry has). Read of it: the texts
    `read_cr2()`, `f->rip` and the count between the linker's two
    symbols, and that nothing writes the section.
    uaccess_copy_in and uaccess_copy_out wrap the raw sites with
    preemption off and the calling thread's space installed. Not
    trusted text since 2026-11-12: hal/uaccess_wrap.c is emitted
    from hal/uaccess_wrap.lean and held to it by hal/Makefile's
    check. Proved of the two bodies, for any answers of the calls:
    no instruction writes dst, src or n, so every raw copy is of the
    range the wrapper was given (args_kept); the result is the last
    raw copy's (result_is_last); a copy out makes at most
    UACCESS_COW_TRIES + 1 raw copies (raw_calls_bounded), at least
    one (syscall/ucopy_sites.lean, raw_calls_between), and asks
    for the fault-in only after a raw copy left a residue, the leave
    said a retry is allowed, and fewer than UACCESS_COW_TRIES
    retries were made (fault_in_asked). Since 2026-11-16 (PLAN.md,
    m5b) a copy in is the same loop with its own fault-in, since a
    page not yet touched has no present entry and the kernel's
    read of it faults at the site: raw_in_calls_bounded,
    fault_in_read_asked, and syscall/ucopy_sites.lean's
    raw_in_calls_between and wrap_copy_in. Trusted, each a few lines of
    hal/user.c (hal/uaccess_wrap_prims.h): uaccess_enter
    (preempt_disable; a thread with a group and no space, one that
    has left its group (proc/INVARIANTS.md), panics "thread N copies
    user memory after leaving its group"; then space_switch if
    ccb.space is not the thread's; a kernel thread with no space
    keeps the CPU's), because a
    thread that blocked or was preempted inside a syscall resumes on
    whatever root its CPU last loaded and the user half a copy
    reaches must be its own, and a fault at the site under
    preemption off takes no lock (the fix-up path);
    uaccess_leave_retry (preempt_enable, answering
    whether the thread has a space and the caller did not already
    have preemption off, read before the enable);
    uaccess_fault_in (space_fault_in on the destination range for
    the calling thread's space: a write fault's answer for each
    page, copy-on-write pages become the thread's own and
    untouched ones take a frame); and uaccess_fault_in_read (the
    same on the source range with a read fault's answer: an
    untouched page takes the zero frame, read-only). With CR0.WP
    the kernel's write to a copy-on-write page faults at the site as
    any refused write does, and the loop is where it is answered,
    in thread context and holding only what the caller holds, of
    which space_fault needs none (vm/INVARIANTS.md,
    "Copy-on-write"). A copy that still faults is reported. Not
    proved here, and vm's to state (row V1): that a fault-in that
    answers 1 leaves every page of the range writable by the thread
    unless that space's own operations fork, unmap or protect the
    page (another space's fork, fault or exit never takes it
    away). A fault-in that answers 0 (a page unmapped or read-only,
    or no frame) is final. The join is hal/uaccess_retry.lean,
    proof-only (2026-11-12): over vm/cow_thm.lean's `writable_kept`,
    an entry of the range mapped writable stays so across any run
    in which no CPU write-protects or clears an entry of the range
    (writable_window), and the raw copy made after the fault-in,
    one run of hal/uaccess.lean's machine, then returns 0 with
    every byte moved (retry_whole), so the loop ends there. Its
    hypotheses, each read and none proved: that the fault-in's 1
    means every entry of the range is mapped writable (vm's model
    has the store for one page, fault_private and fault_widen, and
    no return value or loop over a range); that the processor
    faults a kernel write to a user address only if its entry was
    not writable at some moment of the copy (vm's model has no TLB
    and no bytes and its lock is a specification); that the
    space's own operations leave the range alone meanwhile (else
    the loop asks again, within raw_calls_bounded, which needs no
    hypothesis); and the map from an address to its entry. The wrappers
    pass their three arguments on, which is hal/uaccess.lean's
    `Entry`; the install and the caller's buffer being its own and
    mapped are what its theorems take from this file, unproved.
    syscall_glue is the Linux x86_64 register convention:
    rax = syscall_dispatch(rax, rdi, rsi, rdx, r10, r8, r9). The
    dispatcher's primitives are proc/proc.c's, proc/exec.c's,
    proc/sys.c's and files/calls.c's (trusted C with no hardware
    facts: proc/INVARIANTS.md, files/INVARIANTS.md), none of which
    calls a copy: the bodies that do are syscall/ucopy.c's, emitted,
    and the trusted C between a dispatcher's call and one of them
    hands the checked pointer on unchanged (syscall/INVARIANTS.md
    lists each such line: vfs_path_in, pack_str, clone_settid,
    copy_in_fpu, sys_futex's word, the kept clear_child_tid).
    In files/calls.c, trust range_begin and range_end to keep and
    release both pins across all paths. Only those kernel pointers
    enter the copy loop. range_io restores pio_on after each call,
    moves at most SYS_WRITE_MAX bytes through the thread's chunk
    and holds only the memory file's data lock. range_offset stages
    eight bytes. Advice only validates arguments. Range sync uses
    the held file's sync method without any user address.
    In proc/proc.c, clone3_tail scans at most SCRATCH_LEN bytes.
    clone3_args zero-extends 64 to 88 bytes from scratch, checks
    flags and bounds the stack sum by USER_TOP. The dispatcher
    checks the decoded tid pointers. proc_new clears caught handlers
    under proc_lock before publication when CLEAR_SIGHAND is set.
    In files/calls.c, vn_stat_flags_ok accepts only AT_EMPTY_PATH,
    AT_SYMLINK_NOFOLLOW and AT_NO_AUTOMOUNT. stream_stat fills one
    zeroed kstat from the held file's operation table and serial or
    its pipe's serial. Inode one is shared by epoll and eventfd.
    Adding one to a serial assumes fewer than 2^64 - 1 opens per
    boot. stat_of saves the kstat and mount and birth details
    in one zeroed stat_record in thread scratch. files/tmpfs.c
    sets btime before publishing the node. tmpfs_btime reads it
    only for a pinned vnode with the tmpfs operations table.
    statx_begin checks scalar arguments and may clear the first
    path byte. sys_statx uses sys_stat and repacks its successful
    result into 256 initialized scratch bytes. Mount IDs assume
    fewer than 2^32 - 3 mounts per boot.
    Trust proc/sys.c to narrow IDs and counts to 32 bits and
    validate all targets before storing under proc_lock. It sorts
    at most 64 supplementary gids and checks privilege again at
    commit. The group snapshot count occupies scratch bytes
    256 through 259 after the list. The triple uses three words
    indexed by constants 0 through 2. Only the dispatcher moves
    these to or from userspace. proc/proc.c copies the credentials
    and their atomic effective pair on fork and checks signal
    targets under the lock. proc/exec.c copies four aux values.
    At exec commit it copies both effective IDs into their saved
    slots under proc_lock. files/unix_glue.c checks write access
    on the referenced path vnode and drops it on denial.
    proc/sigtake_prims.h and proc/signal.c carry the first real
    sender uid with its pid through delivery. The thread unit
    owns 64 sender pairs (512 bytes, threads/thread_alloc_unit.c)
    for its lifetime. Pending bits gate reads after reset.
    Trust files/vfs.c and vnode_prims.h to check search before
    stepping, consume the directory on error and retain a covered
    child under mount_lock only on a verified name match (up to
    NAME_MAX bytes). files/calls.c and mountcall.c check access,
    owner and root at use. files/tmpfs.c serializes sticky entry
    checks with mutations and sets creator IDs before publication.
    files/procfs.c prints a locked snapshot of at most 64 groups.
    files/unix_glue.c and fuse_glue.c capture the effective pair
    atomically. FUSE lengths and positive errors fit in 32 bits,
    widened before negation. These policies and snapshot contents
    are trusted. The copy ranges and walk references remain proved.
    In proc/sys.c, prctl_name_in clears 16 scratch bytes and passes
    the checked address unchanged to copy_in_str with bound 15.
    Trust it to accept truncation and reject faults. The name
    primitives move 16 bytes between scratch and the caller's
    comm. proc/proc.c copies comm and no_new_privs before making
    the child runnable. proc/exec.c copies at most 15 basename
    bytes into a cleared comm. The leader snapshot in struct proc
    and its copy in files/procfs.c use proc_lock. Only the caller
    can set its sticky bit. Trust proc/mm_alloc.c to initialize
    dumpability to one and copy it on fork under the mm lock.
    proc/sys.c reads and stores the validated bit under that lock.
    In proc/sys.c, sys_time and sys_timeval split clock_ns of
    CLOCK_REALTIME into seconds and, for timeval, microseconds.
    They fill 8 and 16 scratch bytes. sys_timezone clears eight.
    Only the dispatcher's checked sites copy these results out.
    file_access reads the same modes for X_OK or calls vn_access
    on the vnode pinned by the file. Neither changes a reference
    count or follows a user pointer.
    files/calls.c's faccessat2_args_ok reads only its arguments.
    It returns one exactly when mode has only R_OK, W_OK or X_OK
    bits and flags only AT_SYMLINK_NOFOLLOW, AT_EACCESS or
    AT_EMPTY_PATH bits. The dispatcher checks this before the
    path copy and passes the flags to sys_faccessat.
    clone_settid has a second duty: after its copy, whose answer
    it ignores, it makes the thread that sys_clone prepared and
    kept in the caller's record, and frees what was kept; the
    dispatcher's text calls it exactly when sys_clone kept one
    (proc/INVARIANTS.md, "The tid word before the child").
  hal/fpu.c. Not trusted text: generated from hal/fpu_defer.lean
    (and hal/fpu_lazy.lean's `restore`) by fpu_gen.lean, and held
    to them by hal/Makefile's check on every build (hand-written
    until 2026-11-11; a save at every entry from ring 3 until
    2026-11-12, when the owner decided to defer it to the switch).
    The rule: a thread's state is the registers of the CPU that
    holds it, else its area; a CPU holds a thread when its owner
    word names the thread and the thread's mark names the CPU.
    Nothing is saved at an entry from ring 3. The four functions
    are four statements of fpu_defer.lean's program: fpu_sync(t),
    the forced save, is FXSAVE64 into t's area if this CPU holds t,
    masked from the test to the save; fpu_user_return(t) is
    FXRSTOR64 from t's area, skipped when this CPU holds t, and
    otherwise the owner word set, the load, the mark set, in that
    order; fpu_area_init(a) and fpu_area_copy(d, s) call fpu_sync
    for the calling thread, clear its mark, and then write the
    reset image, or one image to another. The fifth call is in
    scheduler/loop.c, emitted: schedule calls fpu_sync(cur) before
    ctx_switch (scheduler/loop_gen.lean prints it as part of the
    switch; the text is fpu_defer.lean's hookCall).
    Proved of the scheduler's own program. hal/fpu_defer.lean:
    scheduler/whole3.lean's loop with the real run queue, wake list
    and drain, the floating-point code (the work) at the head of the
    loop's body and the forced save of cur before its one switch.
    rel_reach: that program simulates whole3.lean's, the work and
    the hook no step of it (the hook at the switch's pc), so the
    loop's theorems hold beneath it and no pc of the loop or of the
    families proved over it moved to put the save there. Sched,
    read of the loop's invariant through the simulation: in the
    work ccb.current is the thread whose context the CPU runs
    (current_is_self), at the hook cur is that thread, a thread's
    context is on one CPU, and it is RUNNING. hal/fpu_defer_inv.lean
    and hal/fpu_defer_step.lean: FInv, the invariant of the
    registers, the areas, the ghost, the owner and the mark, kept
    by every step (finv): a CPU that holds a thread has its state in
    its registers (V), and a thread's area is its state unless the
    CPU that runs it holds it (area). hal/fpu_defer_thm.lean, of
    every reachable state: a CPU in ring 3 has in its registers the
    state of the thread its ccb.current names
    (user_registers_defer), and its owner word and that thread's
    mark name each other, so they are no other thread's
    (no_other_in_ring3); what a copy out of the calling thread's
    area reads is its state (read_is_state: the signal frame's
    image, clone's start block); at the switch the outgoing thread's
    area is its state (switch_saved), and so is the area of every
    thread that is not RUNNING (off_cpu_saved); the skipped load is
    sound (skip_sound_defer); the state function (state_is_val);
    and a step changes a thread's register file only if it is that
    thread's own ring-3 write or its own whole write of its area in
    the kernel (val_step_defer: hal/fpu.lean's val_step). Under
    x86-TSO hal/fpu_defer_tso.lean (model/Switch.lean, as
    scheduler/loop_tso3.lean): the drained view of every state is
    SC-reachable (fpu_defer_tso); in memory itself the area of a
    thread that memory shows not RUNNING is its state
    (off_cpu_saved_tso), though the hook's save is a plain store
    that ctx_switch does not drain; resume_saved, pending_running
    and blocked_saved hold of this program. hal/fpu_defer_sim.py
    checks every clause on executions; a forced save dropped or made
    after the mark's clear fails there.
    The specification is hal/fpu.lean's machine: each thread has a
    register file of its own (the ghost val), which only its own
    instructions in ring 3, its own exec or rt_sigreturn, its making
    and its end change (val_step), and a thread in ring 3 on any CPU
    has the CPU's registers equal to it (user_registers). The
    programs that save at every entry are still proved and are no
    longer the C: hal/fpu_entry.lean (abs_reach: the eager program
    is that machine's), hal/fpu_lazy.lean (lazy_refines: the skipped
    load), hal/fpu_loop.lean and hal/fpu_loop_tso.lean (the lazy
    program in the loop), with their x86-TSO modules. They are where
    two cases are proved that the loop's program does not have: that
    a child's image is its parent's state at the fork, and a dead
    thread's record and its reuse (hal/fpu_entry.lean's spawn and
    reap, under a stand-in scheduler, with the save at the entry).
    Of the save at the entry they are also proved in the real loop,
    with no discipline assumed of the run: hal/fpu_life.lean, of
    threads/life2.lean's program (a thread's making from the cache,
    the capped thread_alloc the C has, its first act, thread_exit,
    thread_free's reset of the record),
    keeps fpu_loop.lean's FInv with three windows more (the first
    act, the reset of a record no CPU runs, the start block), and
    proves user_registers_life, off_cpu_saved_life (but of the
    record being reset), val_step_life, fork_state (a new thread
    begins with its maker's state at the fork) and start_block;
    hal/fpu_life_sim.py checks every clause on executions. Under
    x86-TSO too (hal/fpu_life_tso.lean, by threads/life2_tso.lean's
    bridge): the invariant, user_registers_life, area_is_state_life,
    off_cpu_saved_life, skip_sound_life, fork_state and start_block
    hold of the drained view of every state the store-buffer machine
    reaches on that program (the _tso theorems; the simulator's `tso`
    mode checks the clauses there); val_step_life, a theorem of one
    step, is not carried. Of the
    deferred save these two are read, below.
    What is trusted, each read:
    The harness. syscall_entry and intr_dispatch save nothing;
    user_return_prepare calls fpu_user_return last, after the space
    is installed, with interrupts off from there to the crossing
    (the exit path, and proc_return_to_user and user_fault mask
    again before they come back to it), so no switch falls between
    the test or the load and the return. fpu_sync masks interrupts
    from its test to its save (intr_disable and intr_set in its
    text), so the CPU whose registers it saves is the one whose
    owner word it read. Every switch from a thread is schedule's
    ctx_switch (a blocking call, a preemption at sched_irq_exit,
    thread_exit's last), so the hook runs for each. The model takes
    no switch inside the work; in the C fpu_area_init and
    fpu_area_copy run in thread context, and a preemption between
    their fpu_sync and their clear, or between the clear and the
    bytes, is a switch whose own fpu_sync saves again or finds the
    mark clear, the thread making no return to ring 3 between.
    exec resets the thread's own area at its point of no return
    (proc/exec.c); clone copies the parent's area into the start
    block by fpu_area_copy called by the parent, whose forced save
    is what makes the area the parent's registers (read_is_state),
    and the child's first act copies that block into its own area
    (scheduler/sched.c); signal_frame_push copies the thread's area
    into the frame, forced save first, and then resets it, so the
    handler starts with the reset state as Linux's does
    (hal/signal.c; user/t_musl.c has the lines that compare, and
    reads the registers back from the frame, after the handler and
    in a forked child). No other code reads or writes an area
    (PLAN.md, S4's grain (7), lists every use with its file and
    line: no core dump, no ptrace), and every read or write of a
    thread's own area is by that thread, which is why saving and
    clearing for the caller is saving and clearing for the area's
    thread. A thread that ends is switched from like any other; its
    record's next thread clears the mark by its first act before it
    first returns to ring 3 (hal/fpu_prims.h).
    No kernel instruction touches the registers: the kernel is
    compiled -mgeneral-regs-only and its assembly uses no x87 or SSE
    instruction but fpu_fxsave and fpu_fxrstor, so from an entry
    from ring 3 the registers are as ring 3 left them, the thread's
    state, until fpu_user_return on that CPU loads others: which is
    what lets the save wait for the switch.
    The printer (model/Print.lean), as for every generated file.
  hal/fpu_prims.h. fpu_fxsave(a) is FXSAVE64 m512: it writes the
    x87, SSE and MXCSR state of the executing CPU, whole, to the 512
    bytes at a (16-byte aligned), and changes no register; the
    program's load of reg and store of the area. fpu_fxrstor(a) is
    FXRSTOR64 m512: it loads that state from a, and faults (#GP in
    ring 0) only if the image's MXCSR has a bit set outside
    MXCSR_MASK; every image it is given was written by FXSAVE64 or
    is the reset image, or passed copy_in_fpu's MXCSR_MASK check
    (which refuses any image with a bit set outside the mask); the
    program's load of the area and store of reg. (Intel SDM vol. 2,
    FXSAVE and FXRSTOR; vol. 1, 10.5.) Both run masked (fpu_sync's
    own mask; the return path's), so the CPU whose registers they
    move is the one whose owner word the test beside them read.
    Under x86-TSO the model takes FXSAVE64's write of the area as a
    plain store that waits in the CPU's buffer (the hook's is still
    there across ctx_switch: hal/fpu_defer_tso.lean); nothing is
    assumed of the instruction for that, and a processor that
    drains at it has only executions the model already has.
    fpu_area_of(t) is t->fpu, a frame of the thread's unit
    (threads/thread_alloc_unit.c), checked not NULL. The calling thread,
    where a function wants it from a thread context, is
    thread_self() (threads/thread_prims.h; threads/INVARIANTS.md,
    "Reading the CPU's block"). fpu_owner[c].t is the program's owner[c], a
    word per CPU on its own cache line, zero at boot, read and
    written by CPU c alone and masked, compared and never followed.
    fpu_mark(t) is the program's fcpu[t], a word at offset 512 of
    t's area frame (a page; FXSAVE64 writes the 512 bytes below it
    and no more), read and written by the thread itself, masked, or
    cleared by it in thread context, and read on the thread's own
    CPU by fpu_sync, in schedule too, through fpu_mark_peek, which
    is 0 for a thread with no area (a CPU's idle, which schedule
    switches from like any thread) and for no thread; fpu_mark_clear
    does nothing for a thread with no area (the idle, from which the
    boot resets a start block). A new thread's mark is cleared by
    its own first act, user_thread_start's fpu_area_copy into its
    area (scheduler/sched.c), before its first return to ring 3:
    without it a recycled record, whose frame and mark are kept
    across the reuse, returns with its predecessor's registers
    (hal/fpu_lazy.lean's store at pc 47; hal/fpu_lazy_sim.py,
    nomark). The fpu_sync before that clear saves whatever the CPU
    holds into the new thread's area, which the copy then
    overwrites whole.
  hal/fpu_image.c. Trusted C. fpu_init_cpu, per CPU at bring-up:
    CR4.OSFXSR and CR4.OSXMMEXCPT set, CR0.EM and CR0.TS clear,
    CR0.MP and CR0.NE set (so FXSAVE64, FXRSTOR64 and ring 3's x87
    and SSE instructions execute without #UD or #NM), FNINIT and
    MXCSR 0x1f80; CR4.OSXSAVE stays clear, so no XSAVE state exists
    and an AVX instruction in ring 3 is #UD. The boot CPU records
    that reset state by FXSAVE64 as the image every new area starts
    from. A thread's area is 512 bytes, 16-byte aligned, in a frame
    of its unit (threads/thread_alloc_unit.c, t->fpu). fpu_image_reset(a)
    copies the reset image to a and fpu_image_copy(d, s) one image to
    another, 512 bytes each by memcpy: the program takes an area as
    one value, so that these move all of it is read here.
    copy_in_fpu(w), the dispatcher's site for rt_sigreturn's image:
    FPSTATE_LEN bytes into a kernel buffer (by the emitted
    fpu_image_in, syscall/ucopy.c, which it hands w unchanged and a
    local buffer of that size); refuses any image whose MXCSR has a
    bit set outside the mask the reset image reports (bytes 28..31;
    0xFFBF when it reports 0), leaving the thread's area untouched
    and returning non-zero so the dispatcher calls sys_sigreturn_fail
    (SIGSEGV, matching Linux x86_64's #GP fixup in
    restore_fpregs_from_user without taking a ring-0 fault);
    otherwise into the current thread's area through fpu_area_copy,
    which the return loads: the program's write of a thread's own
    area (fpu_defer.lean, pcs 32 and 33) with the image for its
    value, by reading. The array fpu_owner is here.
  hal/signal.c. The signal frame is Linux x86_64's struct
    rt_sigframe: the return address (the handler's restorer), a
    struct ucontext of SIGFRAME_UC_LEN bytes (flags, link, the
    alternate stack's stack_t, a struct sigcontext with every general
    register, rip, eflags, the selectors, the fault's error, vector
    and cr2, the old mask, and the user address of the FXSAVE image;
    then uc_sigmask), and a struct siginfo of 128 bytes (signo, code,
    and si_addr for a fault or si_pid and si_uid for a sent signal,
    the two overlaid as in Linux's union); the image is
    FPU_AREA_SIZE bytes above it at a 64-byte boundary. signal_frame_push(f, t, d): refuses a handler at or
    above USER_TOP; places the image and the frame below f->rsp less
    the 128-byte red zone, or below the top of the alternate stack,
    the frame's address 8 below a 16-byte boundary (as after a call).
    What is trusted of it is the stack pointer it starts from
    (alt_sp + alt_size or rsp - 128, wrapping: any value), the
    composition of the frame and the thread's area (as that entry
    from ring 3 saved it) in a kernel buffer of SIGFRAME_MAX bytes
    (signal_frame_fill, which is given the two addresses as numbers
    and touches no user memory), and the rewrite of f. The
    placement below that pointer, the refusal of one whose
    subtraction would wrap or whose end is above USER_TOP (the only
    check on this kernel-chosen user address, and outside the
    dispatcher's proof) and the copy out are not trusted text:
    hal/sigframe.c is emitted from hal/sigframe.lean and held to it
    by hal/Makefile's check. Proved there, for any 64-bit stack
    pointer: no subtraction wraps; the range copied is below the
    pointer and within 1038 bytes of it, ends at or below USER_TOP
    and is at most SIGFRAME_MAX bytes (frame_within); the frame's
    structures end below the image and the image inside the buffer,
    fp a multiple of 64 and fr 8 past a multiple of 16
    (frame_layout); and so the copy, on the machine of
    hal/uaccess.lean, writes user memory only inside that range
    (syscall/ucopy_sites.lean, frame_copy_out). The refusals are
    the ones the trusted text made (sigframe.lean, "The check is the
    old one"). It then
    rewrites f: rip the handler, rsp the frame, rdi the signal, rsi
    the siginfo, rdx the ucontext, rax 0, DF and TF clear, the user
    selectors, and vector 0. signal_frame_restore(f, uc, mask), over
    an image the dispatcher's checked site copied in, is not trusted
    text either: hal/sigreturn.c is emitted from hal/sigreturn.lean
    and held to it by hal/Makefile's check. Proved there, for any
    rip, eflags, selectors and uc_flags in the image and any rflags
    in the calling frame (restore_user, write_checked): an image is
    refused, before any word of f is written, when its rip is at or
    above USER_TOP, when its cs, the privilege bits aside, is not
    USER_CS, or when uc_flags has UC_STRICT_RESTORE_SS and its ss,
    the privilege bits aside, is not USER_SS; otherwise the frame's
    rip is the image's and below USER_TOP, its selectors are
    USER_CS and USER_SS, and its RFLAGS have IF and the reserved
    bit 1 set, IOPL 0, VM, VIF, VIP and everything from bit 22
    up clear, of the image's the ten flags of Linux's FIX_EFLAGS
    (the arithmetic flags, TF, DF, RF, AC) and ID and NT as the
    calling frame has them. The refusals and the flags are the reference
    kernel's, on whose return a selector that is no user segment and
    an address that is not canonical fault: user/t_sigret.c hands
    twenty-one hostile contexts and frames to both kernels and they
    agree on each (for fp_mxcsr, under KVM/hardware where the CPU
    faults on reserved MXCSR bits; QEMU TCG never faults on them, so
    Linux does not catch it there and test/boot/run.sh holds Punix
    to SIGSEGV under TCG; the trusted text this replaced forced the
    selectors, took ID from the image and dropped RF); NT is the
    handler's, as Linux leaves it (t_sigret's nt), the interrupt
    return that carries it being made with the kernel's NT clear
    (IA32_FMASK, syscall_entry's line).
    proc/sigmask_sim.py compares the arithmetic with the bitwise
    operators. rsp is the image's, any value: the processor checks
    a stack pointer when ring 3 uses it, not at the return
    (t_sigret's rsp_noncanon).
    What is trusted of it is nine small functions of hal/signal.c
    (hal/sigreturn_prims.h): the five reads of the image
    (sigctx_rip, sigctx_rflags, sigctx_cs, sigctx_ss,
    sigctx_uc_flags) and the one of the calling frame
    (sigctx_frame_rflags), the copy of the sixteen general
    registers and of no other word (sigctx_regs), the write of
    rip, rflags, cs and ss as given with vector 0 (sigctx_enter),
    and the hand-back of uc_sigmask (sigctx_mask), which
    proc/sigmask.c cuts. A frame whose vector
    is not FRAME_SYSCALL leaves the syscall path by entry.S's
    intr_return_user (user_entry.S compares after
    user_return_prepare): IRETQ restores rcx and r11, which SYSRETQ
    would overwrite, so a handler's interrupted context and an
    exec'd image's zeroed registers arrive whole. The image's own
    copy, copy_in_fpu, is hal/fpu_image.c's.
  boot/start.c's sleeper (kthread_sleeper) masks to read its CPU and
    that CPU's tick count together: two loads (movq %gs:0, then the
    block's ticks), no store, no loop, by reading. No model has it
    (PLAN.md, X10's row 23).
  boot/start.c's spawner (kthread_spawner) runs while user programs
    do, so it makes its threads by thread_create_try: on THREAD_NONE
    (thread_cap alive, or no unit) it ends the round, skips it and
    tries again the next; the first refusal is reported once
    (unless "init=" quiets the reports); its count of spawned
    threads is of those made. By reading; no model has it.
  boot/start.c's busy threads (kthread_busy) run while user programs
    do, which can hold every frame (PLAN.md, m4), so frame_round
    takes a frame and then an object and, when either is not had,
    gives back what it took and skips the round; the first such
    round is reported once (unless "init=" quiets the reports and
    "reports" is not beside it). It panics only on a frame or an
    object that did not hold its value. By reading; no model has it.
    No other exercise thread that runs once init exists allocates:
    the sleeper's and the burst's callouts are static, the remote
    and the region watch take nothing, and the spawner's threads are
    thread_create_try's (above).
  boot/user_test.S. A ring-3 program for the boot exercise, position
    independent, naming no kernel symbol, assembled into .rodata and
    copied into a user page by boot/start.c's ring3_selftest; it uses
    SYSCALL with Linux's convention and nothing else of the kernel.

Unix98 terminal trust boundary
------------------------------

devices/tty/pty.c and tty.c trust the static 64-slot table, the
four-byte ioctl copies, the hangup test in the wait primitive and
the output callback. The tty lock covers each discipline call and
the 16384-byte output ring. Only the ring changes during echo.
The callback bounds each append and tests the space for both bytes
of a translated newline. Waits, wakes and signals run unlocked.
The generated discipline and tty I/O proofs are unchanged.

The master publishes its packed effective IDs before the generation.
Slave lookup reads the IDs between two matching nonzero generation
reads so slot reuse cannot mix owners.

files/devpts.c allocates a root or one child per lookup. Names are
at most two decimal digits for indices below 64, or ptmx. Each
child pins the root. files/vfs.c registers the filesystem and
bounds the device table. files/consdev.c selects master, console
or controlling slave. files/procfs.c renders the slave number and
device from the held vnode and the protected controlling tty.
proc/proc.c clears all controlling references under proc_lock
before reuse. Generation counters assume fewer than 2^64 opens
per slot. The publication word permits directory enumeration
without acquiring proc_lock under a file lock.
