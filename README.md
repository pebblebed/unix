This is a formally verified, Linux-binary-compatible, cleanroom
implementation of a UNIX-like operating system, Punix. We start with
human-readable text, throughout. Inspiration drawn from a lifetime
of experience with building large, hard-to-qualify systems such
as operating system kernels, virtual machine monitors, JIT
compilers and runtimes, and the like.

We make a few simplifying assumptions due to the novelty of our
build environment. We only support x86\_64, aarch64, and riscv.

Design commitments, each spelled out in the INVARIANTS.md named:

  - Written in C. (root)
  - Preemptible and reentrant by default; no big lock; every shared
    datum names its guard. (concurrency/)
  - Interrupts are threads. A stub runs in interrupt context and does
    one of four things: acknowledge, wake a thread, tick the
    scheduler, or run a cross-call handler. Everything else a device
    needs is done by its interrupt thread, and all ordering among
    handlers is scheduler priority, not hardware priority. Cross-calls
    are synchronous and the initiator polls while it waits. (root,
    concurrency/, scheduler/, arch/)
  - clone is the one creation primitive. Threads, address spaces and
    processes are separate entities; fork, vfork and pthread_create
    are clone with flags. (proc/, threads/)
  - Two kinds of lock. Adaptive locks, with priority lending and a
    hand-off to a waiter that has lost (concurrency/gatelock2.lean,
    emitted as gatelock2.c), above the scheduler core; bounded core spin
    locks inside it; stubs take none. Lock order is a global ranking
    over the layers of the system, registered in concurrency/LOCKORDER.
    (concurrency/)
  - Bounds are stated in symbolic constants bound per architecture,
    so proofs are parametric in the hardware. (arch/)

Map of the source tree:

```
   COPYRIGHT             Copyright 2026 Pebblebed Management Company,
                         LLC; covers every file, generated ones too,
                         but musl's release file in third_party/
   INVARIANTS.md         system-wide guarantees; the form every
                         INVARIANTS.md follows
   PLAN.md               current goal, decisions, milestone status
   Guarantees.lean       the index of INVARIANTS.md's Guarantees: for
                         each, the theorems that back it restated, the
                         instance, the trust and what is not covered
   CLAUDE.md             reading order and rules for agents
   HACKING.md            environment setup, build, the recipe for a
                         proved module, traps already found
   Makefile              make, make run, make run-gui, make test
   mk/flags.mk           toolchain and flags shared by all Makefiles
   lakefile.toml         the Lean 4 package; see "Models and proofs"
   lean-toolchain
   model/                the shared C subset: Lang.lean (syntax,
                         flat form), Print.lean (the printer; only
                         the *_gen.lean files import it),
                         Sem.lean (n-CPU SC
                         interleaving semantics, invariant method),
                         TSO.lean (x86 store-buffer semantics; the
                         store-buffering litmus), TSORun.lean (a TSO
                         run as a list of instructions and flushes;
                         a store-free program's is the SC run of
                         its instructions), Count.lean (a sum
                         over the CPUs, a count of an array's words:
                         reference counts), DRF.lean (data-race
                         freedom for TSO: plain stores under a lock,
                         or a lock per chain by per-CPU footprints,
                         have an SC view; DRFStart.lean: the
                         footprint form from any start, for a test
                         that begins with threads made; DRFStep.lean:
                         the footprint form for runs under a
                         discipline on callers), Erase.lean (the
                         same for a program whose only plain stores
                         are to words no instruction reads: off those
                         words its TSO states are SC states), Lag.lean
                         (the same for
                         a word its owner stores plainly while others
                         compare-and-swap it, the thread state word:
                         the SC execution that puts each store at its
                         flush), Wait.lean (the same again for a word
                         whose reader waits out one stale value, the
                         link of an exchange push: a reader that has
                         read only PENDING has not read, and a store
                         so waited for may be made early), Switch.lean
                         (the same as Lag.lean past a context switch:
                         the buffer stays with the CPU, a switch's
                         save is an entry in it, and no context is
                         resumed while its save is in another CPU's
                         buffer), Havoc.lean (an unlocked load whose
                         reader relies on nothing about the value: a
                         TSO run of the program is a TSO run of the
                         program with that load a read of any value,
                         given the value's range, which it proves of
                         an array directly on the TSO steps),
                         TSOIrq.lean
                         (x86-TSO for the interrupt discipline: one
                         store buffer a CPU, shared by its thread
                         level and its stub; where no load is
                         forwarded across the two it is TSO.lean's
                         machine with a buffer an agent, so nothing
                         is assumed of the hardware at an interrupt;
                         tso_irq_sim.py is that machine on
                         executions), Chain.lean (linked
                         lists over a link word), Refine.lean
                         (procedure specifications: a client proves
                         against an abstract body and reads the result
                         off the program with the real body inlined),
                         Call.lean (calls by contract: a callee's
                         real body checked once against its abstract
                         one, and from that, for every client written
                         with the abstract bodies, the refinement of
                         the client with the real ones, its pc map
                         constructed from the client's statement and
                         no check of the inlined program run; the
                         map also as a list built in one pass and
                         proved equal to it, for a client whose
                         theorems read it at many pcs),
                         CallAt.lean (the forward map of a call by
                         contract, `psi`: an abstract pc that is
                         the client's own instruction to the one
                         pc it stands at with the real bodies, by
                         which a statement says where a CPU is
                         with no pc named by its number),
                         Flag.lean (a program that never writes the
                         interrupt flag never changes it: the
                         vocabulary of files/unmasked.lean, here so
                         that the lock's contract can ask it of its
                         bodies),
                         Sim.lean (forward simulation against an
                         abstract program with state of its own: one
                         real step answered by any number of abstract
                         ones), Progress.lean (bounded progress where
                         a CPU waits on another: a ranking that no
                         step raises and the awaited CPU's steps
                         lower bounds the awaited steps, and all
                         steps under a scheduler), Pace.lean (the
                         same on the schedules a discipline with a
                         monitor allows: a clock beside the system
                         and a choice it forces, which is what a
                         timer's interrupt is to a program),
                         Actors.lean (Progress.lean and Pace.lean
                         over any transition system: for two
                         programs on one store, where a CPU of one
                         may wait on an agent of the other),
                         Join.lean (two programs on two stores
                         joined at one step that neither takes
                         alone: the joint run, and the sum of the
                         two sides' bounds),
                         Seq.lean (sequential code by its statement:
                         big-step runs with every index in bounds,
                         weakest preconditions and triples, and the
                         theorem that such a run is the flat
                         program's own steps), SeqRegion.lean (such
                         a run inside a lock's section among other
                         CPUs: a closed region reads nothing they
                         write),
                         Run.lean (the same for statements that return
                         early or hold a read-modify-write, as an
                         evaluator: the big step computed, and the
                         theorem that the compiled form does the same
                         wherever it is inlined),
                         Window.lean (a window of plain instructions
                         that only goes forward: a CPU in it leaves
                         within its length of its own steps; how a
                         straight-line masked stretch is bounded),
                         Tactics.lean (the step-theorem machinery)
   arch/
      INVARIANTS.md      the HAL contract every architecture meets
      x86_64/
        INVARIANTS.md    constant bindings and arch-specific facts
        boot/
          boot.S         multiboot entry, long mode, boot page tables
          kernel.ld      link layout; layout.h is its C twin and
                         the kernel half's three windows (image,
                         direct map, kernel virtual area)
          start.c        first C: per-CPU base, consoles, scheduler,
                         timer, bring up the other CPUs, idle; the
                         boot exercises, ring 3's among them
          trampoline.S   where an application processor starts
          user_test.S    the ring-3 program the boot exercise runs
        hal/
          intr.lean      model, proofs and printer for intr.c
          intr.c         generated from intr.lean; do not edit
          intr.h         its prototypes; intr.c includes it
          intr_prims.h   the trusted inline-asm primitives
          *_prims.h      other trusted primitives (port I/O, hlt)
          serial.c       16550 console; its receive interrupt, the
                         first device interrupt: a stub that posts to
                         the pinned serial thread, which drains the
                         FIFO into the terminal
          keyboard.c     the PS/2 keyboard on IRQ 1, the serial's
                         shape: a stub posts to the pinned keyboard
                         thread, which drains the 8042 controller and
                         translates scan codes into the terminal
          ioapic.c       the I/O APIC: a device's line to a CPU's
                         vector, mapped uncached in the area
          vga.c          text-mode console, a console sink
          entry.lean     the interrupt entry as a stack machine's
                         program: the frame at the call of
                         intr_dispatch, and what a delivery resumes
                         (the interrupted context exactly; a landed
                         fault at its landing, registers kept)
          entry.S        generated (entry_gen.lean): interrupt stubs;
                         builds the trap frame; swapgs and the
                         return to ring 3
          gdt.c, idt.c   descriptor tables; the user segments; a TSS
                         per CPU whose IST1 is the double-fault stack
                         and whose rsp0 is the current thread's stack
          trap.c         dispatch; a ring-3 exception kills its
                         thread, a ring-0 one panics with a dump
                         unless at a user-access site
          fpu.lean       the user floating-point state as a machine,
                         the specification: a thread in ring 3 has
                         its own registers on any CPU; why no switch
                         may precede the save
          fpu_entry.lean the entry and return code as a program that
                         loads at every return, and the
                         refinement: every step of it is a step of
                         that machine, across preemption, migration,
                         fork, exec, signals and exit; the order
                         before the fix reaching the bug
          fpu_tso.lean   the same under x86-TSO (model/DRFStart.lean:
                         a CPU's footprint is its registers and the
                         areas of the threads it holds); a parked
                         thread's area is in memory
          fpu_lazy.lean  the lazy restore, a second refinement: the
                         program that skips the load when
                         the CPU's owner word and the thread's mark
                         name each other, every state of it a state
                         of the eager program; fpu_lazy_tso.lean the
                         same under x86-TSO; fpu_lazy_sim.py checks
                         its invariant on executions and runs the bug
                         the mark's clear prevents
          fpu_loop.lean  the lazy program's statements in the
                         scheduler's own
                         program (scheduler/whole3.lean's loop) in
                         place of the stand-in scheduler: the loop's
                         theorems hold beneath them, ccb.current is
                         the running thread, and the specification
                         holds across the real switch; under x86-TSO
                         fpu_loop_tso.lean; fpu_loop_sim.py checks
                         the invariant on executions
          fpu_defer.lean the save deferred to the switch, which is
                         what fpu.c is: nothing saved at an entry
                         from ring 3, the registers live in the CPU
                         that holds the thread, a forced save before
                         the loop's switch and before a read of an
                         area. The loop's program with that save in
                         it simulates the loop's own, so no proved
                         pc moved; fpu_defer_inv.lean, _step.lean
                         and _thm.lean are the invariant (a thread's
                         state is the registers of the CPU that
                         holds it, else its area) and the theorems
                         (in ring 3 a thread has its own registers
                         and the CPU no other's; a read of an area
                         reads the state; a thread not running is
                         saved); fpu_defer_tso.lean the same under
                         x86-TSO; fpu_defer_sim.py checks every
                         clause on executions
          fpu.c          generated (fpu_gen.lean): the forced save
                         (fpu_sync, which schedule calls before
                         ctx_switch), the load at a return unless
                         the CPU holds the thread already, the two
                         writes of an area;
                         fpu.h, fpu_prims.h (FXSAVE64 and FXRSTOR64,
                         the owner word and the mark; trusted),
                         fpu_image.c (the bring-up, an image's bytes,
                         rt_sigreturn's copy; trusted)
          signal.c       the signal frame on a user stack, Linux's
                         layout, and the frame rewrites in and out
          sigframe.lean  where that frame goes: its placement below
                         a stack pointer ring 3 chose and its copy
                         out; no subtraction wraps, the range is
                         below the pointer and inside the user half
          sigframe.c     generated (sigframe_gen.lean);
                         sigframe_prims.h (the sizes, the fill)
          uaccess_fixup.lean the fix-up table's walk: its answer is
                         uaccess.lean's fixup over the table;
                         uaccess_fixup_gen.lean prints
                         uaccess_fixup.c; uaccess_fixup_prims.h
                         (the table's declaration)
          uaccess_wrap.lean the two copy wrappers around the raw
                         sites: the range passed on unchanged, a
                         copy out's retries bounded and asked only
                         after a residue; uaccess_wrap_gen.lean
                         prints uaccess_wrap.c;
                         uaccess_wrap_prims.h (enter, leaves,
                         fault-in: hal/user.c)
          uaccess_retry.lean proof-only: the copy made after a
                         fault-in is one raw copy and whole, over
                         vm/cow_thm.lean's writable_kept
          sigreturn.lean what rt_sigreturn makes of a context the
                         user wrote: refused, or rip in the user
                         half, ring 3's selectors, flags with IF set,
                         IOPL 0 and of the context's only Linux's
                         FIX_EFLAGS, for any frame
          sigreturn.c    generated (sigreturn_gen.lean);
                         sigreturn_prims.h (the reads of the copy,
                         the writes of the frame: trusted)
          user_entry.S   syscall/sysret, the first entry into ring 3
          uaccess.lean   the two raw copies, the fault and the fix-up
                         as a machine: a copy of a checked range
                         never panics, stays in the range, returns
                         the residue, in bounded steps
          uaccess_table.lean the fix-up table complete over the list
                         of sites: every instruction that touches
                         memory through a pointer is listed, a site's
                         landing is its own, nothing else is landed
          uaccess_site.S generated from uaccess.lean by
                         uaccess_gen.lean; do not edit: the copy
                         primitive's two user-access sites and their
                         fix-up table
          user.c         the return to ring 3 (rsp0, the lazy space
                         install), the fix-up's walk, the kill,
                         write's and exit's primitives; user.h,
                         asm_offsets.h
          apic.c         x2APIC: timer, EOI, the IPI vectors
          mmu.c          the kernel page tables and the HAL's TLB
                         primitives (tlb.lean's ack and the fence,
                         and the root load space_switch is made of;
                         the switch itself is emitted since
                         2026-11-16, vm/space_switch.c); trusted;
                         mmu.h, mmu_prims.h
          page.h         the page sizes as three numbers: the base
                         shift, the index bits per level, the leaf
                         levels; FRAME_SIZE is PAGE_SIZE
          ctx.S          context switch; ctxinit.c lays out a new stack
          smp.c          secondary CPU bring-up; INIT/SIPI, per-CPU init
          rtc.c          the CMOS clock read once at boot, on the boot
                         CPU masked before smp_start: the
                         update-in-progress wait bounded by RTC_UIP_MAX
                         and two readings that agree; trusted; rtc.h
                         (time/epoch.lean decodes the bytes)
          rdseed.c       the CPUID tests and RDSEED, else RDRAND, with
                         bounded tries (RDSEED_TRIES, RDRAND_TRIES):
                         getrandom's seed (random/); trusted, with the
                         axiom line that a valid word is unpredictable,
                         a belief about the part and not a fact of the
                         manual; rdseed.h
          *_stub.lean    proof-only, one a stub (timer_stub,
                         resched_stub, serial_stub, keyboard_stub,
                         spurious_stub): the stub as a program with its
                         callees' bodies in it, and that it ends within
                         its own constant (STUB_TICK_MAX, ...) of its
                         own steps, waiting on nobody; stub_post.lean
                         the post and wake three share, stub_line.lean
                         the method (a program with no way back ends
                         within its longest path), stub_max.lean
                         STUB_MAX, the largest, and stubs_bounded. The
                         trusted bodies they stand for are counted by
                         reading
          fpu_masked.lean proof-only: fpu_sync and thread_self in the
                         deferred save's program, each masked stretch
                         bounded alone (model/Window.lean)
          Makefile       proves, emits, compiles, in that order
      aarch64/
      riscv/
   concurrency/          locks, stub-to-thread handoff, LOCKORDER
      corelock.lean      ticket lock: program, mutual-exclusion
                         proof; corelock_gen.lean prints corelock.c
      corelock.c         generated; corelock.h, corelock_prims.h
      adaptive_words.lean  the lock's constants and words and the
                         tests' prologue: what its real bodies, its
                         abstract bodies and its contract are all
                         written with
      adaptive.lean      the PREVIOUS adaptive lock, the one the
                         kernel linked until the lending switch
                         (PEB-1099, 2026-12-04; gatelock2.lean is
                         the kernel's since PEB-1144): a model, emitting
                         nothing. Its word protocol with the
                         turnstile abstracted to a membership word and
                         a count: the invariant and its lemmas
      adaptive_step.lean the step theorem over it, and the theorems:
                         mutual exclusion and no lost wakeups, under SC
                         and x86-TSO (of the previous lock; it
                         printed adaptive.c until the switch)
      adaptive_live.lean the lock's progress as an invariant: a thread
                         asleep on a lock always has a wake on its way
      adaptive_bound.lean the wake's bound: while a wake is owed the
                         CPUs waited on (the holder, the releaser and
                         the chain lock's queue ahead of it, a thread
                         on its way) take at most WAKE_MAX steps, the
                         pop's picks good; an owner word names a
                         holder; the holder's stretch off its CPU
                         is a parameter, the scheduler's to bound.
                         adaptive_sim.py checks the ranking on
                         executions
      adaptive_progress.lean what each lock promises an acquirer: a
                         chain lock's ticket is served in turn; a
                         wanted adaptive lock is taken by someone
                         within ACQ_MAX steps; and no more, a schedule
                         fair to CPUs starving one thread for ever;
                         a reached state with a thread asleep on a
                         held lock (the test blocks)
      adaptive_tso.lean  the two bounds as counts over x86-TSO runs,
                         flushes interleaved: the same numbers
      adaptive_spec.lean the lock to its clients: abstract acquire and
                         release bodies, the lock's own names, and a
                         first client proved over them; imports
                         nothing of the real lock (x-seal-lock)
      adaptive_call.lean THE LEAF, where the abstract bodies and the
                         real ones meet (model/Call.lean): the real
                         bodies' pc maps, the contract
                         (`lockContract`), its one check of the real
                         bodies, and adaptive_spec.lean's counter
                         carried to them by it
      adaptive_present.lean  the second leaf: the previous lock's
                         bodies (the kernel's until the lending
                         switch, PEB-1099) meet
                         what adaptive_contract.lean states (`callee`,
                         `present_behind`, `Caller.frame`,
                         `present_live`), and write no interrupt flag
      adaptive_gate2.lean  THE KERNEL'S LEAF since the hand-off
                         switch (Linear PEB-1144, 2026-12-09):
                         gatelock2's acquire and release, their
                         names made the lock's own, stand behind
                         the contract (`gate2_behind`), write the
                         owner word only where it says, and the
                         counter is carried to them by it.
                         `LendingOwes`'s `taken` and `lent` are
                         owed of them (PEB-1192). `lockContract` is
                         the previous bodies'. Its clients are
                         carried to these bodies (PEB-1099, S4b;
                         again at PEB-1144), each by a file named
                         *_lend.lean beside it, under sequential
                         consistency: proc/mm_lend, mm_calls_lend;
                         files/tmpfs_held_lend, fscontext_lend,
                         fdg_lend, calls_fdg_lend,
                         calls_fdg_inv_lend and fdg_thm_lend;
                         vcount_lend (vcount_c's, by a three-call
                         contract of its own); unmasked_lend;
                         vm/cow_lend, cow_tlb_lend, kva_lend,
                         space_lend; memory_management/page_alloc/
                         frame_lend, slab_alloc/slab_lend;
                         devices/tty/ldisc_lend
      adaptive_contract.pin  the contract's statements as they
                         elaborated, recorded; tools/contractpin.py
                         compares on every make
      adaptive_contract.lean  the contract's two sides as statements:
                         what a caller holds (`Caller`), what the lock
                         gives (`Callee`: the frame; acquire and
                         release each one atomic step; who writes an
                         owner word), exclusion proved once for every
                         client whose declared sections pass a check
                         of its text (`Sections.mutex`), what other
                         bodies owe to stand behind the contract
                         (`Behind`) and what a lending lock owes
                         (`LendingOwes`; of the kernel's bodies
                         owed, PEB-1192), the
                         liveness side by name (`Live`); statements
                         only, nothing of the real lock imported
      adaptive_nest.lean the same exclusion for nested sections, of
                         a real client: the mm's lock held around
                         the space's (proc/mm_calls.lean, read and
                         not edited)
      adaptive_outlive.lean  the specification's lifetime hypothesis
                         by name: a lock's memory is live across
                         every call of it; a client proves it of
                         its own program (the pipe: pipe2_safe.lean)
      adaptive.h         the lock's type, classes and ADAPTIVE_INIT
                         (tools/adaptiveinit.py checks every lock is
                         born by it); the functions are gatelock2.c's
      turnstile.lean     the PREVIOUS turnstile, first in first
                         out, linked until the lending switch: a
                         model since. Per-thread, donated to a
                         contended lock, swapped at the pop, guarded by
                         the chain's sleepq lock: the invariant (a FIFO
                         witness per lock) and its lemmas
      turnstile_step.lean the step theorem over it, and the theorems:
                         the FIFO, ownership and no lost wakeups under
                         SC (it printed turnstile.c until the
                         switch; the kernel's turnstile is by
                         level, in gatelock2.c)
      turnstile_fifo.lean the queue discipline: a blocker joins at
                         the tail, a wake takes the head, a sleeper
                         at position p is taken within p + 1 pops of
                         its lock
      turnstile_tso.lean the same under x86-TSO, by the footprint
                         form of DRF (a chain lock per chain)
      turnstile_wakers.lean the turnstile's share of the wakers'
                         discipline (threads/thread_wakers.lean): the
                         thread a wake pops is asleep in its block, on
                         no FIFO, in no other waker's hand
      lendlock2.lean     the lending lock as one program
                         (adaptive.lean's protocol, turnstile2's
                         queue by level, lend.lean's record and
                         lend_walk2's walk with the count; G8s,
                         G8t), the kernel's lock from 2026-12-04
                         to 2026-12-09; now the pieces gatelock2
                         takes (the chain, the lists, the scan, a
                         level's change, the test's operations).
                         Its own proof family, the first lending
                         listing's (lendlock.lean) and the first
                         gate lock's (gatelock.lean) were deleted at
                         the hand-off switch (git history before it)
      lendlock2_apart.lean  the renaming of a lock's bodies as they
                         enter the adaptive lock's contract: added
                         locals and words `ll_<name>`, the
                         turnstile's own `self` a local of its own
      lendlock_place.lean  a sleeper's place in a queue by level
                         across one step of turnstile2.lean's
                         program (`place_step`), which
                         gatelock2_fifo reads across its view
      gatelock2.lean     THE KERNEL'S ADAPTIVE LOCK since the
                         hand-off switch (PEB-1144): a gate word a
                         thread takes before it may try the owner
                         word, handed by a release to a popped
                         waiter that has lost; every pop made with
                         the gate in hand; 598 instructions.
                         gatelock2_gen.lean prints gatelock2.c, the
                         lock, its turnstile by level and the walk
                         that lends; gatelock2_sim.py runs the
                         listing
      gatelock2_inv.lean, _data, _step, _gate  the first invariant
                         and the gate (mutual exclusion, the chain
                         locks, one gate holder, its holder alone
                         wins the owner word, every pop with the
                         gate); gatelock2_regen.py writes _data
      gatelock2_view.lean, _view_step, _scan, _lists, _flag, _sleep,
      _fifo, _wake       every state seen as turnstile2.lean's; the
                         lists, flag, sleeper, wake order
      gatelock2_hold.lean, _handed, _cand, _order, _cover, _none,
      _count, _busy, _level, _whole  whom a gate names; W1 to W3;
                         whom a record lends to; the cover
      gatelock2_rank.lean, _bound, _progress  ranks, chain locks'
                         bounds, a wanted lock is taken within
                         ACQ_MAX (`acquire_bounded_from`)
      gatelock2_ws.lean  what is owed of a waiter and of the loans
                         (W1 to W5', C1 to C3), as statements
      gatelock2_passed.lean, _bounded, _lost  W4, W5, W5': how often
                         a waiter that has lost is passed, and its
                         wait in awaited steps
      gatelock2_waive.lean, _lends  C1 (`backs_once`: one loan taken
                         back while a thread takes no step; the
                         figure of LEND_BACK_MAX) and C3
                         (`lends_bounded`)
      gatelock2_all.lean imports the family, so a name declared
                         twice fails
      turnstile.h        the turnstile's record, by level;
                         turnstile_prims.h the block and the count
      lend_walk2.lean    the walk under the release that wakes one
                         (CONFIRMED by the owner, 2026-11-12), with
                         the enrolment count (DECIDED, 2026-11-15):
                         `prog`, and `prog0` without the count;
                         lend_walk2_sim.py checks it on executions
      lend_walk2_view.lean a step of `prog` seen as a step of
                         `prog0`, a pause, or the walk's end at the
                         count's comparison
      lend_walk2_inv.lean, lend_walk2_step.lean
                         prog0's invariant, and across a step (this
                         and the five below are of `prog0`)
      lend_walk2_cover.lean the invariant and what a hop leaves lent
                         of every reachable state: lock order, hop
                         bound, a wake finds its thread BLOCKED, a
                         turnstile lends only to the owner, a
                         releaser not yet done, or a thread in
                         transit
      lend_walk2_count.lean the lending counted in that program
      lend_walk2_scan.lean the scan inlined in the block path returns
                         lend.lean's `best`
      lend_walk2_level.lean the level a turnstile lends against its
                         sleepers' levels: at least every sleeper's,
                         but in two windows inside the lock's chain
                         section; a release pops the best sleeper
      lend_walk2_hop.lean with no chain lock held: the thread lent
                         to runs at least as well as every sleeper,
                         and, itself asleep, is queued at least at
                         what it is lent, but for a walker between
                         its lend and its raise
      lend_walk2_epoch.lean the five invariants and those theorems
                         of `prog`, the walk with the count, under
                         SC and x86-TSO
      lend_walk2_lends.lean a lock with sleepers lends, or a
                         releaser of it is clearing, or a holder of
                         its chain is in a window; with it the cover
                         with no chain lock held is whole
                         (cover_whole), under SC and x86-TSO
      lend_walk2_hopn.lean the hop's invariant with a narrower
                         witness (made from lend_walk2_hop.lean's
                         text)
      lend_walk2_warr.lean, lend_walk2_warr_step.lean
                         of `prog0`: a level a thread has in hand
                         is warranted, unless a waive has taken a
                         loan from the thread; a live walker's loan
                         stands
      lend_walk2_exact.lean the other direction, E1: false of the
                         walk as first stated (the walk's waive;
                         lend_walk2_sim.py `waive` is the schedule),
                         proved of every thread no waive has taken
                         a loan from since it enrolled, under SC
                         and x86-TSO
      turnstile2.lean    the turnstile with its queue by priority
                         level: the program only, a checkpoint.
                         Nothing proved or emitted yet
      turnstile2_inv.lean its invariant, stated: the roles by pc, the
                         lists' witness and what may lag behind it,
                         the theorems' statements; no theorem.
                         turnstile2_sim.py checks every clause under
                         its name on executions
      turnstile2_lem.lean under its step theorem, which is owed: the
                         initial state satisfies the invariant, and
                         the chain's mutual exclusion from it
      turnstile2_fr.lean its frame: states that agree on the eleven
                         words and in every CPU's roles satisfy the
                         lists' clauses together (ListsOK.congr,
                         Inv.local)
      turnstile2_step.lean the step theorem, in progress: so far the
                         steps outside the chain section that write
                         no word of the structure
      turnstile2_step2.lean more of it: the steps that cross a
                         window's edge or need a fact about the
                         lists, and Inv.enrolled (a thread whose
                         `on` names a lock, seen from inside that
                         lock's chain section, is on the level its
                         `tpri` says)
      turnstile2_lock.lean the chain lock's own steps (the ticket
                         and the two releases) and the woken
                         thread's store of RUNNING
      lend.lean          the lending record: a lock's inheritor
                         and level, and per thread and level two
                         counts that only grow (lent, given back); a
                         turnstile that lends is counted at every
                         instant, under SC and x86-TSO; lend_gen.lean
                         prints lend.c
      lend_scan.lean     the scan that reads an effective priority
                         off the counts while they move: not a
                         snapshot, and what it is instead.
                         lend_scan_sim.py tried it first
      lend.c             generated; lend.h, lend_prims.h. Called by
                         gatelock2.c, the kernel's lock
      xcall.lean         cross-calls, the first family (proof only;
                         the second reads its theorems back): the
                         per-CPU mailbox and the counted wait; every
                         counted mailbox runs the handler once, the
                         wait returns after the last run, the request
                         is not read after its frame
      xcall_irq.lean     the same program under interrupts: with the
                         push window masked no drain waits on a CPU
                         that cannot move; unmasked, a deadlock
      xcall_tso.lean     the same under x86-TSO: model/Wait.lean
                         applied, the link's store made early; and
                         no store to the request is buffered when
                         its initiator returns
      xcall_tso_irq.lean both at once: the stub on its CPU's own
                         store buffer (model/TSOIrq.lean); the same
                         theorems, with no fact about interrupts
                         draining it; xcall_tso_irq_sim.py runs it
      xcall.c            generated from xcall2.lean (xcall_gen.lean,
                         since row C2's switch); xcall.h,
                         xcall_prims.h; xcall_handlers.c, trusted, is
                         the enumerated handlers; xcall_sim.py checks
                         the invariant and the deadlock on executions
      xcall_flood_sim.py a schedule on which a cross-call never
                         returns: why the wait's poll is to be masked
                         (PLAN.md, row C2)
      xcall2.lean        the second family, emitted: the wait's poll
                         masked; xcall.lean's theorems under their
                         names, by stutter refinement onto its
                         program. xcall2_irq.lean its discipline
                         (held_moves), xcall2_tso.lean and
                         xcall2_tso_irq.lean its x86-TSO forms, and
                         xcall2_bound, _lists, _bound_t, _owe and
                         _call the bound: call_bounded, a call
                         returns within CALL(n) awaited steps
                         xcall2_masked.lean the push window, alone,
                         within XCALL_PUSH_MAX of its own steps
                         (model/Window.lean); with the poll's and the
                         stub's bounds, XCALL_POLL_MAX and
                         XCALL_STUB_MAX, the cross-call's masked
                         stretches (proof-only)
   threads/              the schedulable entity
      thread.lean        state machine; proofs that no two CPUs run
                         one thread; printer for thread.c
      thread_tso.lean    the same under x86-TSO: model/Lag.lean applied
                         (no plain load in the program, so the
                         hypotheses are a decide on its text)
      thread.c           generated; thread.h, thread_prims.h
      thread_life.lean   thread_exit and the reaper's pass around the
                         scheduler loop, and the simulation that
                         brings loop.lean's invariant to it;
                         thread_life_inv.lean, _step.lean the
                         invariant and its step theorem;
                         thread_life_thm.lean the lifetime theorem: a
                         record is recycled only after its thread's
                         final switch-out is published, off every
                         queue, owned by no CPU, once; printer
                         thread_life_gen.lean for thread_life.c;
                         thread_life_sim.py, the invariant on
                         executions; thread_exit_bound.lean, the
                         exit to its call of schedule a straight
                         line (X12d: the push is one exchange and
                         the link's store, in this program and in
                         life2.lean's)
      life2.lean         a thread's making and its end in the
                         scheduler's real program (proof-only):
                         scheduler/whole3.lean's loop with creation
                         from the cache, the first act, the exit, the
                         reaper's pass and a waker that takes what it
                         wakes; rel_reach, the loop's theorems hold
                         beneath it; life2_inv.lean the key of its
                         lifetime invariant, life2_sched.lean the
                         scheduler's facts at its pcs, life2_cache
                         .lean the cache's lock, life2_tok*.lean the
                         token (a worker's one place, of the
                         program's own words) and its step theorem,
                         life2_step*.lean the lifetime invariant's,
                         life2_thm.lean the lifetime theorems with no
                         discipline assumed of the run, life2_queue
                         .lean their run-queue clause; the
                         floating-point invariant of it is owed;
                         all checked on executions by life2_sim.py
      thread_wakers.lean the wakers' discipline (proof-only): a wake
                         token beside that program, enrolled, in one
                         waker's hand or the thread's own, and its
                         invariant; thread_wakers_step.lean the step
                         theorem; thread_wakers_thm.lean the join: the
                         discipline the lifetime theorem assumed, from
                         "a waker names an enrolled thread";
                         thread_wakers_sim.py checks it on executions
      thread_alloc.lean  the thread cache, the program: the units no
                         thread is using on a list under the core
                         lock, thread_alloc (a new unit only for a
                         caller that may block) and thread_free;
                         thread_alloc_list.lean the list as a chain,
                         thread_alloc_inv.lean the invariant and the
                         sections as sequential runs that touch no
                         record in another's hand,
                         thread_alloc_step.lean the step theorem and
                         the theorems (a record is handed out once and
                         is not cached while out, the count is the
                         list, the section bound, creation never
                         blocks where its caller may not);
                         thread_alloc_tso.lean the same under x86-TSO
                         (drf_tso_foot: a record's link is its
                         holder's outside the lock);
                         thread_alloc_cap.lean the cap: the live
                         threads' count, kept under the same lock,
                         is the threads alive and at most the cap
                         the boot fixed (thread_cap), for every
                         cap, under SC and x86-TSO;
                         thread_alloc_gen.lean prints thread_alloc.c;
                         thread_alloc_sim.py checks the invariants on
                         random interleavings, the cap small
      thread_alloc_cap.lean is listed above; what the cap bounds
                         elsewhere is scheduler/whole3_cap.lean and
                         wakebatch_cap.lean (a wake list, a drainer's
                         chain), scheduler/sleepq_cap.lean (a sleep
                         queue; a kick's rounds, KICK_ROUNDS_MAX, are
                         scheduler/sleepq_kick.lean's theorem) and
                         time/callout_cap.lean (a CPU's callout list)
      what the masked stretches are bounded by, INTR_OFF_MAX:
                         arch/x86_64/hal/intr_off_max.lean, the
                         definition and the chain's theorem, over
                         hal/masked_ends.lean (the ends around a pass),
                         time/callout_bound.lean and callout_wait.lean
                         (the callout's sections and its lock's wait)
                         and the stretches' modules it imports. As of
                         2026-11-16 chain_bounded has no hypothesis
                         (the last, exit_losses, went with thread_exit's
                         compare-and-swap loop: its push is an exchange,
                         X12d), and the bound's largest
                         term is the pass, its drain a batch of
                         DRAIN_BATCH (scheduler/wakebatch.lean, the
                         kernel's since X12b); THREADS_MAX is in no
                         term
      threads_max.lean   THREADS_MAX, the compile-time maximum of
                         the cap on live threads (the cap is fixed
                         at boot), and CALLOUTS_MAX; the counting
                         lemma the theorems that cite them share
      thread_alloc.c     generated; thread_alloc_prims.h and
                         thread_alloc_unit.c (a unit made from the
                         slab with its turnstile, stack and frames,
                         and reset; the storage; the boot fill; the
                         reaper's loop), trusted
   scheduler/
      ccb.h, ccb.c       the CPU control block (design 2)
      Guarantees.lean    the index of this directory's INVARIANTS.md
                         Guarantees, in the root Guarantees.lean's form
      loop.lean          the scheduler loop as a program over saved
                         contexts (proof 3c): every CPU and every
                         thread context runs it; proofs that a saved
                         continuation's thread is not RUNNING-owned
                         twice, that current names a RUNNING thread,
                         that preemption is off at the switch and
                         that idle is RUNNING and never queued:
                         the model, the invariant and its lemmas
      loop_tac.lean      the four tactics that close its step cases
      loop_w1..12.lean   the step theorem in twelve windows of pcs,
                         a module each, 58 to 111 s apiece
      loop_step.lean     joins them: the step theorem and those
                         theorems; loop_gen.lean prints loop.c
      loop.c             generated: schedule and sched_finish, the
                         loop as the C; loop_prims.h
      loop_bound.lean    two more facts of the abstract loop, for
                         7b: thread ids and the membership word are
                         bounded; a thread at the abstract enqueue is
                         on no queue
      fifo.lean          the run queues' FIFOs as memory: one lemma
                         per store the queue code makes, the caller's
                         obligations as hypotheses
      whole_defs.lean    what the real program is built with:
                         renaming a statement's locals and words,
                         the wake list's drain and push in the
                         loop's namespace, replacing the bodies of
                         a statement's calls
      whole3.lean        PLAN's 7b, the real program: the loop with
                         runqueue2.lean's pick and enqueue (NOT the
                         kernel's enqueue since G8p's flip, which is
                         runqueue3.lean's: the loop the kernel runs
                         is whole4.lean, below, which refines this
                         one) (lists
                         doubly linked, qof and qlv) and
                         wakebatch.lean's push and drain in its
                         calls; the drain in batches (X12b): a pass
                         takes the remainder the last pass left, or
                         the list, makes at most DRAIN_BATCH of it
                         runnable, keeps the rest and asks for
                         another pass by the reschedule interrupt;
                         whole3_sim.py runs it on random
                         interleavings beside loop.lean's abstract
                         program and checks the relation after
                         every step. (The "3": until 2026-11-16 a
                         second family, whole2*.lean, stood beside
                         it with the whole list drained in one
                         pass, and before 2026-11-12 a first, over a
                         singly linked run queue; whole3_renum.py
                         is the map from the second's pcs, which
                         every module below was ported by)
      whole3_j.lean      the queue invariant over it: FIFOs, the
                         core lock's tickets, each CPU's locals in
                         an enqueue or a pick; kept by every step
                         given callers that enqueue only what is on
                         no queue. Of the heads, tails and forward
                         links; what qprev, qof and qlv say of
                         this program is whole3_d.lean's (jd_reach)
      whole3_jf.lean     whole3_j's invariant and step theorem
                         beside a second source of excuses and
                         lock tickets (a requeue, a second
                         program); whole3_j's is the instance with
                         none
      whole3_rf.lean     whole3_r's relation and step theorem
                         beside that source (rel_stepF): a thread
                         the source has off its list in mid-move
                         keeps its abstract membership word, and is
                         on no FIFO, popped by nobody, on no wake
                         list; whole3_r's is the instance with none
      whole3_df.lean     whole3_d's list facts and step theorem
                         beside a source's excuses (JDF_step)
      whole3_qa.lean     sched_requeue beside the loop as one
                         system: the loop's CPUs and any number
                         of callers of the requeue on one store
                         (Joint, JReach), and its invariant (QI)
      whole3_qp.lean     a step of the loop's program keeps it:
                         what each instruction writes of the list
                         words, and that it leaves standing what
                         a requeue knows
      whole3_qs.lean     a step of a requeue keeps it, each of
                         its fifty-six instructions; no step of
                         loop.lean's program
      whole3_q.lean      whole3_thm's twelve theorems and
                         runqueue2_thm's requeue_moves of every
                         state the joined system reaches
      whole3_ql.lean     whole3_live's bounds of the joined
                         system: an agent's tenure of a queue's
                         lock counted in a CPU's wait, so the
                         constants stand with n + m for n; a step
                         is a CPU's or an agent's (jstep), and who
                         is waited on may be an agent (AwJ)
      whole3_qt.lean     loop_irq3's tick of it: the clock counts
                         the steps of whoever a CPU waits on
      whole3_qv.lean     root_live3's root guarantee of it
                         (of the loop before, with no limit: the
                         discipline has its pick's limit the last
                         level, PEB-726)
      whole3_qf.lean     starvation freedom among peers under
                         requeues: a requeue's step leaves a FIFO
                         as it was, adds at its tail or takes its
                         own thread out (fifo_agent), and
                         root_fair3's bound (peers_bounded)
                         (of the loop before, with no limit: the
                         discipline has its pick's limit the last
                         level, PEB-726)
      whole3_d.lean      what qprev, qof and qlv say of it, in
                         every reachable state (jd_reach): the
                         mirror, a listed thread names its list, a
                         thread that names a list is on it, up to
                         the excuses of dlist.lean as this
                         program's roles; whole3_dw.lean the two
                         facts of every instruction it needs, by
                         evaluation; whole3_d_sim.py checks the
                         clauses after every step
      whole3_w.lean      the wake-list invariant over it: each
                         CPU's list, its remainder and each
                         drainer's chain; kept by every step given
                         callers that push only what is on no list
      whole3_r.lean      the simulation: every state of it is
                         related to a state of loop.lean's program
                         (rel_reach); a wake to another CPU is an
                         arrival there
      whole3_thm.lean    loop.lean's five theorems of it, and
                         that a RUNNABLE worker is on a FIFO or
                         popped, a queued thread RUNNABLE or being
                         inserted, a WAKING worker held by its
                         waker, a list or a drainer, a listed
                         thread WAKING
      whole4.lean        the loop the kernel runs: whole3.lean's
                         with runqueue3.lean's enqueue at its
                         three sites (the level read under the
                         queue's lock), 284 instructions
      whole4_r.lean      it refines whole3.lean's program, for
                         every assignment of the levels not yet
                         computed (refines_all, refines): the
                         safety theorems are read across
      whole4_thm.lean    whole3_thm.lean's statements of it, at
                         its pcs: where a thread is, of the
                         running text
      whole4_bound.lean  the enqueue's section, 34 steps, and its
                         served poll, six
      whole4_tickets.lean its ticket invariant, projected onto
                         whole3's; a tenure by its pcs
      whole4_la.lean     the loop with lenders beside it, one
                         system (PEB-1171): its states and steps,
                         and that a lender stays on the requeue's
                         path; what is not yet proved of the two
      whole4_lt.lean     the queues' locks of that system: the
                         lock's invariant over CPUs and lenders,
                         a lender and a CPU never in one queue's
                         section; a lender's tenure, 69
      whole4_lq.lean     what "the queues are sound of the two
                         together" means, in that system's own
                         terms: STATEMENTS ONLY, nothing proved
      whole4_ln.lean     runqueue3's invariant with its lent layer,
                         as one fact (InvL): what the relation
                         carries
      whole4_ls.lean     the loop's three enqueues and its pick
                         are runqueue3's text, instruction for
                         instruction, and a step in them is the
                         same step on the store
      whole4_li.lean     the idle threads' state words read as
                         BLOCKED are seen by no lender's step and
                         by the loop's at named pcs only; a lender
                         that finds its thread on no queue writes
                         one count and returns; step lemmas
      whole4_lw.lean     a CPU's own words (current, prev, next,
                         idle) are its alone, lenders about, and
                         its locals hold what they hold
      whole4_lr.lean     the relation R to runqueue3's program,
                         written down, with its base case; no
                         step yet shown to keep it
      whole4_lo.lean     three facts of the loop R needs, lenders
                         about: the wake's thread, the queue
                         index below 16, the thread held not 0
      whole4_lp.lean     a typing of thread ids: the checker of
                         one instruction and its soundness
      whole4_ly.lean     what ids the list words hold, lenders
                         about: the typing as an invariant
      whole4_lz.lean     no list word names an idle thread; the
                         context switched to is prepared
      whole4_lv.lean     the store as runqueue3's program sees it:
                         its vocabulary decided of its listing;
                         no step of the loop or a lender can tell
      whole4_lf.lean     R's frame table: the loop's steps at 126
                         pcs keep R, the related state unchanged;
                         the boundary pcs listed, not yet done
      whole4_ll.lean     a lender's step and its next call keep
                         R, by runqueue3's own step theorem
      whole4_lc.lean     the loop's four stretches, body and
                         release, keep R: a seat in step, then
                         its walk on
      whole4_lx.lean     re-seating and moving: runqueue3's
                         invariant reads no local at the first pc
                         of the pick or an enqueue but the
                         enqueue's thread, and tells CPUs apart
                         only as different
      whole4_le.lean     the four stretches' entries keep R:
                         the seat walks to the first pc and
                         takes the loop's locals
      whole4_lb.lean     twelve boundary pcs keep R, the related
                         state as it was
      whole4_lk.lean     the wake's compare-and-swap, the base
                         and the block keep R: a seat makes the
                         same store; a BLOCKED worker is nowhere
      whole4_w.lean      the wake list's words over the running
                         text, an invariant in step form
                         (whole3_w.lean at this program's pcs)
      whole4_lg.lean     which threads the wake lists hold, for
                         R; the push and the drain's take keep R
      whole4_lj.lean     every reachable state of the loop with
                         lenders has a related state with
                         runqueue3's invariant (rel_jreach)
      whole4_lh.lean     QueuesSound of every reachable state of
                         the loop with lenders (queues_sound)
      whole4_lu.lean     no thread in two places beyond the
                         queues, a WAKING or RUNNING one in at
                         least one, a BLOCKED one in none:
                         statements
      whole4_lm.lean     those statements of every reachable
                         state (one_place_all, placed_all)
      whole4_jf.lean     what the pass's ranking reads, of the
                         loop with lenders: bases, saved contexts,
                         the wake links, every ticket held, a
                         lender's rank falling
      whole4_jq.lean     the bounds with lenders: the count, the
                         measure, three statements
      whole4_jg.lean     the ranking's lock lemmas, of any state
                         with those facts
      whole4_jl.lean     a pass and an enqueue bounded with lenders
                         (joint_pass_bounded, joint_work_bounded)
      whole4_jw.lean     a lender's call bounded
                         (lender_call_bounded)
      whole4_jy.lean     a pass ends under a fair schedule with
                         lenders (joint_schedule_fair)
      whole4_jr.lean     the tick with lenders: the discipline and
                         three statements
      whole4_js.lean     the tick brings a CPU to its drain with
                         lenders (joint_enter_bounded,
                         joint_arrival_bounded, joint_enter_fair)
      whole4_jt.lean     root liveness with lenders: the discipline
                         and six statements
      whole4_ju.lean     its ground, read through the relation to
                         runqueue3's program (jqfacts, jscan_reach);
                         joint_pick_best, joint_claimed_running
      whole4_jv.lean     its ranking and bounds
                         (joint_claim_bounded, _from_work, _in_pass,
                         _fair)
      whole4_jx.lean     the reschedule interrupt with lenders: the
                         discipline and five statements
      whole4_jz.lean     their proofs (joint_listed_sent,
                         joint_wake_enter_bounded, _work_bounded,
                         joint_listed_enter_bounded,
                         joint_wake_enter_fair)
      whole4_jn.lean     queued at the level lent, with lenders:
                         the window and three statements
      whole4_jo.lean     their proofs (joint_lent_queued,
                         joint_stale_has_party, joint_lent_on_list)
      whole4_jc.lean     the state word in a wake's hand, on the
                         wake lists, in an enqueue's hand, and an
                         idle thread's: the statements
      whole4_jd.lean     what one step does to a state word and to
                         a hand
      whole4_je.lean     their proofs (stated_all, wake_waking,
                         enq_state, idle_running, slot_running,
                         pop_running)
      whole4_jp.lean     the bound by level, with lenders: the
                         budget and nine statements
      whole4_jk.lean     their proofs (joint_prio_bounded and its
                         eight), and what a step of the joined
                         system does to the lists (jq_step)
      whole4_wait.lean   a served tenure's rank; a ticket is
                         released within 53 n steps of the CPUs
                         served
      whole4_checked.lean one queue operation with the checker,
                         wrapper entry through release:
                         231 + 93 n
      whole4_live.lean   a whole pass, for any build's costs
                         (pass_bounded) and with none
                         (schedule_bounded); one enqueue outside
                         a pass (work_bounded)
      whole4_pass.lean   the whole checked pass of the loop alone:
                         SCHED_MAX of the running text
                         (checked_pass_bounded), 9 616 at four
                         CPUs; what it needs of the locks held the
                         checker asserts
      whole4_fair.lean   the pass's ranking as a Ranked; the
                         drain's and a tenure's bounds; someone is
                         always waited on, so the pass under a
                         scheduler (schedule_fair)
      whole4_prio.lean   a queued thread is popped within
                         PRIO_MAX n TS R A, counting only threads
                         at its level or better (prio_bounded,
                         prio_bounded_top, prio_fair); was joined
                         to the lending lock's `lent` (deleted at
                         the hand-off switch; PEB-1142)
      loop_irq4.lean     the tick brings a CPU of this loop to its
                         drain (enter_bounded); loop_mark4.lean, a
                         marked CPU within one arrival
      whole4_limit.lean  the pick's limit (Linear PEB-726): what a
                         pass may pick at is its running thread's
                         level, or any level for an idle or a
                         blocking thread (limit_is, limit_yields)
      whole4_jm.lean     that limit with lenders beside the loop
                         (PEB-1201): a level lent at some instant
                         of the scan, or the base (joint_limit,
                         joint_limit_base, joint_limit_covers)
      whole4_jh.lean     the kernel's figures with lenders beside
                         the loop (PEB-1165): the checked pass,
                         the enqueue outside a pass and a
                         lender's call, the checker's steps
                         witnessed at a lender's too; 20 264 at
                         four CPUs and four lenders
      root_live4.lean    the root liveness guarantee of this loop,
                         by the level the running thread yields to
                         (claim_bounded, pick_best, pick_within,
                         pick_none)
      loop_ipi4.lean     the reschedule interrupt brings a CPU with
                         a listed thread to its pass
      loop_tso4.lean     this loop under x86-TSO with a switch's
                         save buffered; whole4_live_tso.lean, the
                         pass's bounds on that machine
      whole4_shift.py    the map of this loop's pcs across the
                         limit's fifteen instructions, and the
                         port of a module by it
      whole4_renum.py    the map from whole3's pcs to this
                         program's, and a first draft of a twin
      whole4_sim.py      the two listings side by side, and the
                         pass's ranking with the checker's
                         charges, on executions
      loop_tso3.lean     the same program under x86-TSO:
                         model/Switch.lean applied (the switch with
                         five stores to the CPU's control block
                         pending, loaded back by the resumed
                         thread); the theorems above of the drained
                         view, no switch resuming a thread whose
                         save is in another CPU's buffer, and a
                         thread with its save pending RUNNING in
                         memory, so BLOCKED is published behind the
                         save; loop_tso3_sim.py runs the machine
                         beside the lagging SC state and checks the
                         hypotheses on executions
      whole3_live_tso.lean 7e's bounds on that machine, of the
                         loop before (the kernel's:
                         whole4_live_tso.lean)
                         (model/SwitchRun.lean): the lagging run is
                         an SC run of the CPUs that moved, so the
                         rankings bound it; and a machine that keeps
                         executing and flushing leaves schedule
                         within 2 * Fq * SCHED_MAX events
      whole3_live.lean   PLAN's 7e, its bounds, of the loop before
                         (the kernel's: whole4_live.lean,
                         whole4_fair.lean): a pass through
                         schedule, the drain and a ticket's tenure
                         (53 steps to those behind it, CORE) each
                         take a bounded number of steps of the
                         CPUs waited on (schedule_bounded,
                         drain_bounded, tenure_bounded); under a
                         scheduler, of all steps (schedule_fair).
                         SCHED_MAX and DRAIN_MAX are in DRAIN_BATCH
                         and n, THREADS_MAX in neither
      whole3_pass.lean   how many passes a listed thread waits, of
                         the loop before, with no limit (the
                         discipline has its pick's limit the last
                         level, PEB-726): it
                         leaves the list, the remainder and the
                         drainer's chain only RUNNABLE on a run
                         queue (unlisted_runnable), and while listed
                         its CPU enters at most PASSES_MAX passes
                         (passes_bounded). PASSES_MAX is counted with
                         the program's batch of two, not the
                         kernel's DRAIN_BATCH of sixteen (PLAN.md,
                         X12b, "What is left" (4))
      loop_irq3.lean     what brings a CPU to schedule, of the
                         loop before (the kernel's: loop_irq4.lean):
                         the tick as
                         a discipline on the loop's schedules (a
                         clock per CPU, and the choice that keeps a
                         CPU at its thread's work forced once the
                         slice is up); the CPU is at its drain
                         within the rest of a pass, the slice and
                         one arrival (enter_bounded), and without
                         the discipline never (lax_runs_on);
                         loop_irq3_sim.py checks the ranking, and
                         the root guarantee's, on executions
      root_live3.lean    the root liveness guarantee, of the loop
                         before (the kernel's: root_live4.lean),
                         with no limit on its pick (the discipline
                         has the limit the last level, PEB-726):
                         on those
                         schedules, with an online count of at
                         least 1, a run queue is not left with a
                         thread on it, its CPU claiming none, for
                         more than two passes, the slice and one
                         arrival (claim_bounded; claim_from_work,
                         the slice, the arrival and one pass); the
                         thread claimed is RUNNING and the head of
                         its queue's best level (claimed_running,
                         pick_best)
      root_fair3.lean    starvation freedom among peers, of the
                         loop before, with no limit (PEB-726): a step
                         pops a FIFO's head or leaves it, or adds
                         at its tail (fifo_step); a thread with p
                         ahead of it and nothing outranking its
                         level is taken within p + 2 rounds of the
                         root guarantee (peers_bounded)
      loop_ipi3.lean     the reschedule interrupt (of the loop
                         before, with no limit, PEB-726) as a second
                         discipline: a clock that a push onto a
                         CPU's wake list starts, and the CPU's own
                         call for another pass (wakelist_rearm,
                         when its drain leaves or finds a
                         remainder), and that the exchange at its
                         pass's entry stops; a CPU with a thread on
                         its list or remainder, and not inside its
                         drain, is at its drain within the rest of
                         a pass, the interrupt's delivery and one
                         arrival (listed_enter_bounded)
      sched.c            the trusted glue around the loop: the idle
                         thread (in its CCB), thread creation, the
                         stub wake, the entry points, the tick; sched.h
      sleepq.lean        the sleep queues: one doubly linked list per
                         sleepq lock (class sleepq, the lock a blocker
                         holds across the switch), the wait, wake,
                         requeue (to another channel the move, to the
                         same one a count; the one term the test calls
                         and sleepq_gen.lean prints) and kick, for any
                         number of CPUs; the
                         invariant (each CPU's view: the thread it
                         holds off a list, the words it lets lag, its
                         tickets); sleepq_frame.lean and
                         sleepq_list.lean the steps by the word they
                         write, sleepq_step.lean the closers
                         (sleepq_mkstep.py writes it), sleepq_w1..3.lean
                         the step theorem's windows (sleepq_regen.py),
                         sleepq_inv.lean the theorems (lists_ok,
                         wake_blocked, kick_in_flight, wait_reason,
                         lock_excl), sleepq_tso.lean the same under
                         x86-TSO (model/Lag.lean: the requeue's loop
                         loads its lists with channel stores
                         pending), sleepq_wakers.lean the sleep
                         queues' share of the wakers' discipline
                         (threads/thread_wakers.lean): the thread a
                         wake or kick holds is asleep in its wait, on
                         no list, in no other waker's hand;
                         sleepq_same.lean the same-channel count on a
                         chain that does not change (count_same);
                         sleepq_count.lean the count in the
                         concurrent program: the chain is stable
                         under the held lock, and what is added to
                         the answer is the matching threads on the
                         locked list, capped (count_moved);
                         sleepq_gen.lean prints sleepq.c;
                         sleepq_sim.py checks the invariant on random
                         interleavings; sleepq_renum.py the family's
                         renumbering when the count joined the program
      sleepq.c           generated; sleepq.h (the hash and the wait
                         wrappers, trusted), sleepq_prims.h (the
                         storage, the block, the callout's kick)
      sleepq_checked.lean  the futex word's one sample
                         (sleepq_sample) and CMP_REQUEUE's check
                         (PEB-1207): a failed compare skips every
                         wake and move, and the rest is requeue's
                         own program
      sleepq_kick.lean   proof-only: kick_rounds, a kick goes round at
                         most KICK_ROUNDS_MAX times from its
                         compare-and-swap to the first clearing of its
                         thread's mark, under SC, by the ranking in
                         INVARIANTS.md; the timeout's corollary under a
                         named hypothesis (CancelSync, which
                         time/callout_thm.lean's cancel_sync gives by
                         reading; the two programs are not joined);
                         sleepq_kick_sim.py checks the ranking
      wakebatch.lean, runqueue3.lean  proved; emit wakelist.c,
                         runqueue3.c
      wakebatch.lean     per-CPU wake list (X12b): exchange push, the
                         drain in batches of DRAIN_BATCH, the rest
                         kept as the CPU's remainder and another
                         pass asked for (wakelist_rearm); proofs
                         that a thread is on at most one list,
                         remainder or chain and every push is
                         drained once; wakebatch_gen.lean prints
                         wakelist.c
      wakebatch_tso.lean the same under x86-TSO: model/Wait.lean
                         applied, the stable words the written links
                         of a drainer's private chain, the stale
                         value PENDING
      wakebatch_irq.lean the same program under interrupts: a stub
                         never drains, and a drainer waits on a
                         linker that can step or on one bounded stub
      wakebatch_tso_irq.lean both at once: the stub on its CPU's own
                         store buffer (model/TSOIrq.lean), where it
                         returns with its link's store pending
      wakebatch_cap.lean THREADS_MAX bounds a list and a chain
      wakelist.lean      the whole-list drain's program and proofs,
                         kept for its push, which wakebatch.lean's is
                         instruction for instruction, and because
                         whole_defs.lean builds the loop's calls
                         from it; no C is printed from it
      wakelist.c         generated (wakebatch_gen.lean); wakelist.h
                         (DRAIN_BATCH), wakelist_prims.h
                         (wakelist_rearm)
      runqueue.h, runqueue_prims.h  the run queue's interface;
                         its C is runqueue3.c's alone
      runqueue2.lean     per-CPU lists per priority under the core
                         lock, inlined by `call`: the levels doubly
                         linked (qprev), membership words (qof, qlv),
                         insert, take, remove, sched_enqueue,
                         sched_pick and sched_requeue; the program,
                         with runqueue2_sim.py; no C is printed
                         from it since the pick limited by level
                         (PEB-726: the pop and the pick the kernel
                         calls are runqueue3.c's); the loop before
                         (whole3.lean) has its requeue beside it
      runqueue2_inv.lean its invariant; _lem, _fr, _q.lean the frame
                         lemmas; _loc, _lock, _w, _st, _qs.lean a
                         theorem a pc; runqueue2_thm.lean inv_reach,
                         separation, RUNNABLE = on a list, popped or
                         being moved, best-first pop, the claim, and
                         the requeue's; runqueue2_bound.lean the
                         section bound; runqueue2_h.lean the requeue's
                         unlocked first read as a read of any value;
                         runqueue2_tso.lean the theorems under
                         x86-TSO, of the program's own TSO runs;
                         runqueue2_zero.lean a requeue that returns
                         0 wrote nothing but its lock's two words;
                         dlist.lean the list facts over a store
                         alone, the excuses as predicates, a lemma
                         a kind of store (for a second program
                         that runs the same bodies)
   proc/                 clone, thread groups, exec and binfmts.
                         INVARIANTS.md: references counted, the
                         parentage tree, a record outlives its
                         wakes, exec atomic
      proc.c             groups, clone (threads, fork copy-on-write,
                         vfork), exit and exit_group, wait4, kill, the
                         wait channel on a sleep-queue lock, a
                         group's record freed at its last reference,
                         init
      mm.lean            the mm: a space, the one lock its memory
                         calls run under and the user half's
                         bookkeeping, counted; shared by CLONE_VM
                         (two groups on a space have one), copied
                         by fork, fresh at exec (m6). The count's
                         four functions, mm_new, mm_fork, mm_get
                         and mm_put, with the callers' events
                         around them as the test (p7): emitted as
                         mm.c by mm_gen.lean; mm.h the record
      mm_inv.lean        its invariant: every shared word an
                         equation over sums of what each CPU has of
                         it (a reference held or filling, a window
                         of allocation, teardown or free, a space
                         in hand, a thread counted, a thread past
                         its exec's mark)
      mm_step.lean       the step lemma (a sum moves by what the
                         stepping CPU held and holds) and the
                         tactics; mm_w1.lean to mm_w4.lean the 201
                         instructions, a theorem each
      mm_thm.lean        the theorems: the count is its holders;
                         freed once, at zero, the space put once;
                         a group's mm and its space live; no CPU
                         inside a call of the lock of a freed mm
                         (lock_outlives); one thread of a group
                         past its exec's mark (one_exec); x86-TSO,
                         the program having no plain store.
                         mm_c.lean: the
                         lifetime at the lock's real bodies
      mm_alloc.c,        the record's storage and the copy of the
      mm_prims.h         bookkeeping: trusted
      mm_ref_sim.py      the program's listing and the invariant's
                         clauses, read from the Lean text, on
                         executions; fourteen mutants
      mm_calls.lean      the memory calls' discipline as a program,
                         proof only, an entry none, untouched or
                         mapped: with one mm lock a space no call
                         reaches space_protect's, the unmap's or
                         space_map_zero's panic, and none runs the
                         emitted two on an untouched entry, for any
                         number of CPUs; mm_calls_c.lean the same
                         with the lock's real bodies;
                         mm_calls_two.lean a lock a group, both
                         reached (the kernel before m6)
      mremap.lean        mremap(2)'s decisions (PEB-1209): the
                         arguments' check (mremap_validate), the
                         plan (no-op, shrink, grow in place, move,
                         move to a fixed address, or the errno),
                         the moved mapping's file offset and
                         whether it inherits the source's
                         reverse-map sweep; mremap_gen.lean prints
                         mremap.c (mremap.h); sys_mremap around
                         them is trusted C in sys.c;
                         mremap_sim.py the call on executions, seven
                         mutants
      pager_model.lean   file-backed memory's contract (V2.g1,
                         doc/pager-design.md), proof only: an mm's
                         mapping records as an ordered table
                         (lookup, split, protect, splice, the
                         references they hold), and a fault that
                         drops the lock, asks for bytes and
                         rechecks before it installs
      rmap_model.lean    shared file pages' contract (V2.g4's
                         design, doc/shared-pager-design.md), proof
                         only: a truncate's sweep of an object's
                         reverse links against fork, fault and
                         exit, a weak mm link that revives none,
                         and shared futex keys
      rmap.lean          the reverse links' decisions, emitted into
                         mm.c (rmap_current, rmap_pending,
                         rmap_start, rmap_join; PEB-1207), and
                         what rmap_model gives of publication, the
                         sweep's retirement, a split's inherited
                         visit and the walker's weak reference
      futex.lean         a futex key's two words (futex_domain,
                         futex_offset, emitted into mm.c): the
                         space and address, or a shared file's
                         object and byte offset; two mappings of
                         one byte give one key
      vma.lean           the mapping list's cursor (vma_classify,
                         emitted into mm.c): before, at the start
                         of, inside or past a record; the sorted
                         walk finds what the model's lookup finds
      pager.lean         the fault's last decision (pager_decide,
                         emitted into mm.c): retry, install or
                         SIGBUS, as the model's result; the walk
                         and the fault around them are proc/sys.c,
                         trusted
      proc_table.lean    the table of groups: every live and zombie
                         group on one list, the pids and thread ids
                         from one counter, the lookup, each called
                         under proc_lock; proc_table_inv.lean the
                         invariant and the four sections as
                         sequential runs, proc_table_step.lean the
                         step theorem and the theorems (pids unique,
                         the lookup right, an id handed out once, a
                         record freed once and off the table),
                         proc_table_tso.lean the same under x86-TSO,
                         proc_table_run.lean the four bodies as
                         statements (model/Run.lean), for programs
                         that inline them;
                         proc_table_gen.lean prints proc_table.c;
                         proc_table_sim.py checks the invariant on
                         executions
      proc_table.c       generated; proc_table.h, proc_table_prims.h
                         (the storage's names, the bad path)
      proc_tree.lean     the parentage tree and a group's thread
                         count over that table (proof-only so far):
                         enter, a thread in and out, the last
                         thread's exit with its reparenting, the
                         reap; proc_tree_sim.py checks the
                         invariant the proofs are to be of
      proc_tree_run.lean the tree's bodies as statements
                         (model/Run.lean): one unlink proved for the
                         table's list, a parent's children and a
                         group's threads; the straight-line bodies
      exec.c             the thread's exec buffer the dispatcher's
                         sites fill, the image's file, the loader's
                         and the stack's primitives, the switch to
                         the new image; elf.h
      exec_load.lean     the ELF loader's walk of an image a user
                         supplies, each segment asked for as a
                         private file mapping and its zero pages
                         (demand exec, PEB-1206): for every image no
                         arithmetic wraps, every header read is
                         inside the file and its buffer, every
                         request names its segment's pages between
                         EXEC_MIN_ADDR and the stack, its file
                         offset and where its tail is clipped,
                         under SC and x86-TSO;
                         exec_load_gen.lean prints
                         exec_load.c; exec_load_sim.py fuzzes the
                         invariant with hostile headers
      exec_load.c        generated; exec_load_prims.h (the header's
                         fields, the reads, the segment's request:
                         trusted)
      exec_stack.lean    the initial stack's layout: counts and
                         string sizes checked before any copy, every
                         write inside the stack's mapping, the vectors
                         below the strings, rsp aligned, under SC and
                         x86-TSO; exec_stack_gen.lean prints
                         exec_stack.c; exec_stack_sim.py fuzzes it
      exec_stack.c       generated; exec_stack_prims.h (the copies
                         into the stack's frames: trusted)
      sigkill_thm.lean   conditional fatal wait and group exit bounds
      sigmask.lean       every write of a thread's signal mask: no
                         value written has SIGKILL's bit or SIGSTOP's,
                         whatever is asked; sigmask_gen.lean prints
                         sigmask.c; sigmask_sim.py compares the
                         remainders with the bitwise operators
      sigmask.c          generated; sigmask_prims.h (the mask's word,
                         the kept mask: trusted)
      sigtake.lean       the taking of a pending signal and
                         rt_sigaction's change, as a program over
                         proc_lock's specification; sigtake_sim.py
                         runs it
      sigtake_step.lean  its invariant: the signal taken is pending
                         and not blocked, the lowest, the thread's
                         own first; none is passed over; every write
                         by the lock's one holder; no handler and no
                         action for SIGKILL or SIGSTOP
      sigtake.c          generated (sigtake_gen.lean);
                         sigtake_prims.h (a set's one bit, the
                         sender, the action: trusted)
      exitmark.lean      the exit's released mark and wait4's test
                         of it: a group marked has its mm,
                         descriptors and filesystem context put, and
                         a group collected is marked;
                         exitmark_gen.lean prints exitmark.c;
                         exitmark_sim.py runs it, with two mutants
      exitmark.c         generated; exitmark_prims.h (the mark's
                         word, the state's read: trusted)
      signal.c           signal delivery: the pending set, the
                         dispositions' effect, handlers on the HAL's
                         frame, rt_sigreturn, sigaltstack
      sys.c              the calls a static musl program makes before
                         main: the heap and mmap area, the TLS base,
                         signal dispositions and masks (stored), the
                         clock, a sleep, limits, uname, the ids
   syscall/              dispatch, argument checking, Linux ABI target
                         (ABI.md: the Linux version and each call).
                         INVARIANTS.md: every user pointer checked
                         before use
      dispatch.lean      the dispatcher (the calls syscall/ABI.md
                         lists, ENOSYS otherwise), and the proof that
                         each of the calls touching user memory is
                         reached only with a bounded range inside the
                         user half (items 10 to 12); dispatch_gen.lean
                         prints dispatch.c; regen_proof.py
                         regenerates the proof's mechanical parts
      dispatch_copy.lean the same sites carried through the copy
                         (proof-only): a row per site with its
                         direction and range; at each, any copy
                         inside the range stays in it on the HAL's
                         machine (arch/x86_64/hal/uaccess.lean), and
                         so do the file layer's chunks (files/rw.lean)
      dispatch.c         generated; syscall.h (numbers, SYS_WRITE_MAX,
                         ERR), dispatch_prims.h (the trusted copy and
                         exit, implemented in arch/x86_64/hal/user.c)
      ucopy.lean         the bodies between a primitive's call and
                         the HAL's copy (the scratch, word, chunk,
                         random, string and image copies): each asks
                         only for a copy inside the range its
                         arguments name, no longer than its kernel
                         buffer; ucopy_gen.lean prints ucopy.c
      ucopy_sites.lean   the join (proof-only): a dispatcher's site,
                         its body's copy and the HAL's machine, from
                         the check to the REP MOVSB; the signal
                         frame's copy likewise
      ucopy.c            generated; ucopy_prims.h (the kernel buffers)
   user/                 the user programs: static Linux x86-64 ELF
                         executables (init.c, hello.c with crt0.S and
                         sys.h) built by user/Makefile and carried by
                         the initramfs (initramfs.manifest, the
                         archive both kernels boot); t_abi.c,
                         t_musl.c, t_thread.c, t_file.c, t_statx.c,
                         t_copyrange.c (file ranges and clone3),
                         t_prctl.c (task names and process flags),
                         t_pty.c (Unix98 pairs and devpts),
                         t_cred.c (credentials and file access),
                         t_tty.c, t_job.c, t_poll.c, t_fault.c,
                         t_cow.c, t_exec.c, t_sigret.c, t_itimer.c
                         and t_region.c (hosted C against musl;
                         t_fault hands each kind of user copy a
                         bad pointer, t_cow forks and
                         writes on both sides, t_exec execs the
                         hostile images tools/mkhostile.py makes of
                         hello.elf, t_sigret hands rt_sigreturn
                         hostile contexts, t_itimer checks SIGALRM
                         and interrupted reads, t_region makes four
                         hundred processes and has them exit, which
                         emptied the region allocator's record pool
                         when it was 256) are
                         the differential harness's
                         programs (test/diff); t_tty and t_job read
                         what the harness feeds the serial port
                         (NAME.stdin);
                         since 2026-11-15 also t_mmap, t_bss, t_bssexec,
                         t_eventfd, t_epoll and t_random in test/diff;
                         since 2026-11-16 t_range too (m3: the range
                         calls over addresses never mapped) and
                         t_storm (X12d: many threads exiting at once,
                         every one reaped, the frames back);
                         and t_anon (m5: anonymous memory takes a
                         frame at its first write; t_anonmem is its
                         measurement on this kernel, not in the gate;
                         t_touch, m5b's count in the boot test: no
                         first touch makes a cross-call);
                         and t_dontneed (m5c: MADV_DONTNEED while
                         another thread uses the pages) and t_fixed
                         (m5b: MAP_FIXED likewise) and t_trim (m3b:
                         an emptied page table goes back; 1 GB
                         unmapped, a sparse walk, an unmapper
                         against touchers); t_tmpfs
                         (w2b: the tmpfs at /tmp, create, write,
                         holes, O_TRUNC, O_APPEND, unlink, listing,
                         against the reference kernel's tmpfs);
                         t_tmpstress the boot test's judge of the
                         tmpfs under four threads (links among them
                         since w2f), run as init;
                         t_exitwait (PEB-1155: a wait collects a
                         child only after its exit has let go of
                         its memory, descriptors and directory,
                         against the reference kernel's);
                         t_orphanwait (PEB-1156: a zombie handed to
                         init wakes its wait and sends it SIGCHLD);
                         t_clonetid (clone's tid word has the new
                         thread's id before the thread runs, and
                         the maker finds the thread by that id at
                         once);
                         t_tmpmount (w2g: mount(2) of "tmpfs", its
                         options, statfs's counts, ENOSPC by pages
                         and by nodes, umount2, against the
                         reference kernel's); t_tmplink (w2f: link,
                         linkat, symlink and symlinkat on the tmpfs,
                         their refusals, O_CREAT through a dangling
                         link, nr_inodes' charge of a hard link,
                         against the reference kernel's tmpfs);
                         t_getcwd (x-getcwd-vnode-path: getcwd's
                         path and length at /, in the image, on
                         and under three tmpfs mounts and across
                         them, ERANGE at each, a removed cwd,
                         size 0 and a bad buffer);
                         t_vmshare (m6: two groups on one space,
                         clone with CLONE_VM and without
                         CLONE_THREAD: one protecting what the
                         other unmaps, both unmapping, one break,
                         one mmap area);
                         t_execrace (x-exec-two-threads: threads
                         of one group in execve at once, against
                         each other, an exit_group, a thread
                         making threads and a failing execve: one
                         image, the pid kept and the thread's id
                         the pid, the others gone unreturned);
                         t_udp (n2c: UDP on the
                         loopback, bind, sendto, recvfrom, connect,
                         sendmsg and recvmsg with msg_name, the
                         names, the options and every refusal, the
                         reference kernel's against netd's, which it
                         starts on this kernel with no frame device);
                         t_spread_c (sp2: four spinning threads, and
                         four forked processes, on four CPUs at once
                         soon after they are made, in one making of
                         five);
                         t_resolv the netd judge's (test/netd: musl's
                         getaddrinfo and a page by name);
                         t_grow (c26's, its select lines differing until
                         the switch) in the image and not in its list;
                         t_link test/link's;
                         t_requeue the requeue stress (G8p: futex
                         requeues, timed waits and wakes from every
                         CPU, under the lock-order check's depth
                         assertion), in the image and not in the
                         gate's list;
                         t_blkdev.c checks disk persistence across
                         two boots with one raw image and tests
                         4 KiB sectors without FLUSH.
                         t_blkdev_diff.c compares /dev/vda against
                         Linux with writable and read-only disks
                         (t_blkdev_diff and t_blkro).
                         t_net the boot test's judge of /dev/net0, run
                         as init; t_cap the boot test's judge of the
                         cap on threads, run as init with a small
                         cap (threads=N: PLAN.md, t2);
                         bin/busybox is the shell and its applets
                         (tools/busybox-build.sh), sh.stdin the
                         scripted session the harness types at it,
                         sh.session and jobs.session the scripts it
                         runs and sh.ready the prompt it waits for;
                         user/t_sigkill.c kills and collects a child
                         in blocking calls, including calls to silent
                         FUSE and netsock daemons (PEB-1230, see the
                         wait catalog in INVARIANTS.md).
                         frame_words.h is the rule for a judge that
                         compares two readings of the kernel's frame
                         count: a stretch in which the kernel made a
                         thread unit is measured again (PEB-1219)
      go/                the Go probes (hello, timers, netstack, nebsvc,
                         cpuid) and survey.sh, which builds and traces
                         them (go1.27.4, static); not in the gate (n1f,
                         in progress as of 2026-11-16). On this kernel
                         hello and timers run to their ends; netstack's
                         gVisor stack on /dev/net0 answers a ping and
                         carries a TCP line each way (one iovec a
                         writev). Go executables fault in from private
                         image mappings (PEB-1206)
   time/                 tick, callouts, clocks; arch-independent half
                         of the timer interrupt
      tick.c             the tick stub: count, scheduler tick, post
      handoff.lean       the stub-to-thread handoff (proof 4): the
                         thread is never blocked with a post
                         pending; emits handoff.c
      callout_glue.c     the callouts' trusted share: the stub's
                         unlocked question, the pinned timer thread
                         per CPU, sleep_ticks
      callout.lean       the callouts as a program, the core lock
                         inlined; emits callout.c (callout_gen.lean):
                         callout_set, callout_cancel and the timer
                         thread's pass. Since X12c a CPU's list is
                         doubly linked and in no order, set and cancel
                         touch no other callout, and only the pass
                         walks, at most CALLOUT_BATCH callouts a masked
                         section from a cursor a cancel moves on; the
                         stub reads a hint word, never high for a listed
                         callout (hint_low); callout_inv.lean its
                         invariant,
                         callout_loc, _st, _ls, _rmw.lean the step
                         at each of its 172 instructions (callout_step
                         and callout_mem.lean the tools,
                         callout_list.lean the list's stores),
                         callout_thm.lean the theorems: a function
                         runs only past its deadline on a callout
                         disarmed and off every list, outside the
                         list's lock (X12a), cancel is synchronous
                         (it waits out a running function), the
                         set's panic is dead;
                         callout_tso.lean the same under x86-TSO
                         (model/Lag.lean); callout_sim.py checks the
                         invariant on executions
                         callout_bound.lean the sections' bounds (set
                         and cancel constant, CALLOUT_SECTION_MAX in
                         CALLOUT_BATCH, not CALLOUTS_MAX),
                         callout_wait.lean the lock's wait
                         (lock_wait_bounded, CALLOUT_WAIT_MAX),
                         callout_wait_c.lean the same with the
                         lock-order checker's record and drop
                         charged (lock_wait_charged). That a
                         pass ends, and a due callout runs within two
                         passes, are the simulator's: their theorems are
                         in progress as of 2026-11-16 (t1)
      epoch.lean         the wall clock's epoch: the CMOS clock's seven
                         bytes (hal/rtc.c reads them, trusted) to
                         seconds since 1970, proved by model/Seq.lean's
                         triples to end, write no memory and be POSIX's
                         seconds of every in-range date of 2000 to 2099
                         (epoch_calendar); epoch_gen.lean prints epoch.c
                         (epoch_seconds); CLOCK_REALTIME is the epoch
                         plus the boot CPU's ticks
   random/               getrandom's generator. INVARIANTS.md
      wlang.lean         a language of 32-bit words with +, ^ and
                         rotations, which model/Lang.lean lacks;
                         random_gen.lean prints random.c from it
      chacha.lean        RFC 8439's block function as the RFC writes it,
                         its vectors checked by evaluation, and the
                         program: the block is the specification's for
                         every memory (blockBody_spec)
      drbg.lean          ChaCha20 under fast key erasure: a take under
                         random_lock hands out the key in force and
                         replaces it with block 0's words, the blocks
                         outside the lock, a reseed xors eight seed
                         words in; no output block is a key's block, the
                         section within RANDOM_SECTION_MAX. Not proved:
                         unpredictability (the RDSEED axiom line), the
                         composition under the lock as one theorem
      random.c           generated; random_glue.c (the seed at boot from
                         hal/rdseed.c, else the time stamp counter with
                         a warning; the request, the copy out, the
                         reseed; the RFC check at boot) and random.h
                         trusted
   memory_management/    INVARIANTS.md: one owner per frame, freed once,
                         no slab object handed out twice
      boot_alloc.lean    the boot allocator: the usable regions of the
                         boot loader's map, a bump over the region the
                         image ends in, and the hand-over of every
                         other usable page to the frame allocator;
                         boot_alloc_inv.lean proves, for any map at
                         all, that the regions are apart, that no page
                         is freed twice and none of the image, the
                         module or a boot allocation;
                         boot_alloc_gen.lean emits boot_alloc.c;
                         boot_alloc_sim.py checks the invariant on
                         executions; boot_map.c (reading the multiboot
                         structures, the storage) and
                         boot_alloc_prims.h are trusted
      poison.h           poison=1 checks freed pages and slab objects
      page_alloc/
         frame.lean      the page frame allocator: a free list under the
                         adaptive lock, proved against the lock's
                         specification; frame_gen.lean prints frame.c
         frame_c.lean    the same carried to the lock's real bodies
                         by its contract (model/Call.lean): `progC`,
                         `sim_ok`, frames, one_owner, freed_once
         frame_call.lean its mutual exclusion as a corollary of the
                         lock's (adaptive_contract.lean), frame.lean's
                         own proof of it left standing
         frame_tso.lean  the same under x86-TSO: drf_tso_foot applied
                         to the program with the lock's real bodies,
                         the footprint every word under the lock but
                         an unborn thread's frame's owner
         frame.c         generated; frame.h, frame_prims.h,
                         frame_table.c
         share.lean      a frame's share count, for the mappings
                         copy-on-write makes of one frame: two words
                         that only grow, moved by atomic adds; the
                         count is the references held, no frame is
                         freed while one is, the last drop frees it,
                         and a sole holder knows it; under SC and
                         x86-TSO (no plain store); share_gen.lean
                         prints share.c; share_sim.py checks the
                         invariant on random interleavings
         share.c         generated
      slab_alloc/
         slab.lean       the slab, the program: kmalloc and kfree,
                         power-of-two size classes carved from frames,
                         a list of free objects per frame through
                         their first words and a list of frames with
                         a free object per class, the per-frame words
                         in a table of the slab's own; kfree checks
                         its pointer (the frame the slab's, an
                         object's start, not already free) and gives
                         an empty frame back; under the adaptive
                         lock's specification, the frame allocator a
                         one-step claim and a one-step return;
                         slab_list.lean the lists as chains of
                         slots in frames, slab_inv.lean the
                         invariant and the bodies of the sections as
                         sequential runs that touch no object in
                         another's hand, slab_step.lean the step
                         theorem under the callers' discipline,
                         slab_thm.lean the theorems (no two objects
                         in hands overlap, a pointer not the
                         caller's own reaches the bad path with
                         nothing written, a frame goes back with no
                         object of it in a hand, the section bound)
                         read off the program with the real lock;
                         slab_tso.lean the same under x86-TSO
                         (model/DRFStep.lean: the lists under the
                         lock, a held object's first word its
                         holder's); slab_gen.lean prints slab.c;
                         slab_sim.py checks the invariant on random
                         interleavings
         slab.c          generated; slab.h (kmalloc and kfree, the
                         casts), slab_prims.h (a frame and its
                         address, its entry in the slab's table, the
                         bad path) and slab_table.c (the storage, the
                         table's allocation at boot), trusted
   vm/                   virtual memory. INVARIANTS.md: the generalized
                         TLB, the CPU set, the shootdown protocol, the
                         kernel virtual area
      tlb.lean           the TLB machine and the shootdown protocol,
                         theory first (item 9): a page an unmap frees
                         is in no TLB and no table, and so is every
                         page of a destroyed space, with no flush;
                         the specification kva.lean's and space.lean's
                         steps are matched against
      tlb_untouched.lean an entry never found present is in no CPU's
                         cache: an empty entry of a user half with no
                         operation in flight is at no path of any CPU
                         that has the space loaded, so the store that
                         gives an untouched page its frame is the
                         machine's map and owes no shootdown (m5b);
                         proof-only, no step added to the machine
      kva.lean           map and the batched unmap on the kernel
                         virtual area under the adaptive lock's
                         specification; every program step a step of
                         the TLB machine, so every frame of the chain
                         kva_unmap_run returns is in no TLB and no
                         table; kva_gen.lean prints kva.c;
                         kva_c.lean the same carried to the lock's
                         real bodies by its contract
      kva_tso.lean       the same under x86-TSO: drf_tso applied to the
                         concrete program
      kva_walk_tso.lean  the page walker as a participant: the
                         hardware filling from memory with the store
                         buffers as they are, against the lagging SC
                         state (model/Switch.lean); the frames a run
                         returns in no TLB and no table of memory
                         itself
      space_walk_tso.lean the same for the space program: its three
                         clean theorems with the walker reading
                         memory
      kva.c              generated; kva.h, kva_prims.h (the entry
                         encodings, trusted), kva_table.c (the lock and
                         the in-flight record)
      kva_region.lean    the area's region allocator, the program:
                         runs of pages from a sorted extent list
                         under the core lock, inlined by `call`;
                         kva_region_list.lean the lists as chains and
                         as intervals, kva_region_inv.lean the
                         invariant and the three sections as
                         sequential runs, kva_region_step.lean the
                         step theorem and the theorems (no two
                         outstanding runs overlap, the free extents
                         stay merged, a freed run is free, the
                         section bound), kva_region_tso.lean the same
                         under x86-TSO (drf_tso),
                         kva_region_count.lean the free-page count
                         as the free extents' sum, on the C's runs,
                         kva_region_count_tso.lean the same under
                         x86-TSO (a TSO run of the C drains to a
                         run of the C), kva_region_pool.lean the
                         record pool never found empty while at
                         most KVA_EXTENTS runs are out (the free
                         extents and the held runs cover the area,
                         so the extents are at most the runs and
                         one);
                         kva_region_gen.lean prints kva_region.c;
                         kva_region_sim.py checks the invariant on
                         random interleavings
      kva_region.c       generated; kva_region.h, kva_region_prims.h
                         (the record, the bad paths) and
                         kva_region_table.c (the storage, the start),
                         trusted
      slot_arena.lean    the slot arena: a fixed stretch of the area cut
                         into equal slots, the free ones on a list
                         through an index array under the core lock; a
                         slot out at most once, every free of a slot
                         that is out, the section within SLOTARENA_MAX
                         whatever the count, two holders' stretches
                         apart, under SC and x86-TSO (_inv, _step,
                         _tso); slot_arena_gen.lean prints slot_arena.c;
                         slot_arena_sim.py; slot_arena_table.c (the
                         instances, the fill) and slot_arena_prims.h
                         trusted. The stacks and the descriptor tables
                         take its slots, so the region allocator holds a
                         few runs (KVA_EXTENTS 11)
      kstack.c           kernel stacks, cached; a new one a slot of the
                         stacks' arena, its pages mapped from arbitrary
                         frames with an unmapped guard page below;
                         trusted; kstack.h
      space_evict.lean   proof-only, of a model of the protocol and not
                         of the C (v7b): the switch's four instructions,
                         the eviction's read of the mask, a member's
                         handler; with the switch masked, once
                         space_evict(S) returns no CPU is in S's mask or
                         has S loaded (evicted), and unmasked the
                         panic's schedule and a write after the free
                         (unmasked_refuted, unmasked_owes). The
                         protocol's short statement; the kernel's
                         text is space_switch.lean's
      space_switch.lean  the switch, the eviction's handler, the
                         eviction and the last put as programs, an
                         instruction a step, each CPU a thread level
                         and a stub (PLAN.md, v7c and v7c2), emitted
                         as space_switch.c (space_switch_gen.lean
                         prints it; space_switch_prims.h, trusted,
                         has the primitives).
                         space_switch_inv.lean has the
                         interrupt discipline and the invariant,
                         space_switch_mem.lean the frames and the
                         eighteen stores, space_switch_step.lean the
                         step theorem, space_switch_thm.lean what
                         follows: evicted (when the eviction returns
                         no CPU is in the mask, has the root or the
                         record, or is in a switch to or from the
                         space), mask_empty, check_dead;
                         space_switch_masked.lean bounds the masked
                         stretch (SPACE_SWITCH_MAX) and the handler
                         (SPACE_LEAVE_MAX)
      space_evict_sim.py the switch, the put, the eviction and the
                         handler on executions, an instruction a step
                         and each CPU a thread level and a stub
                         (PLAN.md, v7c): the mask on, no check fails;
                         off, the panic and the write after the free
      space.c            address spaces as objects: a root with the
                         kernel half copied in, made (the machine's
                         create), and the two frees the emitted
                         destroy calls; copy-on-write: fork's sharing
                         of a user half and the write fault's private
                         copy; trusted; space.h (the root, the
                         CPU set, the lock and the in-flight record)
      cow.lean           copy-on-write's steps as a program: fork's
                         page, the write fault and the shared unmap
                         with the share count inlined, the lock its
                         specification; nothing emitted from it yet.
                         cow_inv.lean states its invariant (the count
                         over entries, boxes and CPUs; a writable
                         frame's single reference); cow_lem.lean has
                         the step's lemmas and tactics
                         (cow_lem_gen.py writes two of them from the
                         invariant's clauses); cow_step.lean proves
                         the invariant of every reachable state, any
                         number of CPUs; cow_thm.lean has what
                         follows: count_mappings, writable_single,
                         mapped_live, section_excl, fault_private;
                         cow_tso.lean carries them to x86-TSO (the
                         entries' stores under the space's lock);
                         cow_ref.lean to the program with the lock's
                         real bodies, by refinement. cow_tlb.lean
                         links the program to tlb.lean's machine, a
                         leaf a mapping: sim, and share_clean (no
                         write through a stale entry once the
                         protect has returned).
                         cow_prog_sim.py runs the program's text and
                         checks every clause
      cow_sim.py         copy-on-write on executions: fork's page, the
                         write fault and the unmap over the share
                         count, on random interleavings with stale
                         translations; checks the five statements
                         owed as theorems (PLAN.md, item 9) and that
                         five mutations of the protocol break them
      space_prot.lean    the HAL's permission encoding against
                         tlb.lean's Perm
                         (space_word's prot is a Perm; the test
                         space_protect makes is "takes a right away";
                         copy-on-write is read-only to the walker)
      space_sim.lean     the second half of space.lean's proof: the
                         simulation of the TLB machine and the
                         headlines; space.lean holds the program, the
                         invariant and the step's lemmas;
                         space_thr.lean those of a space's thread,
                         the eviction and the leave round;
                         space_step_a.lean to space_step_i.lean a
                         window of the step theorem each, and
                         space_step.lean their join, inv_reach;
                         space_c.lean the headlines carried to the
                         lock's real bodies by its contract
      space.lean         map, the batched unmap, the trim of an empty
                         page table and the destroy of a
                         space's user half under the space's lock, the
                         shootdown over the space's set, which the test
                         program changes by switching spaces (a
                         space's thread lent to any CPU, the lazy
                         root, the eviction before the destroy), and
                         the spaces made and unmade; every program
                         step a
                         step of the TLB machine, so every frame of
                         the chain space_unmap_run returns is in no TLB
                         and no table, a table the trim detached is in
                         no TLB at any path before its frame goes back
                         (the table made again by a reserve), and a
                         destroyed space's root,
                         table and frames likewise with no flush;
                         an entry is none, untouched or mapped, and
                         space_unmap_run and space_protect panic on
                         one that names no frame (paths proved dead
                         of the test; the boot judges the panics);
                         space_gen.lean prints space_vm.c
      space_trim_sim.py  freeing an empty page table on executions:
                         three levels of tables, a frame allocator
                         that reuses at once, CPUs with a translation
                         cache and a paging-structure cache; every
                         walker listed with what it holds; two
                         groups on the space's one mm (m6); eight
                         mutants, `twomm` the kernel before m6, and
                         two schedules by hand, which end in the
                         emitted functions' panics for an untouched
                         entry under two locks and cannot be made
                         under one
      mremap.lean        moving a run of leaf entries for mremap
                         (PEB-1209): space_move_run saves and
                         clears the source entries, shoots the old
                         range down on every CPU of the space
                         before any destination store, then stores
                         the saved words as they were;
                         space_move_pages does a range by runs and
                         puts a failed move back; mremap_sim.lean
                         the proofs over the generalized TLB
                         machine, mremap_lend.lean their carry to
                         the kernel's lock; vm_mremap_gen.lean
                         prints mremap.c (mremap.h, mremap_prims.h)
      space_token_sim.py the rounds of a space's thread, the eviction
                         and the leave of space.lean's test on
                         executions, the invariant's new clauses
                         checked, four mutants
      space_tso.lean     the same under x86-TSO: drf_tso_foot applied
                         to the concrete program (a lock per space,
                         the footprint keyed by the CPU's id); the
                         walker's reads owed
      space_vm.c         generated; space_prims.h (the user entry
                         encodings, an entry's word by its kind and
                         the destroy's check, trusted)
      space.h            a space's root and CPU set, as the HAL keeps
                         them; the kernel space and kernel_cpus
   files/                the file layer (item 13). INVARIANTS.md: the
                         three tables of operations and their
                         contracts, references, descriptors
      vfs.h, vfs.c       the core: vnodes, open files, mounts, the
                         cdev table, the lookups around the walk, the
                         chunk primitives; trusted
      path.lean          a path's text as the walk reads it:
                         step_kind, path_begin, path_component,
                         path_wants_dir; path_run.lean each one's
                         theorem, run alone (its answer, the cursor,
                         the bytes it reads); path_gen.lean prints
                         path.c; naming.lean (proof-only) what a path
                         names by the reference kernel's rules, its
                         symbolic links, the limit of 40 and the
                         slash that asks for a directory among them,
                         and that the walk's function of the texts
                         arrives there under the boot mount table
                         (walk_names) and ends (walkT_le); and the
                         walk to the parent: the directory a path's
                         last component would be looked up in by
                         the reference kernel's rule (ParentOf) and
                         that the walk's function answers it and
                         hands out the component (parent_names,
                         parent_tail)
      walk.lean          the walk, following symbolic links
                         (vnode.lean's walkLS, which vnode.c's
                         vfs_walk is printed from), with the readers'
                         bodies in it and vfs.c's frames transcribed
                         (proof-only): walk_inv.lean, whenever a
                         CPU's walk ends, r and w are what the path
                         names, links followed by the reference
                         kernel's rules, ELOOP at the forty-first
                         (walk_arrives, walk_arrives_names),
                         over every state the program reaches, with
                         the lookup's and the mount readers' bodies
                         in it;
                         walk_j.lean the predicate at each pc,
                         walk_jp.lean its arms as lemmas,
                         walk_text.lean the text in memory as a
                         list, walk_facts.lean and walk_own.lean the
                         step at each pc outside the readers
                         (walk_jp and walk_own are written by
                         walk_regen.py from walk_custom.py's
                         tables); walk_judge.py runs naming.lean's
                         rules over the judge's image against the
                         reference kernel's lines; alone.lean a
                         function proved as run alone, carried to a
                         CPU that runs it among others;
                         walk_env.lean (proof-only) the same walk
                         beside mounts and unmounts (an environment
                         that changes the records' words), its
                         crossings mtabd.lean's mount_up and
                         mount_down: it
                         arrives where the path names in every
                         world that answers its questions of the
                         table as it was answered
                         (walk_arrives_env), by walk_own.lean's
                         steps over memory with the world's
                         records; walk_inst.lean (proof-only) each
                         answer is the table's at one instant of
                         its call (rooted_inst, covering_inst), so
                         the walk arrives where the path names in
                         every world that agrees with the table at
                         each of its readings (walk_arrives_mounts),
                         and walk_arrives_tab again as the case of
                         no change (walk_arrives_tab_of_env);
                         walk_same.lean (proof-only) the program
                         prints as vnode.c does (same_text);
                         walk_last.lean (proof-only)
                         path_component as the walk calls it, its
                         want_last the value of walk_last, with
                         path_run.lean's theorem carried to it;
                         parent.lean (proof-only) the walk to the
                         parent stated (ParentArrives, for callers
                         to state against) and parent_inv.lean its
                         proof: vfs_lookup_parent's walk ends at
                         the directory ParentOf names with the
                         last component's address and length
                         stored (parent_arrives, beside mounts;
                         parent_arrives_tab); walk_run.lean
                         (proof-only) the walk and mtabd.lean's
                         program in one run: a mounter's step is
                         the walk's environment's, the covered
                         words' history is proved of the run, and
                         walk_arrives_mounts and parent_arrives
                         hold of it with no hypothesis on the
                         environment (walk_arrives_run,
                         parent_arrives_run); under the mount lock
                         a crossing's two words are one table's
                         (cross_still); a second crossing in one
                         climb needs a mount to have landed
                         (climb_again_needs_mount)
      path.c             generated
      pack.lean          where the core writes kernel memory at an
                         offset it computes: dirent_pack (a directory
                         record into a caller's chunk), path_prepend,
                         path_root, path_out (a path built from the
                         end of a buffer); each proved to end with
                         every index inside its array; and span_len
                         (how much of an object a read may take) and
                         seek_pos (a position moved by a signed
                         offset);
                         pack_gen.lean prints pack.c; pack_prims.h
                         the record's layout and what vfs.c calls
      pack.c             generated
      mtab.lean          the mount table's two readers the walk asks,
                         mount_rooted_at and mount_covering: each
                         answers a function of the table (raOf, cvOf);
                         mtab_gen.lean prints mtab.c; mtab_boot.lean
                         (proof-only) the table of one root mount is
                         one of naming.lean's Boot (boot_one), and
                         the walk's theorem over it
                         (walk_arrives_boot), and any table the
                         kernel can have after boot is one too
                         (boot_tab, walk_arrives_tab); mtab_run.lean
                         the two readers as runs, for walk_inv.lean
      mtab.c             generated
      mtabd.lean         the mount table after boot: a walk's two
                         crossings (mount_down, mount_up), a mount's
                         publication and its unpublication (mount_add,
                         mount_remove), under the mount lock;
                         mtabd_inv.lean the invariant (the table's
                         structure, the count's equation, a claimed
                         record's owner), mtabd_step.lean its step
                         theorem (written by mtabd_mkstep.py from
                         mtabd_custom.py), mtabd_thm.lean what they
                         say of a run, under x86-TSO too;
                         mtabd_lin.lean (proof-only) the unlocked
                         reader's answer is the table's at one
                         instant; mtabd_free.lean (proof-only)
                         the table's invariant less the count's
                         equation is kept by every step whatever
                         the counts are (Inv0_step);
                         mtabd_gen.lean prints mtabd.c; mtab_sim.py
                         the design on executions, mtabd_sim.py the
                         program with the invariant's clauses
      mtabd.c            generated
      ifs.lean           the initramfs's lookup of a name in a
                         directory, ifs_find: the parent for "..", or
                         the first child of that name; proved, run
                         alone, to answer a function of the tree
                         (ifs_run, lkOf); ifs_gen.lean prints ifs.c;
                         ifs_prims.h the inode
      ifs.c              generated
      reclaim.lean       clean eviction of an archive's file pages
                         under memory pressure (PEB-1208): the four
                         decisions (scan, isolate, recheck, drop),
                         the scan's budget, and the drop only at the
                         last reference by the share ledger, also
                         under x86-TSO; reclaim_gen.lean prints
                         reclaim.c; reclaim.h; the scanner is
                         initramfs.c's, trusted, run on the host by
                         test/reclaim/run.py
      reclaim.c          generated
      vnode.lean         the references to vnodes and to open files:
                         vnode_get and vnode_put, file_get and
                         file_put, an open file's hold on its vnode
                         from the open to the last put, a mount's
                         hold, and the path walk (vfs_step,
                         vfs_walk and its loop vfs_walk_run, which
                         follows symbolic links, each link's vnode
                         held by a frame while its target is read),
                         with no lock and no plain store; the
                         invariant (a vnode's count is the references
                         kept elsewhere, the files' words, the
                         mounts' words and what the CPUs hold);
                         vnode_step.lean the step closers,
                         vnode_w1..8.lean the windows (vnode_regen.py
                         writes them), vnode_inv.lean the theorems
                         (vnode_count, freed_unnamed, named_live,
                         mount_live, get_live, put_live, lookup_holds,
                         walk_result, frames_held, frames_unwound,
                         file_count, teardown_alone,
                         fv_by_stake, mroot_for_good)
                         under SC and x86-TSO; vnode_path.lean, of
                         the same program, a second record of a
                         CPU's locals by pc (path_stops and
                         path_answer: vfs_path_of takes no step
                         from the caller's root and answers zero
                         exactly where its loop ended on it;
                         mount_rooted: a live mount has a root or
                         is being filled; up_bounded: after a
                         reader's NULL the walk up through the
                         mounts is left within UP_TAIL of the
                         CPU's own steps); vnode_gen.lean prints
                         vnode.c; vnode_sim.py checks the invariant
                         on random interleavings, reading the clauses
                         from the Lean text
      wcount.lean        writers against running images
                         (ETXTBSY): one signed word a vnode, up for
                         a writer and down for an executable hold,
                         never both signs at once; wcount.h the
                         trusted C of its updates, wcount_sim.c the
                         host check of that C against the counts
      vnode.c            generated; vnode_prims.h (the calls through
                         the tables of operations, the storage of
                         files and mounts, what the walk reads of a
                         path's text, the frames of the links a walk
                         is following: trusted)
      fdg.lean           descriptor tables, proc's shareable
                         resource, that grow from a small storage to
                         FD_MAX: the program's text (two programs,
                         the C's words and the table's own) and its
                         invariant (the open-file count, the share
                         count, at most one stake in a table, a
                         reserved slot empty and one CPU's), checked
                         on executions by fdg_sim.py; the step
                         theorem, the view, the real lock and
                         x86-TSO in fdg_*.lean; fd_size, select's
                         cut (c26c); fdg_thm.lean what is cited;
                         fd_gen.lean prints fd.c (c26b)
      fd.c               generated; fd.h; fd_alloc.c makes and frees
                         a table, trusted
      fscontext.lean     filesystem contexts (root, cwd, umask),
                         in fdg.lean's shape: the operations and the
                         invariant (the vnode count, the share
                         count, at most one stake in a context);
                         fscontext_step.lean the closers,
                         fscontext_w1..2.lean the windows
                         (fscontext_regen.py writes them),
                         fscontext_reach.lean their join (inv_step,
                         inv_reach),
                         fscontext_inv.lean the refinement and the
                         theorems (vnode_count, freed_unnamed,
                         named_live, get_live, never_null,
                         context_count, teardown_alone),
                         fscontext_tso.lean the
                         same under x86-TSO; fscontext_set.lean
                         the two printed setters (the root's slot,
                         the directory's; chroot, PEB-1213) have
                         the proved program's effects at every
                         instruction;
                         fscontext_gen.lean
                         prints fscontext.c
      fscontext.c        generated; fscontext_alloc.c makes and
                         frees a context, trusted
      vcount.lean        a vnode's count as one theorem (proof-only):
                         every CPU runs a round of vnode.lean's test
                         or of fscontext.lean's, the hand passing
                         between them, and each module's invariant is
                         stated of its view of the joined state;
                         vcount_model.lean an instruction at another
                         address and under a view of one word,
                         vnode_gauge.lean and fscontext_gauge.lean
                         what each invariant does not read (the
                         count; the locals a count was loaded into),
                         vcount_step.lean the step theorem (a joined
                         step is a step of one module's program on
                         its view), vcount_inv.lean the theorems
                         (vnode_count: the filesystems' own, the
                         contexts' words, the files', the mounts',
                         what the CPUs hold; freed_unnamed,
                         named_live, held_live), vcount_c.lean the
                         same of the program with the lock's real
                         bodies and vnode.c's own vnode_put;
                         vcount_sim.py checks the joined invariant on
                         executions
      calls_vn.lean      proof-only: the vnode half of the file calls
                         joined to vnode.lean's test (sys_stat,
                         sys_faccessat, sys_readlinkat, sys_chdir,
                         sys_openat's open, sys_getcwd), with the walk
                         in each: the counts, freed_unnamed, use_live
                         and path_live of every state the joined program
                         reaches, SC and x86-TSO (getcwd's store by
                         model/Erase.lean); calls_vn_tab, _sim.lean,
                         calls_vn_phi.py the map; calls_vn_path.lean
                         vnode_path.lean's PathOK of it, so where
                         getcwd's vfs_path_of stops and what it
                         answers (calls_vn_path_sim.py checks it on
                         executions); the descriptor half is
                         calls_fdg.lean's, a second program
      rw.lean            the copies between user memory and a file:
                         one chunk loop for read, getdents64 and
                         write, proved inside the dispatcher's range
                         (copy_within); rw_gen.lean prints rw.c
      rw.c               generated; rw_prims.h (the chunk calls)
      mem.lean           /dev/null and /dev/zero over a kernel
                         buffer, the first file_ops, proved in
                         bounds (mem_tso.lean: under x86-TSO
                         too); mem_gen.lean prints mem.c
      mem.c              generated; mem.h; memdev.c registers them
                         as major 1
      blkdev.c           blkdev.h and the positioned block file
                         /dev/vda, including size queries and flush
      initramfs.c        the first filesystem: the newc cpio archive
                         the boot loader placed in memory, read in
                         place
      consdev.c          the console as a device, major 5, until it
                         is a terminal
      calls.c            the file calls' primitives the dispatcher
                         calls
      pipe.c             pipes: a ring in a frame and its records,
                         two wait channels on the sleep queue, a call
                         mutex; the first blocking file; generated
                         by pipe2_gen.lean; pipe_alloc.c and
                         pipe_prims.h trusted
      fifo.c             a tmpfs's named pipes (mknod, mkfifo;
                         PEB-1213): a ring attached while the FIFO
                         has open files, the open's wait for a
                         partner; fifo.h; trusted
      pipe2.lean         the pipe as a program: the reference
                         kernel's buffers as records, read by peek
                         and commit; pipe2_sim.py runs it on
                         interleavings and, a call at a time, against
                         pipe_linux_sim.py's model of the reference
                         kernel (the "2" is the second program's,
                         which replaced the first)
      eventfd.lean       the eventfd: a count changed by
                         compare-and-exchange and a wait word, no
                         lock; eventfd_inv.lean its invariant, no
                         lost wakeup and its x86-TSO form; emitted
                         as eventfd.c; eventfd_alloc.c (trusted)
                         makes it and is eventfd2; eventfd_sim.py
      flight.lean        descriptors in flight: a cell of a local
                         socket's message, parked, taken and
                         dropped by one atomic step each;
                         flight_inv.lean proves a cell a counted
                         holder of its file (the count is the
                         references elsewhere, the cells and the
                         CPUs'; nothing in flight at zero), under
                         x86-TSO too; emitted as flight.c
      sock.h             what a socket's family gives the
                         family-neutral socket calls (sock_ops),
                         whose bodies are sockcall.c (trusted)
      unix_glue.c        local sockets, AF_UNIX (trusted): a
                         socketpair over two pipes of pipe.c each
                         way, messages as records, SCM_RIGHTS in
                         flight.c's cells; unix.h its bounds; and
                         socket(2), bind, listen, connect and
                         accept on abstract names over unixname.c
      unixname.lean      the local sockets' names and listeners'
                         queues: a static pool of name records
                         under one adaptive lock, a connection
                         queued at the record its name is
                         published under in one section;
                         unixname_inv.lean the invariant,
                         unixname_step.lean its step theorem
                         (written by unixname_mkstep.py from
                         unixname_custom.py), unixname_thm.lean
                         what they say of a run (names unique, a
                         queued connection a counted holder taken
                         once, an enqueue lands under the name
                         asked for, a free record empty; x86-TSO
                         too); emitted as unixname.c;
                         unixname_prims.h the pool and the trusted
                         comparison of names; unixname_sim.py the
                         program on executions, with four mutants
      epoll.lean         the epoll: an interest list of slots under
                         a lock, a scan that asks the descriptor
                         table again, edges by a file's generation;
                         epoll_inv.lean its invariant (one
                         registration a descriptor, slots in
                         bounds, what a report means, x86-TSO);
                         emitted as epoll.c; epoll_alloc.c and
                         calls.c (trusted) the rest; epoll_sim.py
                         checks no lost wakeup, which is not proved
                         calls.c (trusted) the rest; epoll_sim.py checks
                         no lost wakeup, which is not proved: in
                         progress as of 2026-11-16 (e1)
      pollscan.lean      poll's and ppoll's scan of the caller's pollfds
                         in place, a pollfd at a time, to POLL_MAX_FDS =
                         FD_MAX: every copy inside the dispatcher's
                         checked range, at most nfds passes, under SC
                         and x86-TSO; pollscan_gen.lean prints
                         pollscan.c; poll_one (calls.c) trusted
      netdev.lean        /dev/net0 (10:0), a descriptor carrying whole
                         Ethernet frames over the virtio-net driver:
                         open, release, read of one frame a call, write,
                         poll; netdev_inv.lean and netdev_step.lean: one
                         holder (open_exclusive), no lost wakeup of a
                         reader or a writer, a frame sent is 14 to 1514
                         bytes, under SC and x86-TSO; netdev_gen.lean
                         prints netdev.c; netdev_glue.c, netdev_prims.h
                         and netdev.h (the driver's calls, the stage,
                         the copies) trusted. writev sends one frame an
                         iovec, a documented difference
      fuse.lean          /dev/fuse (10:229) and the kernel's side of a
                         FUSE request, no filesystem attached: a
                         connection of 64 request slots, a slot one
                         word moved only by compare-and-swap (no lock);
                         send, a daemon's read and reply, abort, poll.
                         fuse_inv.lean and fuse_step.lean: one reader a
                         request, one reply and only by its id, one CPU
                         at a slot's fields, no orphaned request, no
                         lost wakeup of a sender or a reader, the abort
                         covers every request, under SC and x86-TSO;
                         fuse_gen.lean prints fuse.c; fuse_glue.c,
                         fuse_prims.h and fuse.h (the interface the
                         mount and the vnode operations call) trusted;
                         fuse_sim.py, the adversary daemon on
                         executions
      sock.lean          the socket layer over the network daemon
                         (/dev/netsock, 10:230; doc/netsock.md): no
                         protocol in the kernel. A table of 1024
                         slots, a socket an id and one word of
                         readiness the daemon's notifications write;
                         no lock. sock_wake.lean: no lost wakeup of a
                         waiter on the word; sock_inv.lean and
                         sock_step.lean: a late notification never
                         reaches the slot's next socket, one owner a
                         slot, an id published once; sock_cover.lean:
                         the abort covers every socket, a stale
                         sequence is ignored, a dead word stays;
                         under SC and x86-TSO; sock_gen.lean prints
                         sock.c; sock_glue.c, sock_prims.h, sock_glue.h
                         (the descriptor, the requests on a connection
                         of fuse.c's, socket and connect; from n2c
                         datagram sockets, bind, the names and the
                         options; from PEB-1065 listen and accept)
                         trusted; netsock.h, the wire (1.2);
                         sock_sim.py, the program on executions with
                         four mutants
      tmpfs_dir.lean     a tmpfs directory (PLAN.md, w2b and w2d): a
                         list of records under the name lock, lookup,
                         insert, remove and the next record below a
                         cookie; a directory made and removed, its
                         parent word, a root, an orphan;
                         tmpfs_dir_inv.lean its invariant,
                         tmpfs_dir_w1 to _w4 and tmpfs_dir_step.lean
                         the step theorem (written by
                         tmpfs_dir_mkstep.py from
                         tmpfs_dir_custom.py), tmpfs_dir_thm.lean
                         what they say of a run (a name is a
                         reference; each call answers for the
                         directory at one instant), under x86-TSO
                         too; tmpfs_dir_gen.lean prints tmpfs_dir.c.
                         tmpfs_dir_sim.py runs the program with the
                         clauses. tmpfs_path.lean: a create and an
                         unlink by path, joined to the walk to the
                         parent (parent_inv.lean's parent_arrives),
                         and a hard link's (w2f: its count the
                         records naming the node).
                         tmpfs_dir_rename.lean: rename (w2e), one
                         section of the name lock, printed into
                         tmpfs_dir.c; tmpfs_dir_rename_thm.lean and
                         _check.lean: the section, run alone,
                         refuses with the store unchanged or makes
                         one replacement and keeps the tree
      tmpfs_dir.c        generated
      tmpfs_pages.lean   a tmpfs file's pages: an index of two levels
                         of frames under the node's data lock, the
                         mount's charge and resize, detach and free.
                         tmpfs_pages_inv.lean, _step.lean and
                         _thm.lean as the directory's. A frame has
                         one referrer. The charge stays within the
                         changing limit under SC and x86-TSO. A
                         detached index is freed leaf by leaf.
                         tmpfs_pages_gen.lean prints tmpfs_pages.c;
                         tmpfs_pages_sim.py
      page_cache.lean    the page cache's two decisions
                         (cache_action, cache_detach, emitted into
                         tmpfs_pages.c; PEB-1207), a page's one
                         slot and the charge's balance
      tmpfs_pages.c      generated
      tmpfs_held.lean    a tmpfs's count of its nodes in use (PLAN.md,
                         x-tmpfs-busy and x-tmpfs-held-emit): the
                         storage node and the vnode, tmpfs_hand_out
                         (a storage reference becomes one to the
                         vnode; a count leaves zero under the name
                         lock), tmpfs_held_release and
                         tmpfs_held_busy (two loads), and a test
                         that is their callers, from the mount to
                         the teardown; tmpfs_held_inv.lean its
                         invariant, every clause an equation over
                         sums; tmpfs_held_step.lean and
                         tmpfs_held_w1 to _w6 the step theorem;
                         tmpfs_held_thm.lean what they say of a run
                         (`held` is the nodes in use and the
                         releases in flight; a hand-out that meets
                         zero while a release has not ended; after
                         "not busy" no hand-out before the
                         teardown; a node freed once, both counts
                         zero), under x86-TSO too;
                         tmpfs_held_c.lean the same at the lock's
                         real bodies; tmpfs_held_gen.lean prints
                         tmpfs_held.c. tmpfs_held_sim.py reads the
                         listing and the clauses from the Lean text
                         and runs them, ten mutants
      tmpfs_held.c       generated
      flock.c            advisory locks (PEB-1212; flock.h):
                         flock(2) and fcntl's record locks, a
                         vnode's ranges and sleepers under the
                         mount lock; trusted
      devpts.c           live PTY slave directory (devpts.h)
      procfs.c           the filesystem type "proc", read-only, on
                         /proc at boot (procfs.h: its magic): self,
                         a process's cmdline, exe, fd, maps, stat
                         and status, cpuinfo, meminfo and sysinfo(2),
                         each open a snapshot; trusted
      tmpfs.h            the tmpfs's structures and the three emitted
                         files' functions, with their contracts
      tmpfs_prims.h      the primitives the two emitted files call
      tmpfs.c            the filesystem type "tmpfs", mounted on /tmp
                         at boot: nodes and records, the primitives,
                         and the vnode operations (lookup, readdir,
                         create, unlink, mkdir, rmdir, link, symlink,
                         readlink, read, write, open's O_TRUNC, the
                         data lock, release) over the two; the
                         mount's options as pages, the node count
                         (nr_inodes, a hard link's name charged as
                         Linux's), remount validation and commit,
                         the unmount's teardown, a
                         read-only mount's EROFS; trusted
      tmpfs_opts.lean    mount(2)'s data string for the type "tmpfs"
                         (size=, nr_blocks=, nr_inodes=, mode=, uid=,
                         gid=, ro, sync, mand, ...), read a byte at a
                         time as the reference kernel reads it;
                         tmpfs_opts_run.lean: no byte read at or past
                         the length given, done within (len + 2) * 762
                         + 77 instructions; tmpfs_opts_gen.lean prints
                         tmpfs_opts.c; tmpfs_opts.h trusted.
                         tmpfs_opts_spec.lean: the grammar, a
                         function of the bytes; tmpfs_opts_proof.lean
                         and tmpfs_opts_answer.lean: the program's
                         answer is the grammar's for every byte
                         string (opts_answer)
      fuse_opts.lean     mount(2)'s data string for the type "fuse",
                         read a byte at a time as the reference kernel
                         reads it (fd=, rootmode=, user_id=, ...);
                         fuse_opts_run.lean: no byte read at or past
                         the length given, done within (len + 2) * 381
                         + 62 instructions; fuse_opts_gen.lean prints
                         fuse_opts.c. mountcall.c (mount, umount2) and
                         fuse_mount.c (the filesystem type, INIT at
                         the mount, busy and unmount) trusted
      fuse_reply.lean    a FUSE daemon's replies, read: one function a
                         reply shape (entry, attributes, open, init,
                         READ's length, READDIR's records).
                         fuse_reply_run.lean: every read inside the
                         reply's length, a reply of another length
                         refused whole, the directory walk over within
                         len * 128 + 3303 instructions;
                         fuse_reply_gen.lean prints fuse_reply.c;
                         fuse_reply.h, fuse_reply_prims.h trusted
      fuse_node.lean     a FUSE mount's node table under its lock:
                         fnode_get (a LOOKUP answer's vnode found, its
                         count one more, or put in) and fnode_evict (a
                         vnode nothing holds taken out for its FORGET).
                         fuse_node_inv.lean, fuse_node_step.lean,
                         fuse_node_thm.lean: a node id and a vnode each
                         in at most one slot, the vnode's count, no
                         vnode freed while the table or a CPU holds it,
                         the count owed, an evicted vnode held by
                         nothing, under SC and x86-TSO;
                         fuse_node_gen.lean prints fuse_node.c.
                         fuse_vnops.c and fuse_fs.h (lookup, stat,
                         reads, shared writeback, directory and link
                         changes, with no lock held across a daemon
                         request) trusted
      pipe2_lock.lean    the first layer of its invariant, proved:
                         two CPUs in sections of one pipe's lock, or
                         holding its call mutex, are one CPU (a table
                         over the program's 652 instructions, its
                         roles computed by pipe2_roles.py)
      pipe2_life.lean    the second layer, stated: who has a stake
                         in a pipe, and the counts of its ends (its
                         tables pipe2_life_tables.py's)
      pipe2_life_step.lean  its 54 instructions that need a lemma each
      pipe2_safe.lean    the second layer of every reachable state:
                         no word of a pipe is touched after its free,
                         the counts are the ends, the one who frees
                         is alone, and both its locks outlive every
                         call of them (an end is a reference, given
                         up after the release has returned)
      pipe2_recs.lean    a pipe's words as a record: its records'
                         rules, and what a take and a write do to them
      pipe2_ring.lean    the third layer, stated: the ring, its
                         records and the history of its bytes (166
                         clauses by pc, pipe2_ring_tables.py's, which
                         checks them on executions; 499 of the 652
                         instructions by a table)
      pipe2_ring_step.lean  its 153 instructions that need a lemma each
      pipe2_bytes.lean   the third layer of every reachable state:
                         the bytes read are the bytes written, in
                         order, each once; a peek takes none and a
                         commit what was copied out; a read whose
                         copy faulted keeps the rest; a write of at
                         most PIPE_BUF goes in whole
      pipe2_wake.lean    the fourth layer, stated: the wake owed to
                         a sleeper, and what a read, a write, a
                         faulted write and a poll decide on (69
                         clauses, pipe2_wake_tables.py's)
      pipe2_wake_step.lean  its 99 instructions that need a lemma each
      pipe2_wakeup.lean  the fourth layer of every reachable state:
                         no lost wakeup of a reader, a writer or a
                         faulted write; end of file and EPIPE exactly
                         when no end is open; what the polls report
      pipe2_sleepq.lean  the pipe's waits and wakes joined to the
                         scheduler's sleep queue (PEB-1054): either
                         order of the two queue sections loses no
                         wakeup, and a wake reaches every sleeper of
                         its channel
      pipe2_tso.lean     the same under x86-TSO
      pipe2_bound.lean   a holder gives the pipe's lock up within
                         PIPE_MAX of its own steps
      pipe2_c.lean       the same theorems of the program with a
                         lock's bodies inlined at every call, for
                         any lock that passes the contract's checks
                         (PEB-1053); pipe2_c_tso.lean: the carry
                         under x86-TSO; pipe2_c_lend.lean: the
                         kernel's lock handed to it
   doc/                  net-survey.md: what a user-space Go network
                         stack (Nebula over gVisor's netstack) needs of
                         this kernel, measured on the reference kernel
                         and here; the grains it cut (n1b to n1k).
                         pager-design.md: file-backed memory (V2.g1):
                         which calls copy to user memory under which
                         locks, the mapping record, the fault's
                         drop-and-recheck, what each filesystem owes.
                         shared-pager-design.md: shared file pages
                         (V2.g4's design): one cache an object, the
                         sweep a truncate runs, shared futex keys.
                         alpine-bringup.md: Alpine 3.21's dynamic
                         userland run on this kernel (PEB-1218):
                         how to repeat the runs, what passed, the
                         gaps by impact
                         debian-bringup.md: boot Bookworm on ext4,
                         install a package and verify persistence
                         after reboot (PEB-1258)
                         ubuntu-bringup.md covers Noble persistence
                         and live APT results (PEB-1273)
                         fuse2fs-debian-survey.md: measured ext4 and
                         Bookworm bring-up on Punix and Linux 6.12
                         (PEB-1253)
   devices/              INVARIANTS.md: the console and the terminal
      console/           printk and the console multiplexer
      tty/               the terminal: the line discipline over the
                         console, fed by the serial interrupt thread,
                         Linux's termios (tty.h)
         ldisc.lean      the line discipline: the program and its
                         specification, a pure function on lists (a
                         byte's arrival, a read, a flush, a change of
                         mode); ldisc_ring.lean a ring as the list it
                         holds; ldisc_input.lean and ldisc_take.lean
                         the proofs that each function, run alone, is
                         the specification, in bounds and bounded
                         (model/Seq.lean); ldisc_gen.lean prints
                         ldisc.c; ldisc_sim.lean runs the program
                         beside the specification; ldisc_lock.lean
                         the five under the terminal's lock on n
                         CPUs (proof only): one holder, the terminal
                         well formed whenever the lock is free, a
                         holder's run undisturbed, bounded and its
                         function's specification; ldisc_real.lean
                         the same with the lock's real bodies, and
                         ldisc_tso.lean under x86-TSO;
                         ldisc_ready.lean when a read becomes
                         possible, and ldisc_wait.lean no lost
                         wakeup: the reader's wait and the wake
                         around the discipline (ldisc_wait_sim.lean
                         its simulator); ldisc_latch.lean a read
                         goes by the VMIN and VTIME of its call;
                         ldisc_sig.lean the
                         keyboard's signals on the specification
         tty_io.lean     the terminal's entries, emitted: tty_input
                         alone (over tty_lockA.lean, the lock alone);
                         tty_rw.lean tty_input, tty_read, tty_poll
                         and tty_ioctl in one program (over
                         tty_lockF.lean, the lock as a flat program
                         with one idle pc); tty_io.c is the four, by
                         tty_io_gen.lean; their primitives
                         tty_io_prims.h; tty_rw_wait.lean no lost
                         wakeup of that program (tty_rw_sim.lean its
                         simulator)
         ldisc.c         generated; ldisc.h, ldisc_prims.h (the
                         output primitive, trusted)
         pty.c           Unix98 pairs, master and slave file
                         operations and slot lifetime (pty.h)
         tty.c           trusted: the wake and the wait as
                         primitives, VTIME's clock, the output, the
                         ioctls' copies
      pci/               PCI configuration by ports 0xCF8/0xCFC and a
                         scan of bus 0 at boot, after smp_start; nothing
                         is driven here
         pci.lean        the address word, the data port and a BAR's
                         base and size as Lean functions; pci_gen.lean
                         prints pci_cfg.c; pci.c (the port traffic, the
                         lock, the probe's order, the capability walk,
                         the table), pci_prims.h and pci.h trusted, with
                         their axiom line
      virtio/            network and block devices over modern PCI
         virtq.lean      the split virtqueue: alloc, free, offer, reap,
                         one descriptor a buffer; virtq_inv.lean against
                         any device that leaves the driver's own words
                         alone (the free stack, every index in bounds),
                         virtq_thm.lean against a device within its
                         contract (a descriptor in one place at a time,
                         the device writing only what it was offered,
                         the 16-bit indexes' wrap), virtq_tso.lean the
                         driver with a store buffer (idx_last), its own
                         machine and not model/Sem.lean's; the joined
                         x86-TSO theorem is in progress as of 2026-11-16
                         (q1); virtq_gen.lean prints virtq.c;
                         virtq_sim.py and net_stub.lean, the bounds
                         on network, block and shared INTx stubs
         virtio_blk.c    virtio_blk.h and the trusted block driver
                         for queue zero, with one chain at a time
         virtio_net.c    trusted: the receive and transmit queues, the
                         level-triggered INTx stub and the pinned
                         interrupt thread; virtio_pci.c and virtio.h the
                         transport (the structures through PCI's
                         capabilities, the BAR mapped, the feature
                         handshake), virtq_glue.c the queue's memory and
                         the loopback selftest, all trusted. The device
                         is not contained: bus mastering is on and the
                         machine has no IOMMU
   lib/                  arch-independent C with no home above:
                         string.c, panic.c
   test/                 QEMU boot tests; differential tests against
                         real Linux
      boot/run.sh        boots headless, checks serial and the VGA
                         text buffer for the banner
      diff/run.sh        runs a static program as init on the
                         reference Linux kernel and on this one, both
                         over build/initramfs.cpio, and compares the
                         lines it prints (syscall/ABI.md)
      link/run.sh        the differential test of symbolic links
                         (t_link) over test/link/mkimage.py's image,
                         kept out of the gate until the calls follow a
                         last link (F4f)
      alpine/run.sh      packs Alpine 3.21's own programs and
                         libraries from a local image and runs a
                         smoke script as init (doc/
                         alpine-bringup.md); not in the gate
      alpine/shell.sh    launches Alpine login ash on the serial
                         console (see doc/alpine-bringup.md)
      debian/run.sh      boots Debian twice on the same virtio disk
                         and checks ext4 after each shutdown
      debian/shell.sh    Debian bash on ext4, optionally with netd
                         (see doc/debian-bringup.md)
      ubuntu/run.sh      boots Noble twice or probes APT with --net
      reclaim/run.py     the eviction scanner on the host, across a
                         held fault pin (run by files' make check)
   tools/                toolchain, QEMU runners; mkinitrd.py writes
                         the initramfs; musl-build.sh and
                         fetch-linux.sh for the differential tests,
                         busybox-build.sh for the shell;
                         lean-guard.sh, the memory watchdog for proof
                         builds (HACKING.md, "Memory");
                         sealcheck.py and sealcheck.allow, which
                         modules import the adaptive lock's real
                         bodies (the kernel's, the lending lock's,
                         and the previous ones, a model since the
                         switch), and contractpin.py, the lock's
                         contract against its recorded statements
                         (PLAN.md, x-seal-lock; both run by make);
                         sigkillconst.py checks the SIGKILL proof's
                         tick constants against the C waits;
                         adaptiveinit.py, every lock is born by
                         ADAPTIVE_INIT, and lendersites.py, nothing
                         goes round the lender's bracket
                         (scheduler/lender_prims.h): checks of the
                         C's text, run by make;
                         bodycheck.py, bodycheck/Check.lean and
                         bodycheck.allow: every body a generator
                         prints is a body a program of its module
                         calls, or is listed with its reason (run by
                         make; PEB-1145)
      qemu.sh            boot an image with serial on the terminal
   third_party/          musl-1.2.5.tar.gz: the musl C library's own
                         release file, unchanged, which
                         tools/musl-build.sh unpacks so that the
                         tests build with no network; musl's authors'
                         and not Pebblebed's (COPYRIGHT)
   build/                kernel.elf and kernel.bin (not committed)
```

Each directory has an INVARIANTS.md that describes *what must be true*
of the modules in that directory, in three parts: Definitions, Relies
(what it assumes of the layers beneath, each of which must be some
other file's Guarantee), and Guarantees (what it promises to the layers
above). The tree of Relies and Guarantees is the dependency graph of
the kernel.

Building
--------

Needs: Homebrew's llvm (clang, llvm-objcopy), lld and qemu, plus
GNU make and elan for Lean (the version in lean-toolchain). Then:

    make            # proves the Lean, emits the C, links
                    # build/kernel.bin, writes build/initramfs.cpio
    make test       # boots under QEMU headless and checks the banner
    make run        # boots and ticks on the terminal (Ctrl-A X quits)
    make run-gui    # the same with the text-mode display shown
    make run APPEND=selftest=div0   # kernel command line

x86_64 only for now, under QEMU's TCG with four CPUs; nothing has run on
hardware. SMP=1 make run boots one. The boot test's machine has a
virtio-net device behind QEMU's user network; the differential test's
has none.


Status, as of 2026-11-16
------------------------

What runs. busybox's ash over the boot image, with job control; static
musl programs, compared line for line with Linux 6.12 by test/diff (the
calls are syscall/ABI.md's); the Go runtime's hello and timers probes to
their ends (user/go, not yet in the gate); a gVisor network stack in a
Go program over /dev/net0, answering a ping and carrying a TCP line each
way; and, in the boot test, ARP exchanges with QEMU's gateway through
the virtio-net driver. Added on 2026-11-15 and 2026-11-16:
sched_getaffinity; getrandom from a ChaCha20 generator seeded by RDSEED;
eventfd2 and epoll; readlink and readlinkat; mmap's reservations by
addresses and MAP_FIXED inside the caller's own; exec's .bss as zero
pages; poll and ppoll to RLIMIT_NOFILE; CLOCK_REALTIME from the CMOS
clock's epoch; the walk following symbolic links of the image, but a
last link, which every call still answers itself (F4f); a tmpfs on
/tmp, the first filesystem that can be written: files created
(O_CREAT, O_EXCL), written (holes, O_APPEND, O_TRUNC) and unlinked
(w2b), their attributes and truncation (w2c), and nested directories
with mkdir, mkdirat, rmdir and unlinkat's AT_REMOVEDIR (w2d,
2026-11-17). A removed cwd or directory descriptor keeps its parent
alive until its final release. Hard and symbolic links on it, with
link, linkat, symlink and symlinkat, and O_CREAT through a dangling
link (w2f, 2026-11-25).

Proved against trusted. The C inside the proved boundary is emitted, and
each emitted file has its "matches" line in `make`. New among it:
random/random.c, devices/pci/pci_cfg.c, devices/virtio/virtq.c,
files/netdev.c, eventfd.c, epoll.c and pollscan.c, vm/slot_arena.c,
vm/space_switch.c, time/epoch.c, vnode.c's walk with links (its
frames are vfs.c's, trusted), and the tmpfs's two, files/tmpfs_dir.c
(a directory's names under the name lock: a name is a reference to
its node) and files/tmpfs_pages.c (a file's index of frames: a frame
in one place, the mount's charge its pages). New hand-written
trusted C, each with its axiom line in arch/x86_64/INVARIANTS.md or
its directory's: the virtio transport and drivers (virtio_pci.c,
virtio_net.c, virtio_blk.c, virtq_glue.c), the PCI port traffic
(pci.c), /dev/vda (blkdev.c), the RTC read (hal/rtc.c), RDSEED
and RDRAND (hal/rdseed.c), the glue of the
generator, /dev/net0, the eventfd, the epoll and the slot arenas,
and the tmpfs's glue with the core's paths to a writable filesystem
(files/tmpfs.c; open's create and truncation and unlink in
files/calls.c and files/vfs.c). A virtio device is not contained: bus
mastering is on and the machine has no IOMMU.

Models that emit nothing. concurrency/lendlock.lean (deleted at the
hand-off switch), the first listing of the adaptive lock with
priority lending: turnstile.c was
printed from it on 2026-11-15 and printed again from turnstile.lean's
proved FIFO the same day, by the owner's ruling (G8r). Since the
lending switch (Linear PEB-1099, 2026-12-04) the kernel's lock DOES
lend, and since the hand-off switch (PEB-1144, 2026-12-09) it hands
the lock's gate to a waiter that has lost: it is
concurrency/gatelock2.c, printed from gatelock2.lean.
concurrency/adaptive.lean and turnstile.lean, the lock and the
turnstile the lending switch replaced, are the models; lendlock.lean
and the lending lock's own proofs were deleted at the hand-off switch
(concurrency/INVARIANTS.md, "The adaptive lock's contract", says
what each switch weakens).
vm/space_evict.lean, the eviction's protocol as a model, not the C:
the C is emitted from vm/space_switch.lean since 2026-11-16 (the
address-space switch, the eviction, the last put and the cross-call's
handler: vm/space_switch.c; what its theorems rest on is
arch/x86_64/INVARIANTS.md's entry of that name).

Interrupt latency. INTR_OFF_MAX's chain theorem
(arch/x86_64/hal/intr_off_max.lean) has no hypothesis (X12d:
thread_exit's push is an exchange, exit_losses struck). Since
2026-11-28 (PLAN.md, G8p, Part 2) it is of the text the kernel runs
in the build the kernel is: the pass is the loop's whose enqueue
reads a thread's level under the queue's lock, with the lenders
the kernel has beside it since the lending switch
(scheduler/whole4_jh.lean; Linear PEB-1165, 2026-12-14), and the
default build's lock-order checker is counted in every link where
its wrappers run masked. At four CPUs the default burst exercise
sets the bound of 138 964 steps (`intr_off_max_4`). It arms 64
callouts under one mask. The longest chain through a pass costs
61 345 steps, including the pass's 58 254 (`pass_max_4`). The pass
counts each CPU once as a lender and once in its pass (PEB-1188).
The drain batch is 16. PEB-1128 adds compiled instruction charges
with compiler headroom. tools/intrcheck.py reports slack for each
bound. The charges include the lock-order wrappers
and enqueue statistics. Without lenders the pass costs 32 822,
and the burst still dominates (`intr_off_max_alone_4`).
The scheduler's liveness family is of the same loop since that day
(G8p's L3), but for starvation freedom among peers and the wake
list's count of passes, which are still theorems of the loop before
(scheduler/INVARIANTS.md, "What the kernel runs", has the list and
the reason).

Known gaps, in progress as of 2026-11-16 in other sessions: the walk's
arrival theorem restated for links (F4e: walk_arrives and walk_names are
of the walk before links); epoll's no lost wakeup (e1);
the virtqueue's x86-TSO theorem joined to
the device's contract (q1); the callout pass's termination (t1). Not
started: the eviction inside the proved boundary (v7c). PLAN.md has
each.


Models and proofs
-----------------

Verification is in Lean 4. A module's Lean file lives beside its C and
holds four things: a model of the machine state the module touches, the
module written as terms of a small C-subset language, theorems about
those terms, and a printer. The C file in the tree is the printer's
output, and is checked in so it can be read without tools. The Makefile
builds the Lean first (which checks the proofs and builds the printer),
then runs the printer, then compiles the C. A failed theorem therefore
means no C. `make check` fails if the checked-in C differs from what the
Lean emits.

The trust boundary of each module is its `*_prims.h`: the inline
assembly that the model's primitive statements stand for. The hardware
facts justifying each primitive are listed in the architecture's
INVARIANTS.md.

arch/x86_64/hal/intr.lean is the worked single-CPU example, with its
own small machine (the interrupt flag). Modules that share memory
across CPUs are written in model/Lang.lean and proved against
model/Sem.lean; concurrency/corelock.lean is the first, then
threads/thread.lean, scheduler/wakelist.lean,
scheduler/runqueue2.lean, which inlines the core lock's program with
`call` and so composes with it (as vm/kva_region.lean does, whose
sections are proved as sequential runs under the lock rather than pc
by pc), and scheduler/loop.lean, the first
module with contexts and switches (model/Sem.lean's `Sys.ctx`), whose
emitted C calls the other proved modules.
time/handoff.lean is a second own-machine module like intr.lean: one
CPU, a mask, and a stub that steps only when the mask is off.
devices/virtio/virtq.lean is a third: one driver, and the device as
its environment between any two instructions. random/wlang.lean is a
language of its own, 32-bit words with +, ^ and rotations, which
model/Lang.lean lacks.
Toolchain:
elan, with the version pinned in lean-toolchain; the Makefiles look
for it in ~/.elan/bin.

Copyright 2026 Pebblebed Management Company, LLC.
