x86_64 bindings for arch/INVARIANTS.md.

Constants: all symbolic, not yet bound. When a value is measured or
chosen it is recorded here, with how it was obtained.

  INTR_OFF_MAX   unbound
  CORE_MAX       unbound; at least SECTION_MAX = 26 + 10 * NPRIO
                 model steps for the rq lock class (concurrency/LOCKORDER)
  NPRIO          4 (scheduler/runqueue.h); the proofs are parametric
  S              unbound
  IPI_MAX        unbound
  T              10 ms (TICK_HZ = 100, hal/apic.h): the APIC timer's
                 initial count is measured against PIT channel 2 for
                 one period at boot (hal/apic.c, apic_timer_calibrate)
                 and programmed on every CPU; 625125 counts at
                 divider 16 under QEMU's 1 GHz bus
  TIMER_SLOP     unbound (no one-shot source yet)
  COUNTER_SKEW   unbound

Memory model. x86 is total store order: stores may be delayed in a
per-CPU buffer past later loads of other locations; locked
instructions and MFENCE drain it. model/TSO.lean is this model,
operationally. The protocol proofs are currently against the SC
semantics (model/Sem.lean) with a prose argument per module; the
emitted acquire/release atomics are free on x86 (plain MOV loads and
stores, LOCK-prefixed RMWs). Porting the proofs to TSO is PLAN.md's
"Memory model" item. Any protocol needing store-then-load order
across locations emits `fence` (MFENCE).

Cross-call handlers (may run in a stub; each bounded, lock-free, and
initiating no cross-call): none yet. The TLB flush and the stop are
first, when written. The HAL's TLB primitives (tlb_flush_local,
space_switch; the cross-call over a CPU set) are specified on the
generalized TLB of vm/tlb.lean and vm/INVARIANTS.md ("Relies"); their
trusted C gets its entry below when written.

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
    written to its data register when LSR bit 5 is set is transmitted.
  hal/vga.c. Physical 0xB8000 is an 80x25 array of (character,
    attribute) byte pairs that the text-mode display shows; ports
    0x3D4/0x3D5 are the CRT controller's index and data registers.
  hal/entry.S. On any interrupt or exception, the CPU pushes ss, rsp,
    rflags, cs, rip and, for the vectors listed in the file, an error
    code; the stub completes a struct trap_frame (hal/trap.h) and
    calls intr_dispatch with interrupts masked and the stack 16-byte
    aligned at the call. On return every general register is restored
    to its value in the frame and iretq resumes the interrupted
    context. This is the realisation of the HAL "entry and exit"
    guarantee, and is what the model in hal/intr.lean relies on when
    it says an interrupt changes nothing but a count.
  hal/gdt.c. After gdt_init, CS is a flat 64-bit code segment and
    DS/ES/SS a flat data segment, both at a virtual address; FS and GS
    are null. (LGDT; far return reloads CS.)
  hal/idt.c. After idt_init, every vector 0..255 is an interrupt gate
    at DPL 0 to its stub in entry.S, so entry masks interrupts
    (LIDT; Intel SDM vol. 3, interrupt gates clear IF).
  hal/cpu_prims.h. read_cr2 and read_cr3 return those registers;
    rdmsr and wrmsr read and write the named model-specific register
    (RDMSR, WRMSR); cpuid returns the four registers of the named leaf
    and subleaf (CPUID).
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
    and counts, sched_resched_stub).
  hal/apic.c, calibration. The 8254 PIT runs at 1193182 Hz; port 0x61
    bit 0 gates channel 2 and bit 5 reads its output; a channel loaded
    in mode 0 raises its output when its count reaches zero. The
    current-count register (MSR 0x839) reads the APIC timer's
    remaining count. Hence the APIC counts elapsed while the PIT counts
    down 11931 are the counts per 10 ms.
  hal/ctx.S and hal/ctxinit.c. ctx_switch(save, new) stores the
    caller's callee-saved registers and stack pointer at *save and
    resumes the context whose stack pointer is new, which continues
    after its own ctx_switch (or, for a fresh stack from
    ctx_stack_init, enters thread_start(entry, arg) with the stack
    16-byte aligned at the call). Interrupt state is untouched: the
    scheduler calls it masked. This is the realisation of the HAL
    "context switch" guarantee; S is its cost.
  hal/entry.S, return path. After the dispatcher and before restoring
    registers, entry.S calls sched_irq_exit with interrupts still
    masked, on the interrupted context's stack; the scheduler may
    switch away there and the interrupted context resumes later by
    the same path. This is the realisation of "return from interrupt
    honours need-resched" (arch/INVARIANTS.md).
  boot/trampoline.S and hal/smp.c. A start-up IPI with vector V begins
    execution on the target at physical V << 12 in real mode. The
    trampoline, copied there, takes the AP through protected and long
    mode on the boot page tables, assigns it the next dense index by
    one atomic increment, gives it a 16KB stack, and calls
    ap_start(index) with interrupts masked. INIT then two start-up
    IPIs to all-but-self start every other CPU the firmware left in
    wait-for-SIPI (Intel SDM vol. 3, MP initialization). Delays are
    in ticks of the boot CPU's timer.
  The turnstile's glue, around concurrency/turnstile.c (generated
    from turnstile.lean, proved in turnstile_step.lean): turnstile_prims.h's
    sched_block (mask, schedule(SCHED_BLOCK), unmask) and
    turnstile_count; threads/thread_alloc.c, which gives every
    thread its own zeroed turnstile at birth, the model's init, and
    recycles it zeroed with the thread. With them, turnstile_block enrols the
    current thread on l's turnstile and blocks with l's chain in
    ccb.block_lock, so the scheduler publishes BLOCKED and then serves
    the chain lock, and turnstile_wakeone pops the oldest enrolled
    thread whenever one is enrolled, hands it a turnstile and wakes it
    (turnstile_step.lean: fifos, wake_finds_blocked, ownership). These
    are the effects concurrency/adaptive.lean assumes of its two
    abstract call bodies (PLAN.md, item 7c).
  memory_management/boot_alloc.c. The multiboot memory map's type-1
    entries are RAM; the kernel image is [KERNEL_LMA, _kernel_end);
    physical addresses below 1 GB are readable and writable at
    phys_to_virt (boot/boot.S's tables). boot_mem_release frees each
    usable page not in the image or a boot allocation exactly once,
    on the boot CPU, after sched_init and before smp_start. The frame
    table's storage, lock and counters (page_alloc/frame_table.c) are
    zero until frame_init; frame_bad_free (page_alloc/frame_prims.h)
    does not return. slab_alloc/slab.c is trusted C over frame_alloc
    (memory_management/INVARIANTS.md); its objects are aligned to
    their class size. memory_management/kstack.c: the stack pool is
    carved from the boot allocator before boot_mem_release and a
    stack is handed to at most one live thread at a time, under a
    core lock.
  threads/thread_alloc.c. thread_alloc returns a zeroed record (every
    word 0 but ts, stack and tid: BLOCKED, on no queue, list or chain,
    the initial state of thread.lean, wakelist.lean, runqueue.lean
    and turnstile.lean) that no other CPU can name until its creator
    publishes it, taking core locks only, and panics rather than
    return nothing. thread_exit pushes the running thread on the
    zombie list with interrupts masked and calls schedule(SCHED_BLOCK);
    the reaper recycles a zombie only after loading its state as
    BLOCKED with acquire, which (scheduler/loop.lean, late
    publication) is after its final switch completed; the record is
    then zeroed and cached, and its memory is touched by no one else.
    The idle thread is the record in the CCB, written by sched_init on
    the CPU running it before it takes interrupts.
  hal/smp.c, smp_online. Returns the number of CPUs that have reached
    ap_start, with an acquire load; it only grows. The scheduler's
    steal rounds (scheduler/loop.c, from loop.lean) are bounded by it
    and index queues modulo it.
  Per-CPU base (hal/cpu_prims.h cpu_set_percpu_base,
    threads/thread_prims.h cpu_id). Writing IA32_GS_BASE makes %gs:0
    read the first word of the CPU control block; loading the GS
    selector clears it, so the base is set after gdt_init. cpu_id() is
    that word, this CPU's index.
  hal/trap.c. A registered handler for a vector runs on the
    interrupted context with interrupts masked, exactly once per
    delivery, with the frame entry.S built.
