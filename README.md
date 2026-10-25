This is a formally verified, Linux-binary-compatible, cleanroom
implementation of a UNIX-like operating system. We start with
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
  - Interrupts are threads, in the Solaris manner. Handlers are
    ordinary kernel code at high priority. Only a short, enumerated
    list of high-level handlers runs on the interrupted context.
    (concurrency/, arch/)
  - clone is the one creation primitive. Threads, address spaces and
    processes are separate entities; fork, vfork and pthread_create
    are clone with flags. (proc/, threads/)
  - Bounds are stated in symbolic constants bound per architecture,
    so proofs are parametric in the hardware. (arch/)

Map of the source tree:

```
   INVARIANTS.md         system-wide guarantees; the form every
                         INVARIANTS.md follows
   arch/
      INVARIANTS.md      the HAL contract every architecture meets
      x86_64/
        INVARIANTS.md    constant bindings and arch-specific facts
        boot/
        hal/
      aarch64/
      riscv/
   concurrency/          locks, interrupt levels, interrupt threads,
                         LOCKORDER
   threads/              the schedulable entity
   scheduler/
   proc/                 clone, thread groups, exec and binfmts
   syscall/              dispatch, argument checking, Linux ABI target
   time/                 tick, callouts, clocks; arch-independent half
                         of the timer interrupt
   memory_management/
      page_alloc/
      slab_alloc/
   vm/                   virtual memory: address spaces, mappings,
                         paging
   files/
   network/
   devices/
   test/                 QEMU boot tests; differential tests against
                         real Linux
   tools/                toolchain, QEMU runners
```

Each directory has an INVARIANTS.md that describes *what must be true*
of the modules in that directory, in three parts: Definitions, Relies
(what it assumes of the layers beneath, each of which must be some
other file's Guarantee), and Guarantees (what it promises to the layers
above). The tree of Relies and Guarantees is the dependency graph of
the kernel.
