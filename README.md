This is a formally verified, Linux-binary-compatible, cleanroom
implementation of a UNIX-like operating system. We start with
human-readable text, throughout. Inspiration drawn from a lifetime
of experience with building large, hard-to-qualify systems such
as operating system kernels, virtual machine monitors, JIT
compilers and runtimes, and the like.

We make a few simplifying assumptions due to the novelty of our
build environment. We only support x86\_64, arm, and riscv.

Map of the source tree:

```
   INVARIANTS.md
   arch/
      x86_64/
        boot/
      arm/
      riscv/
   concurrency/
   threads/
   scheduler/
   memory_management/
      page_alloc/
      slab_alloc/
   vm/
   files/
   network/

```
