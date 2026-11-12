Memory management: the boot allocator, the page frame allocator, a
frame's share count and the slab. Written in the three-part form of
the root INVARIANTS.md.


Definitions
-----------

Frame: one base page of physical memory, FRAME_SIZE (the
architecture's PAGE_SIZE) bytes at a FRAME_SIZE multiple, named by its
page frame number (its address shifted by FRAME_SHIFT) and
represented by its entry in the frame table, a `struct frame *`.
Frame 0 is no frame (FRAME_NONE, the null pointer). The allocator
deals in base pages only; a larger page is a run of them that a
client maps as one leaf (arch/INVARIANTS.md, "Pages").

Managed frame: a frame the boot allocator handed to the frame
allocator. Every managed frame is at every instant exactly one of
free (on the free list, owner 0) or owned (off the list, owner the
nonzero tag of its owner). An unmanaged frame (the kernel image, the
boot allocations, memory below 1 MB, holes, memory above the boot
mapping) has owner 0 and is on no list; the allocator never sees it.

Owner tag: a nonzero word naming who holds an owned frame. Until
memory objects exist (PLAN.md, "Frame ownership"), the tags are
FRAME_OWNER_BOOT (held by the boot allocator for the instant before it
frees the frame), FRAME_OWNER_SLAB (carved into objects by the slab),
FRAME_OWNER_TEST, FRAME_OWNER_PT (a page table of the kernel virtual
area, arch/x86_64/hal/mmu.c), FRAME_OWNER_USER (a page of a user
half: an image's, a stack's, a fork's copy; proc/), FRAME_OWNER_EXEC
(a thread's exec buffer, threads/thread_alloc.c), FRAME_OWNER_FPU (a
thread's floating-point save area, threads/thread_alloc.c) and
FRAME_OWNER_KSTACK (a page of a kernel stack, vm/kstack.c); in the
proof's test program a
tag is the thread id of the CPU holding the frame.

Reference: a hold on an owned frame. The holder of a frame from
frame_alloc holds one. A frame that copy-on-write maps in several
address spaces is held once by each mapping (vm/INVARIANTS.md,
"Copy-on-write"); until memory objects exist (PLAN.md, "Frame
ownership") the holders together stand for the owner, and the frame
goes back to the allocator when the last reference is given up. The
count is two words of the frame's table entry, `shared` and `dropped`,
each only ever incremented: the references to an owned frame number
1 + shared - dropped, and a free frame's two words are equal.

Direct map: every physical page below PHYSMAP_MAX at phys_to_virt of
its address (arch/x86_64/boot/layout.h), built by the HAL
(arch/x86_64/hal/mmu.c) before the boot allocator reads the memory
map and extended to the map's top before any page above 1 GB is
touched. The address every allocator here hands out is a direct-map
address; frame_of_virt inverts it.


Relies
------

On the boot loader: a multiboot1 information structure with a memory
map (or at least mem_upper) at the physical address passed to
start_kernel; type-1 entries are RAM the kernel may use. The kernel
image occupies [KERNEL_LMA, _kernel_end) of it (boot/kernel.ld).
The first module the loader lists (the initramfs, files/initramfs.c)
lies in RAM below PHYSMAP_MAX and its bytes stay where the loader put
them.

On the HAL (arch/INVARIANTS.md, "Kernel address layout"): the direct
map covers every frame the boot allocator reports, so a frame's
contents are reachable at frame_virt and no frame needs a mapping
made for it. On the HAL (arch/INVARIANTS.md, "Pages"): the base page
size, PAGE_SIZE, a power of two.

On the adaptive lock (concurrency/INVARIANTS.md): mutual exclusion,
through its specification (concurrency/adaptive_spec.lean): to the
frame allocator's proof the lock is a CAS loop on the owner word and
the exchange that frees it. frame_lock is taken only by a thread, so
the frame allocator and the slab run only after sched_init and never
in a stub or with interrupts masked.

On the scheduler: a thread that blocks on frame_lock or slab_lock is
woken (concurrency/INVARIANTS.md, "No lost wakeups").


Guarantees
----------

One owner per frame (frame.lean, one_owner). A frame with a nonzero
owner tag is on no free list, and the tag names exactly one holder:
in the test program the CPU whose thread the tag is, which holds the
frame in its `held` record or is between the owner store of its
allocation and the return. frame_alloc hands out a frame only from
the list and marks it before releasing the lock; frame_free takes
back only a frame whose owner is nonzero and clears the owner before
pushing it.

Freed once (frame.lean, freed_once). The free list has no repeats and
its members have owner 0, so a frame on the list cannot be freed
again until it has been allocated. In the C, frame_free of a frame
with owner 0 panics (frame_prims.h).

The count is the list (frame.lean, frames, last conjunct). frame_nfree
is the length of the free list whenever no CPU is between a head store
and the count store that follows it, two instructions under the lock.

Share count (page_alloc/share.lean -> share.c, emitted). frame_share
takes a reference and is called only by a holder of one; frame_drop
gives one up, and the call that gives up the last frees the frame;
frame_sole answers whether the caller's reference is the only one.
All three are atomic adds and loads with no lock, so a caller may
hold any. Proved of any number of CPUs holding, passing, sharing and
dropping references to the same frames under every interleaving, and
of every state x86-TSO reaches (the program has no plain store):

  the count is the references (`count_refs`): shared + 1 for a live
    frame is dropped plus the references held;
  no frame is freed while a reference to it is held (`held_live`),
    and the caller that reaches frame_free holds the only one
    (`freed_alone`): the last reference is given up exactly once;
  a frame_sole that reads the two words equal holds the only
    reference (`sole_sound`), and it stays the only one until that
    holder shares, since only a holder can;
  a free frame's two words are equal (`free_equal`), so the next
    owner's one reference counts as one.

Taken as given: that frame_alloc and frame_free are the allocator's
(the model has a ghost word for "allocated", taken by a
compare-and-swap and cleared by an exchange; frame.lean's theorems
are about that side), that a frame which was ever shared is given up
by frame_drop and never by frame_free directly, and no wrap of the
two words. A frame never shared is given up by either: its words are
equal and frame_drop frees it at once.

Boot population (boot_alloc.c, trusted). Every usable page of the map
above 1 MB and below PHYSMAP_MAX that is not the kernel image, a boot
allocation or a page of the boot loader's first module is freed
exactly once, by the boot CPU, after frame_init and sched_init and
before smp_start; the module's pages (boot_module reports the
range, page-aligned) are in no region, so they are never handed out
and never freed: the archive is read in place for the kernel's
life. The frame table is
the boot allocator's first and last allocation but for what the
kernel asks before boot_mem_release; after it, boot_alloc_pages
panics.

Slab (slab.c, trusted). kmalloc returns storage of at least the size
asked, aligned to its power-of-two class size (objects are carved
from offset 0 of a frame at class-size strides, so a 256-byte record
is 256-aligned), from a frame the slab owns, distinct from every
other outstanding object; kfree returns it to its size class. An
object is never split across frames; a frame's class is recorded in
its table entry, so kfree of a pointer outside a slab frame panics.
Sizes above KMALLOC_MAX return NULL: whole frames come from
frame_alloc.

Memory ordering. The allocator's words (the head, the links, the
owners, the count) are plain stores under frame_lock, read only under
it, so the data-race-freedom theorem carries frame.lean's theorems to
x86-TSO (page_alloc/frame_tso.lean, `frames_tso`, `one_owner_tso`,
`freed_once_tso`): every state the program reaches under TSO has,
with its store buffers drained, a state reached under SC, no two CPUs
are in the lock's section, and a CPU outside it has nothing buffered.
The one access outside the section is a frame's first owner mark (the
boot allocator's, the test's birth), an exchange, which drains; the
footprint leaves that word out until its thread is born, and the SC
invariant's `unborn` clause keeps every store of the section off
it.
