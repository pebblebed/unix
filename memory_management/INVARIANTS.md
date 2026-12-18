Memory management: the boot allocator, the page frame allocator, a
frame's share count and the slab. Written in the three-part form of
the root INVARIANTS.md. The frame allocator, the share count, the
boot population and the slab are emitted from Lean; the multiboot
parsing, allocator storage and poison checks are trusted C.


Definitions
-----------

frame_reclaim (PEB-1208) is a thread-context caller of the file cache.
proc_fault calls it after a failed attempt. FUSE buffered reads
(including exec) call it on local allocation failure. Exec also
checks for pressure before staging, image and stack allocations.
The caller passes its allocation threshold. Buffered FUSE reads
leave twice USER_FRAME_RESERVE free so a following fork can take
page tables and still fault in private copies. Faults and exec
use USER_FRAME_RESERVE. These unlocked counts are advisory.
Each caller holds no locks or fork reservations. A call consumes
at most files/reclaim.lean's budget of candidates. frame_lock
protects the archive and FUSE queues alongside the free list.
Global scans switch queues on empty. A buffered read instead
supplies its pinned FUSE node and scans only that node. An empty
or unsuccessful scan lets the reader bypass the cache.
No object lookup, sweep, reference drop or allocation runs under this
queue critical section. frame_alloc itself never enters reclaim.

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
half: an image's, a stack's, a fork's copy, an anonymous page once
written; proc/), FRAME_OWNER_ZERO (the one zero frame, the kernel's,
which every zero page maps: vm/space.c; PLAN.md, m5), FRAME_OWNER_EXEC
(a thread's exec buffer, threads/thread_alloc.c), FRAME_OWNER_FPU (a
thread's floating-point save area, threads/thread_alloc.c),
FRAME_OWNER_KSTACK (a page of a kernel stack, vm/kstack.c),
FRAME_OWNER_PIPE (a pipe's ring, files/pipe_alloc.c),
FRAME_OWNER_FDT (a page of a descriptor table, files/fd_alloc.c),
FRAME_OWNER_VIRTIO (an area or a buffer of a virtqueue, which the
device reads and writes by its physical address, devices/virtio/
virtq_glue.c),
FRAME_OWNER_TMPFS (a page of a tmpfs file's bytes) and
FRAME_OWNER_TMPFS_INDEX (a frame of a tmpfs file's index of its
pages; both files/tmpfs_pages.c through files/tmpfs.c's
tmpfs_frame_new, given back at a truncation or when the file's last
name and last reference are gone) and
FRAME_OWNER_STAGE (a pipe write's stage, taken by files/rw.c's
vfs_write_user before its first copy and given back on its one way
out, so held by a thread only inside one write); in the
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

On the slab's callers: kfree is not handed a pointer that is not the
caller's own object and lies in an object another thread holds (a
free of storage reallocated to another holder, a stray pointer into
live storage). The slab's proof is of runs that never do that at the
step that enters kfree's section (slab_alloc/slab_step.lean,
`Allowed`); every other bad pointer is the slab's to catch
(Guarantees, "Slab"). A holder may write its object at will. Every
caller is trusted C or emitted C whose own proof does not yet name
its objects.


Guarantees
----------

One owner per frame (frame_c.lean, one_owner). A frame with a nonzero
owner tag is on no free list, and the tag names exactly one holder:
in the test program the CPU whose thread the tag is, which holds the
frame in its `held` record or is between the owner store of its
allocation and the return. frame_alloc hands out a frame only from
the list and marks it before releasing the lock; frame_free takes
back only a frame whose owner is nonzero and clears the owner before
pushing it.

Freed once (frame_c.lean, freed_once). The free list has no repeats and
its members have owner 0, so a frame on the list cannot be freed
again until it has been allocated. In the C, frame_free of a frame
with owner 0 panics (frame_prims.h).

Poisoning (boot option `poison=1`). The boot CPU sets mem_poison_on
once before boot_mem_release. Both the initial handover and the last
frame_drop go through frame_free. After checking ownership under
frame_lock, frame_free fills the entire page with 0x6b before
publishing it. A new slab frame starts with each slot poisoned after
its eight-byte link. Under slab_lock, kfree restores those same bytes
only after all pointer checks pass. Returning the frame poisons its
links too.

After dropping its lock and before returning to the caller, each
allocator checks the free pattern and stops at the first changed
byte. A free slab link belongs to the list and escapes this check.
The new holder fills the whole page or size class, link included,
with 0x5a. Neither pattern is a promise of zeroed storage. With the
option off, each hook tests the flag and leaves storage untouched.

The count is the list (frame_c.lean, frames, last conjunct). frame_nfree
is the length of the free list whenever no CPU is between a head store
and the count store that follows it, two instructions under the lock.

These three are carried to the LENDING bodies too (PEB-1099, S4b;
page_alloc/frame_lend.lean, `one_owner_lend`, `freed_once_lend`,
`frames_lend`, of the program with the lending acquire and release
inlined), under sequential consistency only: the x86-TSO theorems
stay of the present bodies (PEB-1125, part 2). The slab's eight
(slab_alloc/slab_thm.lean, from `objects_disjoint` to
`section_bounded`) are carried so too, by slab_alloc/slab_lend.lean
(`objects_disjoint_lend` and the rest). SINCE THE LENDING SWITCH
(PEB-1099, S5, 2026-12-04) THE LENDING BODIES ARE THE KERNEL'S
LOCK: the `_lend` forms are the theorems of what the kernel links
(Guarantees.lean cites them), and frame_c.lean's, slab_thm.lean's,
frame_tso.lean's and slab_tso.lean's are of the previous lock's
bodies, a model. Of the kernel's frame allocator and slab with
their lock inlined there is sequential consistency only
(concurrency/INVARIANTS.md, "The adaptive lock's contract", WHAT
THE SWITCH WEAKENS, (1)). The slab's section bound is of the
slab's own instructions and none of the lock's, with either
bodies.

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

Boot population (boot_alloc.lean -> boot_alloc.c, emitted;
boot_alloc_inv.lean has the theorems, of one CPU: the boot CPU,
after frame_init and sched_init and before smp_start). Every usable
page of the map above 1 MB and below PHYSMAP_MAX that is not in
[KERNEL_LMA, the bump), which holds the kernel image and every boot
allocation, and not a page of the boot loader's first module is
freed exactly once. Proved, whatever the map's entries and the
module's range are:

  the recorded regions are non-empty, page-aligned, inside
    [1 MB, PHYSMAP_MAX), below the frame table's end, at most
    BOOT_MAX_REGIONS, apart from one another and from the module
    (`regions_ok`); an entry that overlaps a recorded region stops
    the kernel, which the trusted C before it did not: it would have
    freed the frames twice;
  the bump is at or above KERNEL_LMA, page-aligned and inside one
    region to that region's end (`bump_inside`); an allocation is
    whole pages from the bump, made before any page is freed
    (`bump_grant`), and after the release one that asks for a page
    stops the kernel (`late_empty`);
  no page is freed twice (`freed_once`); a freed page is a
    page-aligned address of a region, so not of the module, outside
    [KERNEL_LMA, the bump) and inside the frame table
    (`freed_usable`); once the release is done every such page has
    been freed (`release_complete`).

The module's pages (boot_module reports the range, page-aligned) are
in no region, so they are never handed out and never freed: the
archive is read in place for the kernel's life. The frame table is
the boot allocator's first and last allocation but for what the
kernel asks before boot_mem_release. Pages between the image's end
and a module that does not start there are in [KERNEL_LMA, the bump)
when the bump starts past the module, and are neither allocated nor
freed. Taken as given: the order of the calls (start_kernel's), that
the image's end passed to boot_bump_init is page-aligned and at or
above KERNEL_LMA, no wrap of the map's sums, and that
boot_frame_release is frame_free of the page's frame (boot_map.c and
boot_alloc_prims.h, trusted: arch/x86_64/INVARIANTS.md).

Slab (slab_alloc/slab.lean, emitted as slab.c; slab_thm.lean has the
theorems, of the program with the adaptive lock's real bodies for
any number of CPUs, of every state reached by steps the callers'
discipline allows: "Relies"). kmalloc returns storage of at least the
size asked, of one of eight power-of-two classes from 16 to
KMALLOC_MAX bytes, at a multiple of its class size from the start of
a frame (so a 256-byte record is 256-aligned) and whole inside that
frame (`object_placed`, `object_fitsA`). No two objects in hands
overlap (`objects_disjoint`): an object is not handed out again
until it is freed. Sizes of 0 and above KMALLOC_MAX return NULL:
whole frames come from frame_alloc.

The slab's bookkeeping is the first word of each free object, a
list of frames per class, and four words for each frame in a table
of its own beside the frame table (slab_table.c: a frame's free
objects, how many of its objects are out, its two neighbours on its
class's list; 32 bytes a frame of memory, under one percent; the
frame's class is the frame table's aux word). With no thread inside
the lists they are in order (`lists_ok`, `Stable`): every frame
whose owner word is the slab's has a class, its free list is a chain
of distinct slots of it, each slot is free or in exactly one hand,
the count is the slots out, and a class's list is exactly its frames
with a free object. A holder writes its object at will; the slab
reads no word of an object in a hand.

kfree checks its pointer. A pointer into a frame the slab does not
own, a pointer that is not at an object's start, and an object
already free each reach slab_bad_free, which stops the kernel, with
no word written: the push is begun only with the caller's own object
(`wild_never_pushes`), and a caller's own object never reaches a bad
path (`own_never_bad`). The check for a second free walks the
frame's free list, at most FRAME_SIZE / 16 objects.

A frame goes back. When the last object of a frame is freed and
another frame of its class has a free object, the frame leaves the
class's list and is given to frame_free under the slab's lock; at
that step no hand holds an object of it (`frame_return_empty`). The
one frame a class keeps is so that an allocation and a free at a
boundary do not take and return a frame each time. The slab calls
neither frame_share nor frame_drop, so the share count's two words
of a slab frame stay equal and the slab is no party to "Share count"
above.

No two threads are inside the lists (`lock_exclusive`), and the
section is at most SLAB_MAX = 36 + 7 * (FRAME_SIZE / 16) model steps
of its own instructions (`section_boundedA`; of the program with the
real lock, `section_bounded`, counting the steps whose image under the
pc map moves, the lock's own stutters not counted), plus the frame
allocator's inside a grow or a return.

[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
Under x86-TSO (slab_alloc/slab_tso.lean, `slab_tso`,
`objects_disjoint_tso`, `lists_ok_tso`, `frame_return_empty_tso` and
the rest): the lists' words are plain stores under slab_lock, and the
one store outside it is a holder's to its own object, whose first
word the slab links free objects through; by the footprint form of
the data-race-freedom theorem for runs under a discipline
(model/DRFStep.lean) every state the program reaches under TSO by
allowed steps has, drained, a state reached under SC by allowed
steps, no two CPUs are in the section, a pending store to an
object's first word is the section's to an object in no other hand
or its holder's, and a CPU past the lock's compare-and-swap in kfree
has its last store to the object in memory.

Not proved: the simulation that joins the slab's one-step views of
frame_alloc and frame_free to frame.lean's program (so "a returned
frame is not returned again" is frame_c.lean's `freed_once`, not yet
this module's); assumed: what "Relies" says of callers, and
slab_prims.h (arch/x86_64/INVARIANTS.md).

Memory ordering. The allocator's words (the head, the links, the
owners, the count) are plain stores under frame_lock, read only under
it, so the data-race-freedom theorem carries frame.lean's theorems to
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
x86-TSO (page_alloc/frame_tso.lean, `frames_tso`, `one_owner_tso`,
`freed_once_tso`): every state the program reaches under TSO has,
with its store buffers drained, a state reached under SC, no two CPUs
are in the lock's section, and a CPU outside it has nothing buffered.
The one access outside the section is a frame's first owner mark (the
boot allocator's, the test's birth), an exchange, which drains; the
footprint leaves that word out until its thread is born, and the SC
invariant's `unborn` clause keeps every store of the section off
it.
