Virtual memory: generalized TLBs and the shootdown protocol; address
spaces, mappings and page tables when written. In the three-part form
of the root INVARIANTS.md. Today the directory is one proof-only model,
tlb.lean (PLAN.md item 9, theory first), and space.h, the root and CPU
set of a space as the HAL keeps them; the terms below are the model's
definitions. The HAL primitives it relies on exist
(arch/x86_64/hal/mmu.c, concurrency/xcall.c) and the kernel runs on
tables built to the model's rules; the vm code that performs map and
unmap against the model's steps is owed, emitted from Lean (PLAN.md,
item 9). Until then the only client of the primitives is the boot
exercise in arch/x86_64/boot/start.c, which performs one unmap by the
protocol on a page of the kernel virtual area.


Definitions
-----------

Page: a page frame, whether it holds a page table or data. Its entries
(`mem`) are its page-table words; a data page has none, because the
hardware never walks through a page at the bottom of the hierarchy,
which the model elides.

Path: the list of table indices of a walk from a root. Its head
selects the half: at or above SPLIT the kernel half, below it the user
half. The entry at a path is the word the walk of that path reads
last.

Root: a space's user half starts at its root page; the kernel half of
every space is the one shared page `kroot`, whose top-level entries
are written at boot and never again (x86_64: every root page carries
a copy of them, loaded by the HAL, so a kernel mapping change is a
write below the top level, visible through every root).

Generalized TLB: per CPU, the set of (path, page) pairs it may have
cached: leaf translations and paging-structure entries alike. The
hardware may add any pair it can derive by walking from the loaded
root, or from any pair already in the set, at any time; pairs leave
only by a flush, a root load (every non-global pair) or an eviction.
The set over-approximates the hardware: whatever a real TLB holds is
a subset of it.

Global pair: one whose path is in the kernel half. A root load keeps
it.

Owner: the kernel half, or a space's user half. An unmap belongs to
one owner; each owner has at most one in flight.

CPU set of a space: the CPUs that may hold its non-global pairs. A
CPU joins before loading the root and leaves after loading another;
an idle CPU keeps its last root and stays in the set. The kernel
half's set is every CPU that has loaded any root: `kernel_cpus`
(space.h), a bit per CPU set at its first space_switch and never
cleared; a space's own set is `struct space::cpus`.

Unmap: the operation on an entry at a path: clear the entry (the
subtree below it is now detached and owned by the operation), read
the owner's CPU set, flush each CPU in that snapshot at the path (the
initiator locally, others by cross-call), and when every one has
acknowledged, free the detached pages. Pages are zeroed before they
return to the allocator.

Status (ghost): a page is reachable (some walk from a root reaches
it), detached (by an in-flight unmap that still owes flushes) or free.
The vm layer keeps it in its mapping structures.


Relies
------

On the HAL (arch/<arch>/INVARIANTS.md), three primitives whose effect
is stated on the generalized TLB, never on instructions:

  tlb_flush_local(path). On return this CPU holds no pair whose path
    is a prefix of, equal to, or extends the given path. tlb.lean:
    `ack`, for the calling CPU. A flush of more is allowed (`evict`).
    x86_64: INVLPG of the page the path names.
  space_switch(S). tlb.lean's `join` then `load`: the CPU's membership
    in S's set is visible to every CPU before this CPU can derive
    anything from S's root, and the load drops every non-global pair.
    x86_64: a locked OR into the set, then MOV CR3.
  The initiator's entry write is visible to every CPU before it reads
    the CPU set (`unmap` before `snapshot`): a fence between them,
    tlb_unmap_fence. x86_64: MFENCE.
  An entry is written whole (pte_write): a walk on any CPU reads the
    old word or the new one, never a mixture.

On the cross-call facility (concurrency/xcall.c): a call to a CPU set
with XCALL_TLB_FLUSH runs tlb_flush_local on each member and returns
after every member has acknowledged, each acknowledgement after its
flush.

On the frame allocator (memory_management/INVARIANTS.md): a page the
vm layer receives is owned by it alone. The vm layer zeroes it before
it is a page of the model (a `free` page has no entries) and zeroes a
table page again before handing it back.


Guarantees
----------

The invariant (tlb.lean, `Inv`; preserved by every step, `inv_step`,
`inv_reach`). Every pair in a CPU's TLB is what the tables that CPU
has loaded say now, or its path extends the path of an in-flight
unmap that still owes this CPU a flush and its page is in that
unmap's detached subtree.

Agreement (`reachable_agrees`). A pair whose page is reachable is
what the loaded tables say: staleness is confined to detached pages.

A free page is in no TLB (`free_uncached`) and is the target of no
table entry (`free_unreferenced`).

Completion (`done_clean`). When an unmap's last pending CPU has
acknowledged, every page it detached is free, hence reachable through
no translation on any CPU and through no table: it may be handed to
the allocator. This is the TLB half of "no PTE or TLB reaches a frame
without a reference holding it" (PLAN.md, "Frame ownership").

Forest (`Inv`, the structural conjuncts). Every page has at most one
parent entry; roots have none; a reachable page's children are
reachable; a detached page's parent and children are detached by the
same operation; a free page has no parent and no entries.

Not yet here: address-space creation and destruction, permission bits
(a narrowing is an unmap to the model, and needs the same protocol),
copy-on-write, the relation of the emitted vm C to these steps, and
the TSO forms of the two orderings relied on above (PLAN.md, proof
backlog).
