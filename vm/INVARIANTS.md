Virtual memory: generalized TLBs and the shootdown protocol; the
kernel virtual area's map and unmap, its region allocator and the
kernel stacks mapped in it; address spaces, made, mapped, unmapped,
shared copy-on-write and destroyed. In the three-part form of the root INVARIANTS.md. The directory is the
model, tlb.lean (PLAN.md item 9, theory first), whose terms are the
definitions below; space.h, the root and CPU set of a space as the
HAL keeps them; and kva.lean, the first emitted vm code: kva_map and
the batched kva_unmap_run on the kernel virtual area (kva.c), proved a
step-for-step refinement of the model (the "Kernel virtual area"
guarantee); and kva_region.lean, the area's region allocator
(kva_region.c), proved over its own lists (the "Region allocator"
guarantee). The
HAL primitives relied on are arch/x86_64/hal/mmu.c, and the
cross-call is concurrency/xcall.c, emitted from xcall2.lean; the
kernel runs on tables built to the model's rules. The one client so
far is the boot exercise in arch/x86_64/boot/start.c, which maps and
unmaps a page and a run of the area across four CPUs, and the kernel
stacks, each unmapped as one batch.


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

Permission (`Perm`): what a mapping allows: writing, executing, and
reading at all (`r`; `Perm.none`, with every bit clear, is a page kept
behind a word the walker treats as not present, mprotect's PROT_NONE,
PLAN.md decision 14). `le a b`: `a` allows nothing `b` does not.
Copy-on-write (SPACE_PROT_COW) is a code of the HAL's, not a
permission of the model's: to the walker and to `Perm` it is
read-only, and the software bit that marks it says only what a write
fault on the page is to do ("Copy-on-write", below). The
hardware caches no entry whose permission lacks `r` (`fill` asks it),
so every cached pair is readable (`Inv.cacheR`). A table entry is a
page and a permission (`mem`, `perm`); a
TLB pair is a path, a page and a permission (`cache`), and `tlb c p x`
is the pair's frame, whatever its permission. `grants x w`: the one
entry that maps `x` allows at least `w`.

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

Space (address space): a root page and its user half, the subtree
below the root's entries under SPLIT, with the CPU set above
(space.h: `root`, `cpus`, the root's frame), the lock that serialises
the user half's mappers (`lock`, class space) and the user half's
in-flight record (`op`: the frames its one batch has detached so far,
tlb.lean's detached status concrete). The kernel space's root is the
kernel's static root; every other space's root is a frame whose
kernel half is a copy of the kernel root's top-level entries, fixed
at boot, so a kernel mapping change is visible through every root.
tlb.lean's `root S` and `cpuset S`.

Unmap: the operation on an entry at a path: clear the entry (the
subtree below it is now detached and owned by the operation), read
the owner's CPU set, flush each CPU in that snapshot at the path (the
initiator locally, others by cross-call), and when every one has
acknowledged, free the detached pages. Pages are zeroed before they
return to the allocator.

Status (ghost): a page is reachable (some walk from a root reaches
it), detached (by an in-flight unmap that still owes flushes) or free.
The vm layer keeps it in its mapping structures: for the kernel
virtual area, reachable is an entry naming the frame, detached is the
in-flight record naming it (below), free is neither.

Kernel virtual area: the base pages (PAGE_SIZE) at [KVA_BASE, KVA_BASE + KVA_SIZE)
(arch/x86_64/boot/layout.h), mapped from arbitrary frames one page at
a time by kva_map and unmapped a run at a time by kva_unmap_run
(kva.h). A page of the
area has one owner: the holder of the run the region allocator handed
it out in (kva_region.h, below), who alone maps it and unmaps it
before freeing the run; or, in a slot arena's stretch (a run the
arena holds for good: the kernel stacks' and the descriptor tables'),
the holder of the slot it is in (slot_arena.h, below), who alone maps
it and unmaps it before freeing the slot. Two holders' slots do not
meet (`va_apart`), so a page has one such owner at a time. The mappers are serialised by kva_lock, an
adaptive lock
(concurrency/LOCKORDER, class kva), under which mmu_kpte makes the
area's tables. The in-flight record kva_op (kva_table.c) is the
frames the one batch of the kernel half in flight has detached so far,
kva_op.frame[0 .. kva_op.n), empty when there is none: the detached
status, concrete.


Relies
------

On the HAL (arch/<arch>/INVARIANTS.md), three primitives whose effect
is stated on the generalized TLB, never on instructions:

  tlb_flush_local(path). On return this CPU holds no pair whose path
    is a prefix of, equal to, or extends the given path. tlb.lean:
    `ack`, for the calling CPU. A flush of more is allowed (`evict`).
    x86_64: INVLPG of the page the path names.
  tlb_flush_local_run(va, n). The same for every page of the run:
    `ack` of an operation whose paths are the run's pages. x86_64: one
    INVLPG per page up to TLB_FLUSH_RUN_MAX, a full flush beyond.
  space_switch(S). tlb.lean's `join` then `load`: the CPU's membership
    in S's set is visible to every CPU before this CPU can derive
    anything from S's root, and the load drops every non-global pair.
    x86_64: a locked OR into the set, then MOV CR3. The load and the
    leave of the previous set are one step to this CPU's interrupt
    handlers, as they are one step of `load`: the switch masks
    itself (emitted, vm/space_switch.c; arch/x86_64/INVARIANTS.md
    has what its theorems rest on), so space_evict's handler finds
    a CPU inside no switch.
  The initiator's entry write is visible to every CPU before it reads
    the CPU set (`unmap` before `snapshot`): a fence between them,
    tlb_unmap_fence. x86_64: MFENCE.
  An entry is written whole (pte_write): a walk on any CPU reads the
    old word or the new one, never a mixture.
  mmu_root_init(root). The page becomes a root: its user half empty,
    its kernel half the kernel root's top-level entries. x86_64: a
    copy of entries 256..511, which are never written after boot.
  mmu_upte(S, va). The leaf entry of user page va in S, the tables
    above it made from zeroed frames if absent, under S's lock. To
    the model, S's user half is one table below its root (as the
    area is one table below the kernel root, kva.lean): the entry of
    page va of S. The tables it makes are freed by stage C, and
    one by one when empty by the trim ("Empty tables", below).
    It is the emitted code's alone (space_vm.c), and by the time it
    is called the tables are there: the page is mapped, or its
    mapper reserved them (space_reserve). So it makes none on any
    path from user space, and its panic for want of a frame is not
    reached from there (PLAN.md, m3).
  A space's tables: who makes them, who frees them. Made by
    space_reserve alone on a program's behalf (the HAL's
    mmu_upte_make: every frame taken before any entry is written,
    so a failure makes nothing and keeps nothing), before the
    pages are mapped; by mmu_upte itself only for the boot
    exercise's own maps. Freed by the destroy
    (space_half_free), all at once, and by the trim, a table that
    holds no entry at a time (space_trim, emitted; "Empty tables",
    below; until PLAN.md's m3b by the destroy alone, and a table
    whose last page was unmapped stayed, empty, until then). The
    detach itself is trusted: mmu_utables_detach reads every word
    of a table and clears the entry above it only if all are zero,
    so an entry of any kind keeps its table, an untouched page's
    and a page's kept with no access among them. Asking makes none:
    space_lookup, space_next_mapped, space_fault, the fork's read
    and the range calls above them (munmap, mprotect, madvise)
    read by mmu_upte_look and mmu_upte_seek, which write nothing
    and answer "not mapped" at the first absent table. Trusted C
    (arch/x86_64/INVARIANTS.md, "hal/mmu.c", "vm/space.c",
    "vm/space_prims.h"); to the proofs the half is one table, which
    the trim detaches and frees and a reserve makes again ("Not yet
    here", below, for what that leaves).
  space_switch keeps struct space::cpus as the model's sets: CPU c's
    bit is set in S's mask when c has loaded S or is joining it, and
    in no other mask, which is what the ghost words `cr3` and
    `joined` of space.lean say, and what xcall2 reads for the flush.

On the cross-call facility (concurrency/xcall.c): a call to a CPU set
with XCALL_TLB_FLUSH (xcall2, the run's base and length) runs
tlb_flush_local_run on each member and returns after every member has
acknowledged, each acknowledgement after its flush (proved of the
protocol: concurrency/xcall2.lean, run_owed and wait_covers; that the
handler is the flush is xcall_handlers.c, trusted). For a space, the
set is its mask read after the fence: tlb.lean's `snapshot` then the
members' `ack`s. An initiator holds no core lock
(concurrency/INVARIANTS.md, "Cross-calls"): vm issues its cross-calls
under kva or a space's lock, both adaptive and so never taken under a
core lock, and space_evict's under no lock at all, from a thread.

On the share count (memory_management/INVARIANTS.md, "Share count"):
the count of a frame is the references held, the last frame_drop
frees it, and a frame_sole that says yes holds the only reference
until its holder shares.

On the frame allocator (memory_management/INVARIANTS.md): a page the
vm layer receives is owned by it alone. The vm layer zeroes it before
it is a page of the model (a `free` page has no entries) and zeroes a
table page again before handing it back.

On the adaptive lock through its specification
(concurrency/adaptive_spec.lean): kva.lean's proofs are over the
program with the abstract bodies and read off the program with the
real ones. Carried to the LENDING bodies too (PEB-1099, S4b), under
sequential consistency only, the x86-TSO theorems staying of the
present bodies (PEB-1125, part 2): kva_lend.lean has kva_c.lean's
theorems, space_lend.lean space_c.lean's and cow_lend.lean
cow_ref.lean's, each of the program with the lending acquire and
release inlined, in the same statements with the lending contract's
map for the present one (`unmap_clean_lend`, `destroy_clean_lend`,
`trim_clean_lend`, `narrow_clean_lend`, `count_mappings_lend`,
`writable_single_lend`, `mapped_live_lend`, `ref_live_lend`,
`writable_kept_lend`), and cow_tlb_lend.lean cow_ref_tlb.lean's
(`share_clean_lend`). SINCE THE LENDING SWITCH (PEB-1099, S5,
2026-12-04) THE LENDING BODIES ARE THE KERNEL'S LOCK: the `_lend`
forms are the theorems of what the kernel links (Guarantees.lean
cites space_lend.lean's), and kva_c.lean's, space_c.lean's and
cow_ref.lean's, with every x86-TSO theorem over them (kva_tso,
kva_walk_tso, space_tso, space_walk_tso, cow_ref_tso), are of the
previous lock's bodies, a model. Of the kernel's map, spaces and
copy-on-write with their lock inlined there is sequential
consistency only (concurrency/INVARIANTS.md, "The adaptive lock's
contract", WHAT THE SWITCH WEAKENS, (1)).
On the boot CPU before any other CPU runs, its idle
context takes adaptive locks uncontended (concurrency/INVARIANTS.md,
"Who holds what"): kstack_init maps the first stacks this way, as
thread_cache_init makes the first thread records.

On the core lock (concurrency/corelock.lean): kva_region.lean inlines
its program with `call` and re-proves its tickets for the instance
kva_region_lock, as scheduler/runqueue2.lean does; and on
arch/x86_64/INVARIANTS.md, "vm/kva_region_prims.h", for the storage,
its start and the bad paths. slot_arena.lean likewise, for an arena's
own lock (`a->lock`), and on arch/x86_64/INVARIANTS.md,
"vm/slot_arena_table.c", for an instance's setup, its fill and the
bad path.

On the HAL's area primitives (arch/x86_64/INVARIANTS.md, "hal/mmu.c",
"vm/kva_prims.h"): mmu_kpte(va) returns the leaf entry of page va,
making the tables above it, which are never freed; kva_word and
kva_frame are an encoding of a present entry and its inverse, so the
model may name an entry by its page and a present word by its frame;
the emitted entry store is one aligned store.


Guarantees
----------

The invariant (tlb.lean, `Inv`; preserved by every step, `inv_step`,
`inv_reach`). Every pair in a CPU's TLB is what the tables that CPU
has loaded say now, or its path extends the path of an in-flight
unmap that still owes this CPU a flush and its page is in that
unmap's detached subtree. And every cached permission is granted by
the entry that maps the pair's page (`permOK`), or the path is covered
by an in-flight operation of the owner of the path in the CPU's loaded
space that still owes this CPU a flush: a permission is stale only
where an operation says so.

Agreement (`reachable_agrees`). A pair whose page is reachable is
what the loaded tables say: staleness is confined to detached pages.

A free page is in no TLB (`free_uncached`) and is the target of no
table entry (`free_unreferenced`).

Completion (`done_clean`). When an unmap's last pending CPU has
acknowledged, every page it detached is free, hence reachable through
no translation on any CPU and through no table: it may be handed to
the allocator. This is the TLB half of "no PTE or TLB reaches a frame
without a reference holding it" (PLAN.md, "Frame ownership").

Narrowing (`narrow`, `narrow_done_clean`, `done_perm_clean`). To
narrow an entry is to write its word with a smaller permission and the
same page; it runs the unmap's protocol: the operation is new or the
owner's own still in its written phase and grows by the entry's path,
then the snapshot, each member's `ack`, `done`. Until `done` a CPU may
hold the old permission at that path (and only there: the pairs the
step makes stale are those for the entry's page, which the CPU reached
through that entry). When the operation completes, every pair a CPU
holds at a path it owns through that operation's owner is granted by
the tables (`done_perm_clean`); in particular the table still holds the
narrowed word and no such CPU holds a pair for the page with a
permission the word does not allow (`narrow_done_clean`); narrowed to
`Perm.none`, no pair at all, every cached pair being readable. The
invariant does not need the new permission to be smaller: the step is
the protocol for any change that takes a right away.

Widening (`widen`, `widen_noflush`). Writing a word with a larger
permission and the same page opens no operation and flushes nothing:
every cached permission is still granted. A CPU holding the smaller
permission faults and refills; from `Perm.none` nothing is held at
all. A change that takes one right away and gives another is a
narrowing followed by a widening.

Forest (`Inv`, the structural conjuncts). Every page has at most one
parent entry; roots have none; a reachable page's children are
reachable; a detached page's parent and children are detached by the
same operation; a free page has no parent and no entries.

Kernel virtual area (kva.lean; the C is kva.c). kva_map writes the
entry of an unmapped page to name the caller's frame, with no flush;
kva_unmap_run(va, n) clears the entries of the n mapped pages from va
one by one, each frame recorded as detached before its clear, then
fences, reads kernel_cpus, flushes the run on every member by one
cross-call, empties the record, and returns the frames as a chain
through frame->vnext, last page first; both under kva_lock; n at most
KVA_RUN_MAX. Proved: (1) over the program with the lock's
specification inlined, a run's frames are held by its owner or mapped
at their pages and by no other, the bad paths (mapping a mapped page,
unmapping an unmapped one, a batch longer than the record) are dead in
the test program, and at most one batch is in flight (`Inv`,
`inv_step`). (2) The program refines the machine: a program state read
as a machine state (`Abs`: the area's entries as one table below the
kernel root, the statuses as above, the operation's paths off the
cleared count and its phase off the pc of the CPU in the batch), every
instruction is a stutter or a run of tlb.lean's steps (`sim`): the
entry write is `map`, each clear `unmap` (the first opens the
operation, the rest grow it), the set's load `snapshot`, the
cross-call every CPU's `ack`, the record's clear `done`. (3) Along
every trace of the program and the hardware's fills and evictions
together, the machine's invariant holds (`creachC_inv`), the program
is never asked for a step the machine forbids (`creachC_sim`), and
when kva_unmap_run returns, every frame of the run is in no CPU's TLB
and in no table and the chain from its result is exactly those frames
(`unmap_clean_c`, read off the concrete program through the lock's
refinement map). Memory ordering: the record and the links are
accessed under kva_lock alone and are plain C assignments (the C
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
spells them as the proof uses them). Under x86-TSO, vm/kva_tso.lean
applies the data-race-freedom theorem (model/DRF.lean, `drf_tso`) to
the concrete program: the section is every pc from the first
instruction after the acquire to the release's read-modify-write, the
protected words are `pte`, `opframe`, `opn` and `next`, and the lock's
mutual exclusion is the hypothesis, read off the SC invariant through
the refinement map. Every TSO-reachable state then has an SC-reachable
view, memory with the buffers drained, so every theorem above holds of
it, `unmap_clean_c` included (`unmap_clean_tso`); no two CPUs are in
the section, and a CPU outside it has nothing buffered. What the
theorem does not cover is the page walker: it reads `pte` from
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
memory, `T.g`, not from the view. That is kva_walk_tso.lean
(2026-11-11): the program on x86-TSO, the hardware filling from
memory with the buffers as they are, and tlb.lean's machine beside
them, its tables memory itself (`walk_mem`). A table write is the
machine's map or unmap when its store leaves the buffer; the
snapshot and the cross-call's flushes are executed with nothing
pending (`sync`), the fence before them having drained every clear;
the machine's invariant holds along every such trace (`treach_inv`),
no step is stuck (`treach_step`, `treach_flush`), and
`unmap_clean_walk` is unmap_clean_c of it: the frames a run returns
are in no TLB and in no table of memory. It relies on three lines
about the walker in arch/x86_64/INVARIANTS.md ("Page walks and the
store buffer"), new and not yet checked: a walk reads memory, not
another CPU's buffer, nor its own, and writes nothing but accessed
and dirty bits of an entry it found present. The same holds for a
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
space's user half (space_walk_tso.lean, 2026-11-12:
`unmap_clean_walk`, `destroy_clean_walk`, `narrow_clean_walk`, each
vm/space_sim.lean's theorem along a trace in which the hardware
fills from memory with the buffers as they are; the switch's `cr3`
is a plain store of a ghost word there, so the trace's machine
changes space when it drains). Owed: the mapping CPU's own walk if
the second line is false.

Kernel stacks (kstack.c, trusted). A kernel stack is KSTACK_PAGES
frames mapped at consecutive pages of a slot of KSTACK_PAGES + 1 pages
of the stacks' slot arena (below), the slot's lowest page left
unmapped as the guard: an overrun faults in the guard page, and the fault, unable to
push its frame on the faulting stack, becomes a double fault on the
CPU's reserved stack (arch/x86_64/INVARIANTS.md, "hal/gdt.c"), fatal
and printed. kstack_alloc hands out a stack no live thread has, from
a cache under the core lock kstack, so it never blocks, and maps a new
one when the cache is empty and the caller is a thread: a slot
taken from the arena (none: no stack, as when memory is short), a
frame written to zero and then mapped at each page above the guard
(kva_map), so a stack holds nothing of its frames' last owners
(the allocator does not zero; a stack is written only as deep as
its thread's calls reach; and old program text left under a stack
costs every store to that page on a machine emulated by
translation, Linear PEB-1168); a frame not to
be had unmaps the pages mapped so far as one batch, returns their
frames zeroed and the slot. kstack_free unmaps a stack no thread will
run on again as one batch through kva_unmap_run, one shootdown for
the stack, so every frame returned to the allocator is in no TLB and
no table, returns the frames zeroed, and then the slot, whose number
it reads off the address ((base - PAGE_SIZE - arena base) / slot size
+ 1, a panic for an address that is not a slot's stack). A stack is
never handed to a device and its address is never translated to a
physical one. kstack_init makes the arena, kstack_slots =
thread_cap + KSTACK_BOOT slots (the boot's cap on threads,
threads/INVARIANTS.md, "Threads are capped"; the count is fixed
there and never written again) over one stretch taken from the
region allocator and never given back, and fills the cache with
KSTACK_BOOT stacks, before any creator exists.

Region allocator (kva_region.lean -> kva_region.c, emitted; the
storage and kva_region_init are kva_region_table.c and the bad paths
kva_region_prims.h, trusted). The free extents are a chain of
records from kva_region_head in address order; the outstanding runs
are those kva_alloc has handed out and kva_free has not taken back.
Proved of any number of CPUs allocating and freeing under every
interleaving, from zeroed memory, the boot CPU donating the records
and freeing the whole area as its first run (kva_region_step.lean;
under x86-TSO, kva_region_tso.lean, by drf_tso):

  no two outstanding runs overlap (`runs_disjoint`), and each is a
    page-aligned run of the area of at least a page (`run_in_area`);
  whenever no CPU is inside a section, the free extents are runs of
    the area in address order, each ending strictly below the next,
    so no two overlap and no two are adjacent, at most KVA_EXTENTS
    of them, and no outstanding run meets one (`extents_merged`);
  a run freed while the pool has a record is inside one free extent
    when its kva_free reaches the release (`free_merges`); with the
    clause above, that is the merge with its neighbours;
  no two CPUs are inside a section (`lock_exclusive`), and a section
    is at most KVAREGION_MAX = 30 + 7 * KVA_EXTENTS model steps,
    seven for each extent a walk passes (`section_bounded`);
  on the runs the C makes, in which no CPU returns from
    kva_region_bad_pool (kva_region_count.lean, `CReach`):
    whenever no CPU is inside a section, kva_region_free_pages is
    the sum of the free extents' pages (`count_is_sum`); a CPU
    inside one reaches its release with that so again
    (`count_in_section`); and kva_alloc's subtraction from the count
    is of a smaller from a larger, so it does not wrap
    (`count_no_wrap`); and the same under x86-TSO, of the drained
    memory, and of memory itself when no CPU is inside a section
    (kva_region_count_tso.lean: `count_is_sum_tso`,
    `count_is_sum_mem`, `count_in_section_tso`, `count_no_wrap_tso`);
  on the runs in the boot's order with at most KVA_EXTENTS runs out
    at once (kva_region_pool.lean, `BReach`: every record donated
    before the area is freed, which is kva_region_init's order; a
    CPU of the model holds one run, so its CPUs are the runs that
    can be out): no CPU is ever at kva_region_bad_pool, a free
    never finds the pool empty (`pool_never_empty`), so these runs
    are among the C's (`BReach.creach`); whenever no CPU is inside
    a section, every address of the area is in a free extent or in
    an outstanding run (`area_covered`: with the disjointness
    above, the two are a partition of the area), and the free
    extents are at most the runs that can be out and one
    (`extents_le_runs`).

kva_alloc is first fit by address. kva_free takes back exactly an
outstanding run: its checks of the argument and of the two
neighbours panic, on paths the proof shows dead for callers that ask
for at least a page and return exactly what they were handed
(`bad_dead`). Records are a static pool of KVA_EXTENTS. A free
that touches neither neighbour takes a record, and with none left
it panics; that path is dead while at most KVA_EXTENTS runs are out
(`pool_never_empty`): a free extent that is not the last is followed
at once by a run that is out, so the extents are at most the runs
and one, and the run being freed is not yet among them. With 256
records it was not dead: a user program that made 285 processes and
had them exit reached the panic (PLAN.md, c20; user/t_region.c,
the regression, in test/diff). The model's own runs at large still
reach the path (more CPUs than records, or the area freed before
the records are donated) and let it fall through with the run in
neither the list nor anyone's hands, the count then overstating the
free list by the pages dropped, which is why the count's theorems
are of the C's runs. Not proved: that the count is at most
KVA_PAGES (it follows from the cover and the disjointness, and is
not derived), so that kva_free's addition to it does not wrap.

The runs out at once, by reading the callers (trusted C; the bound
is KVA_RUNS_MAX in kva_region.h, and KVA_EXTENTS is one more). A
run is out from its kva_alloc's call to its kva_free's return.
Since PLAN.md's v6b the kernel stacks and the descriptor tables are
slots of two slot arenas (below) and take no run of their own: each
arena is one run, its stretch, taken at boot and never freed.
  The two stretches: the stacks' (kstack_init, kstack_slots =
    thread_cap + KSTACK_BOOT slots of KSTACK_PAGES + 1 pages) and
    the descriptor tables' full storages' (fdtable_init,
    fdtable_slots = thread_cap + 1 slots of FDS_PAGES pages;
    PLAN.md, c26b: a table and a storage of FD_SMALL slots are the
    slab's), both on the boot CPU after kva_region_init and
    thread_cap_init and before any stack or table is made. The
    counts are sized at boot from the cap; an arena's next[] and
    in[] are static arrays of the most a count can be
    (KSTACK_SLOTS_MAX, FDT_SLOTS_MAX: the cap at THREADS_MAX), and
    each init panics on a cap of 0 or past THREADS_MAX, so a count
    is within its arrays. That is the one place a cap past the
    compile-time maximum would be unsound, and the boot refuses it.
  The rest, KVA_RUNS_BOOT = 8 at most: the IOAPIC's page
    (arch/x86_64/hal/ioapic.c), the network and block BARs
    (devices/virtio/virtio_pci.c, one run per device of at most
    VIRTIO_BAR_PAGES_MAX pages), all permanent, and the boot tests
    (arch/x86_64/boot/start.c: four at once and then one in the
    region selftest, the slot arena selftest's stretch, one in each
    of the batch and shootdown selftests), one after another in the
    vmtest thread, so fewer than eight at once.
The slots out at once, by the same reading. A slot is out from its
slot_arena_alloc's return to its slot_arena_free's call; an arena
with none free answers SLOT_NONE, which the callers answer as no
memory, so a count past the slots is a refusal and not a fault.
  Stacks (kstack.c): at most kstack_slots. kstack_init makes
    KSTACK_BOOT. After it a stack is made only by kstack_alloc on
    an empty cache, whose callers are thread_unit_new
    (threads/thread_alloc_unit.c) and the boot's stack selftest.
    thread_unit_new is called by thread_alloc alone once the boot
    has filled the unit cache, after thread_live_take has given the
    caller one of the thread_cap places and the unit cache was
    found empty (threads/thread_alloc_cap.lean: the places taken
    are at most the cap, whatever it is); every unit then in being
    is a live thread's or in the hands of such a caller, each with
    a place of its own, so the units, and the stacks made for them,
    are at most thread_cap. A unit keeps its stack for good (thread_free
    pushes the unit on its cache); kstack_free is called only for a
    unit that could not be completed, and by the selftest.
  Descriptor tables (files/fd_alloc.c): at most fdtable_slots, and
    so at most fdtable_slots full storages out, a table having one storage
    (its growth takes the full one while its own is the slab's and
    frees that after; a grown table's copy takes one for the new
    table).
    fdtable_new is called by fdtable_copy in clone (proc/proc.c,
    do_clone), after thread_alloc has given the new thread its
    place; by proc_start_init, once; and by vfs_bare_init, once,
    for the table the bare threads share. A process's table is
    freed by its last thread's exit (fdtable_put), while that
    thread still has its place; a table clone could not use is
    freed there before the place is given back. init's table is
    made before init's thread has its place, when the only other
    table is the bare threads'.
So KVA_RUNS_MAX = KVA_RUNS_BOOT + 2 = 10 and KVA_EXTENTS = 11, where
they were 2097 and 2098 while every stack and table was a run (c20).
What this costs is the section: the pool's size is the bound on the
list a section walks, KVAREGION_MAX = 30 + 7 * KVA_EXTENTS model
steps with preemption off (a core lock; interrupts stay on:
arch/x86_64/INVARIANTS.md, "Constants", has the numbers and what
cites them). The
allocator holds and touches addresses only: its caller maps and
unmaps. Under the core lock kvaregion, so it never blocks and may be
called from idle.

Slot arena (slot_arena.lean -> slot_arena.c, emitted; an instance's
setup and fill are slot_arena_table.c and the bad path
slot_arena_prims.h, trusted; PLAN.md, v6a). An arena is a stretch of
the area of count slots of size bytes from base, slot i (1 to count)
at base + (i - 1) * size; the free slots are a list from a->head
through the index array a->next, a->in[i] 1 while slot i is on it;
all of it under the arena's core lock (class slotarena). Proved of
any number of CPUs taking and freeing slots under every interleaving,
from zeroed memory, the slots given to the arena one at a time by
the fill (each once, a ghost word, as slot_arena_init frees each
slot once), for every instance, base, size and count all parameters
(slot_arena_step.lean; under x86-TSO, slot_arena_tso.lean, by
drf_tso):

  a slot is out in at most one hand, whoever is inside a section
    (`slot_once`), and a slot out is a slot of the arena
    (`held_slot`);
  whenever no CPU is inside a section's body, the free slots are a
    chain from a->head with no repeats, each a slot of the arena;
    a slot of the arena is marked in exactly when it is on the
    list; no slot out is on it; and a slot of the arena the fill
    has given and the list does not hold is out (`arena_ok`): the
    list holds exactly the slots not out;
  no CPU reaches slot_arena_bad_free (`bad_dead`): a free in the
    program is of a slot of the arena that is out;
  no two CPUs are inside a section (`lock_exclusive`), and a CPU
    inside one leaves it within SLOTARENA_MAX = 10 of its own steps,
    whatever the count (`section_bounded`): the free's nine to its
    release, the alloc's six, no loop in either;
  a holder's address is its slot's, its stretch [va, va + size)
    inside [base, base + count * size), and two holders' stretches
    do not meet (`va_slot`, `va_apart`).

slot_arena_alloc is a pop: the list's first slot, marked out, or
SLOT_NONE when the list is empty. slot_arena_free is a push of a
slot of the arena that is out; of a number that is not a slot of the
arena (0, or above the count) or of a slot on the list (a second
free, a free of a slot never handed out) it takes the bad path,
which panics with the lock held and touches nothing, since a->in
reads 0 for exactly the slots off the list (`arena_ok`); the model
shows the path dead for callers that free what they were handed. A
free of a slot that is out but another holder's is not caught: the
arena knows a slot is out, not whose. The arena holds and touches
addresses only: its caller maps and unmaps. Under a core lock, so
it never blocks and may be called from idle. Its instances: the
kernel stacks' (vm/kstack.c, kstack_init) and the descriptor tables'
(files/fd_alloc.c, fdtable_init), each made once at boot over a
stretch of the area taken from the region allocator and never given
back, and the boot selftest's (arch/x86_64/boot/start.c,
arena_selftest), whose stretch is given back. The callers keep a
slot and free that slot, which bad_dead's premise is; that they free
only slots they were handed, and each once, is their reading
(trusted), as is that a holder maps only its slot's pages, which
va_apart makes a page's one owner.

Address spaces (space.c, trusted; PLAN.md, item 9, stages A and
C). Spaces exist or not: tlb.lean's `live`. space_create returns a
space in no CPU's set whose root is a fresh frame made by
mmu_root_init: tlb.lean's `create`, a free page becoming a root, with
no parent and no entries (`freeNoParent`, `freeEmpty`), so its user
half is empty; and, since mmu_upte makes the half's tables lazily and
the model sees them as one table from the start, the `map` of that
table. space_switch (the HAL's join then load) moves this CPU into
the space's set and out of its previous one; a CPU joins only an
existing space (`join` asks `live`), so a space with a member exists
(`setLive`). The destroy is emitted (below). The frames mapped in a
space's user half are the space's by reference: the destroy drops each mapping's reference
(frame_drop), which frees a frame no other space maps. A CPU
loads a space lazily, on a thread's return to ring 3 and around a
copy to or from user memory (threads/INVARIANTS.md, "Attachment is
explicit"), and keeps it while it runs kernel threads; space_evict(S)
is a cross-call to S's set under which each member loads the kernel
space (join and load), so the set is empty for the destroy once no
thread of S will return to ring 3 or copy to or from user memory:
true only because a switch is masked, so that a member of the set is
never caught between its record of a new space and its leaving S's
set (2026-11-15, v7b: it was, and the destroy's check panicked).
Proved of the text the kernel runs: space_switch, the handler,
space_evict and space_put are emitted (vm/space_switch.c, from
space_switch.lean, since 2026-11-16; PLAN.md, v7c2), an instruction
a step, each CPU a thread level and an interrupt level, the mask's
read a bit at a time and the handler interleaved with every other
CPU (space_switch_thm.lean): after the eviction returns no CPU is in
S's set, has S's root or record, or is in a switch to or from S
(`evicted`, `mask_empty`), and the destroy's check does not panic
(`check_dead`), on every run in which a stub starts only outside the
switch's masked stretch; that stretch ends within SPACE_SWITCH_MAX of
its CPU's own steps (space_switch_masked.lean). The cross-call as its
interface, the callers' proviso as one thread a space, the
primitives, the interrupt as the discipline and sequential
consistency are what the theorems rest on, each an axiom line
(arch/x86_64/INVARIANTS.md, "vm/space_switch.c", (a) to (g)). The
protocol's first model (space_evict.lean: `evicted`, and
`unmasked_refuted` and `unmasked_owes`, the two schedules of the
unmasked switch) stays as its short statement. A space is counted
(space_get, space_put: proc/INVARIANTS.md's references), the last put
evicting and destroying; space_fork shares a user half with a new
space copy-on-write ("Copy-on-write", below).

User half (space.lean; the C is space_vm.c; stages B and C).
space_map(S, va, f, prot) writes the entry of an unmapped user page of
S to name f, a user-accessible page that is writable (SPACE_PROT_W)
or executable (SPACE_PROT_X) or neither, never both, or kept with no
access (SPACE_PROT_NONE), or copy-on-write (SPACE_PROT_COW)
(space_prims.h, space_word), with no flush; space_unmap_run(S, va, n) is
kva_unmap_run's protocol on S's user half: the n entries cleared one by one into S's record, the
fence, one cross-call to S's set (the HAL's mask), the record emptied,
the frames returned as a chain through frame->vnext, last page first;
space_destroy(S) checks the set is empty (space_destroy_check, a path
the proof shows dead for a space destroyed by its last user), frees
the half's tables and frames as they stand (space_half_free, the HAL's
mmu_user_free: tlb.lean's `destroy`), and, the lock released, the
root and the object (space_root_free); all three under S's lock; n at
most SPACE_RUN_MAX. Proved as kva.lean's theorems are, with the owner
the space's user half and the sets dynamic: the test program's CPUs
each make a space, whose thread its owner lends to any CPU; a CPU
that has a space's thread switches to the space, and when the thread
goes the root stays loaded, the lazy root; the owner destroys its
space, mapped run or not, after taking the thread for good and
evicting: a request to each CPU with the space loaded, and the wait
until each has acknowledged from its leave round (PLAN.md, v7c2).
The destroy's preconditions are the program's invariant: the record
is empty outside a batch, and the set is empty at the eviction's
return, every CPU that had the space loaded having been asked and
having left, and none loading it again, its thread being the
destroyer's. Any CPU may have loaded the space; until 2026-11-16 the
test's own CPU alone did, and the precondition was that restriction.
space_switch is matched to tlb.lean's `join` and `load` (a stutter
when the CPU switches to the space it has loaded), with each CPU's
loaded and joined space read off ghost words and a space's set the
CPUs that have loaded or are joining it, so the cross-call's
`snapshot` is of the set at that instant and the `ack`s are its
members'. The headlines: when space_unmap_run returns, every frame of
the run is in no CPU's TLB and in no table and the chain is exactly
those frames (`unmap_clean_c`); when space_destroy has freed the half,
the space's root, its table and every frame of its run are in no
CPU's TLB and in no table, and no flush was done (`destroy_clean_c`):
a CPU that leaves a space drops its non-global pairs (`load`), so an
empty set is enough (tlb.lean, `destroy_clean`). Memory ordering as
kva.lean's: the record and the links are plain assignments under the
lock, the entries relaxed atomics, the clears before the set's read by
the fence; the join's own order, membership visible before the root
load, is the HAL's; the destroy's read of the set is acquire after
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
every leaver's locked clear. Under x86-TSO, vm/space_tso.lean applies
the footprint form of the data-race-freedom theorem (model/DRF.lean,
`drf_tso_foot`) to the concrete program: a lock per space, named by a
local, so the one-lock form does not apply; the footprint of a CPU in
a section (every pc from the acquire's success to the release's
exchange, in the map, the batch, the destroy and the protection) is
its own space's entries, permission words, links, record slots and
count, keyed by its id, and at every pc its own two ghost switch
words; the discipline is a check over the program's text
(`footCheck`, by `decide`) with the indices read off the SC invariant
through the refinement map (`acc_own`), and apartness is that two CPUs
have two ids. Every TSO-reachable state then has an SC-reachable view,
memory with the buffers drained, so every theorem above holds of it,
`unmap_clean_c`, `destroy_clean_c` and `narrow_clean_c` included
(`unmap_clean_tso`, `destroy_clean_tso`, `narrow_clean_tso`); no two
CPUs are in a section of one lock and a CPU in a section is named by
its lock's owner word in memory (`space_mutex_tso`,
`space_owner_tso`); and a CPU outside the sections has nothing
buffered but its own switch words (`space_buffers_tso`), which the
model stores plainly under no lock and the HAL writes with a locked
instruction and MOV CR3, both draining, and which no instruction of
the program reads. What the theorem does not cover is the page
walker, as for the area: it reads `pte` and `prm` from memory, not
from the view, and what a fill sees while a CPU in a section has not
drained is the TLB-side TSO form, owed; the one order the protocol
needs, the clears and the narrowing store before the set's load, is
the fence in the program.

Empty tables (space.lean and space_sim.lean; the C is space_vm.c's
space_trim; PLAN.md, m3b; vm/space_trim_sim.py is the protocol on
executions, with three levels of tables, a frame allocator that
hands a freed frame out again at once, and six mutants).
space_trim(S, va, end) gives back the page tables of [va, end) that
hold no entry, in one section of S's lock: space_tables_detach
(trusted, space_prims.h and the HAL's mmu_utables_detach) clears
the entry above each page table of the range whose every word is
zero, and the entry above a table so emptied, never the root's
frame, each detached frame onto S's record (S->tgone, a chain); if
any was detached, the fence, one cross-call under which every
member of S's set drops every pair it holds (the HAL's flush of a
run past TLB_FLUSH_RUN_MAX: tlb_flush_local_all), and then
space_tables_free hands the frames to the allocator. A frame goes
back after the flush that covers every member of the set, never
before; a table with an entry of any kind is never detached; and a
thread that wants the table meanwhile waits for the lock and finds
the slot empty: a fault answers from that (no entry: the program's
fault, the page having been unmapped), a mapper makes a new table
(space_reserve).
Who walks a space's tables, and what each holds. The hardware, on a
CPU of S's set, from the root or from a paging-structure entry it
has cached: nothing held, and flushed by the cross-call before the
frame goes back (a handler runs between walks, never inside one).
The kernel under S's lock: every lookup, the fault, the reserve's
count and its link, the mapping stores, the unmap, the trim; no
pointer to an entry is kept across a release of the lock (the first
write of an untouched page takes its frame with the lock released
and looks the entry up again). The kernel under no lock of S's: the
fork's walk of the parent's tables (the HAL's mmu_user_walk), under
the space's mm lock. The destroy, when nothing else can.
So a table may be freed only where the fork's walk and every
stretch from a space_reserve to its map are excluded, which the mm
lock does: it is the space's one (proc/mm.h; PLAN.md, m6), shared
by every group on the space (clone with CLONE_VM and without
CLONE_THREAD makes a second), held by every memory call of
proc/sys.c from its first lookup to its last vm call and by the
fork across its walk. space_trim's caller (proc/sys.c's
unmap_pages, through space_trim_range) holds it, so a space of two
groups gives its emptied tables back as any other does.
space_tables_detach still detaches nothing unless S has one
reference (refs == 1, read under S's lock): a space with a group
has exactly one, its mm's, so the test refuses only a space
something else holds too, which no caller of the trim makes.
(m3 had written "while the mm lock is held" when that lock was a
group's; m3b refused a space of two groups, whose tables then
stayed until its destroy, and found beside it that the two groups'
calls ran side by side on the same pages: the simulator's `shared`
and `twomm` mutants have the schedules. m6 made the lock the
space's.)
Proved as the rest of the file is, the half being one table to the
model, which the trim detaches and frees and a reserve makes again.
The test's owner, after each round while its space exists, at
random trims (whatever stands in the table) or, the table gone,
reserves; its map round asks for the table. The scan is the model
of the trusted primitive: `k` nonzero only if every entry of the
table reads zero (and zero at will, the refusal for a space with a
second reference). The ghost `gone` is 0 while the table is below
the root, 2 from the detach to the cross-call's return, 1 after.
The detach is
tlb.lean's `unmap` of the root's entry, which opens the operation
with the table's path; the cross-call `snapshot` then the members'
`ack`s, each dropping every pair at the path, at a prefix of it
(the paging-structure entries) and below it; the ghost's 1 `done`,
after which the table is free; the reserve `map` of the free page
at the root's empty entry, with no flush. The program's invariant
gives each its precondition: the table is there and empty at the
detach (the scan answered nonzero, so the run is unmapped: with the
run mapped the scan's answer goes to zero at the first entry, so a
mapped table is never detached); no batch of the space's is in
flight; the table is there wherever the run is mapped or being
mapped (`goneHeld`, `mapGone`), so the map, the batch and the
protection find it. The headlines: when the cross-call has
returned, before the frame goes back, the table is in no CPU's TLB
at any path, its own among them, and no table names it
(`trim_clean`; `trim_clean_c` of the concrete program, concrete pc
493; `trim_clean_tso` under x86-TSO, `trim_clean_walk` with the
walker reading memory); and while the table is gone and no trim is
in flight, no CPU that has the space loaded holds any pair of its
user half (`trim_gone_uncached`), so the reserve's map, and any map
below a table made again, owes no flush. The last needs `Own`
(tlb_untouched.lean), which every step of the machine keeps and so
every trace here has (`creach_own`): PLAN.md's m5b had left `Own`
unjoined to these traces. The destroy's theorems hold whether the
table is there or gone at the destroy (`inSub_uroot`).
Trusted, and read (arch/x86_64/INVARIANTS.md, "hal/mmu.c",
"vm/space_prims.h", "vm/space.c"): that mmu_utables_detach is the
scan the model has (every word of a table read, the entry above
cleared only if all are zero) at each of the HAL's three levels,
where the model has one; that the full flush drops paging-structure
entries (the hardware line "Clearing CR4.PGE and setting it
again"); the refusal for a space with a second reference and the
callers' mm lock, the space's one (proc/mm_calls.lean has the
callers as a model, read from proc/sys.c and not emitted);
space_trim_range's choice of ranges;
and that the by-hand stores of space.c keep "an entry is a nonzero
word", which is what the scan reads.
Bounds. space_trim_range goes from page table to page table by a
walk that passes an absent table's span in a step (mmu_utable_seek,
a section, at most 3 * PT_ENTRIES entries read), so its cost is the
tables under the range, not its length. A trim is one section of
S's lock (adaptive: preemption and interrupts on) over at most
SPACE_RUN_MAX page tables: PT_ENTRIES words read a table it looks
at, at most three tables a page table of the range, one fence and
one cross-call if any was detached. Nothing masked is added:
INTR_OFF_MAX is as it was. What it costs: one cross-call more for
each SPACE_RUN_MAX page tables an unmap empties, to every CPU of
the space's set, a full flush on each; an unmap of pages never
touched, which made no cross-call for the pages (m5b), makes that
one for their tables.

Permissions (space.lean and space_sim.lean; vm/space_prot.lean).
space_protect(S, va, prot) changes the permission of the mapped user
page va of S, under S's lock, keeping its frame; prot is one of
SPACE_PROT_R, W, X, NONE, COW (W and X never both: space_word refuses;
NONE keeps the frame with no access, P clear and PTE_KEPT set; COW is
read-only with PTE_COW set). Let
`old` be the page's code. If `old` is not `prot`, not NONE, and not
read-only or copy-on-write unless `prot` is NONE, the change takes a
right away
(`takes_right_iff`: not `Perm.le old prot`) and is a narrowing: the
entry is stored NONE if that is the target, COW if that is, else
read-only
(`floor_le`; tlb.lean's `narrow`, which opens a batch of one entry),
then the fence, one cross-call over S's set, and `done`, the unmap
protocol with nothing detached so no record is kept; only then, if
`prot` is none of the three, a second store gives the entry `prot`,
which is a
`widen` (read-only is below every readable permission, NONE below
all) and needs no flush. A change that only gives rights (`old` NONE,
or read-only or copy-on-write with `prot` not NONE, or equal to
`prot`) is the second
store alone, or nothing: so writable to copy-on-write is a narrowing
with its flush, and copy-on-write to writable one store with none. Writable to executable is thus a narrowing
then a widening, never an instant at which the page is both. Proved as the rest of the file is: the entry's permission half
is the model's `prm` word and `Abs.perm` reads it by `permOfProt`;
the store of the narrowing is `narrow`, the cross-call `snapshot`
then the members' `ack`s, the ghost `pdone` `done`, the widening's
store `widen`; the test program protects its run's first page to a
random code, copy-on-write among them, after every round while the
run is mapped, the other
operations running on the other CPUs; and the run's next `space_map`s
take that code as their `prot`, so the map's permission is threaded
through the program: its word's permission half is written in the
body of the `space_word` call, while the entry is empty, and the
machine's `map` takes the permission from it (`map_step`). The headline, `narrow_clean_c`:
when the cross-call has returned and the operation is done, the table
holds the page's frame with the narrowed permission, read-only or
none, and no CPU that owns a path through S's user half holds a pair
for the page with a right that permission lacks, for none no pair at
all (`narrow_done_clean` and `cacheR` read off the program);
`narrow_clean` is the same on the abstract program. A
widening changes no cache and no operation (`widen_noflush`). The
relation of the HAL's encoding to `Perm` is a theorem, not the
primitive's description: space_prot.lean's `permOfWord_wordOf` (the
word space_word makes allows exactly `permOfProt prot`),
`protOfWord_wordOf` (space_prot decodes it), `le_iff` and
`takes_right_iff` (the emitted test is the model's), `wx`. Taken as
given: the bits (arch/x86_64/INVARIANTS.md, "vm/space_prims.h"); and that
the model's `prm` and `pte` words are the two halves
of the one entry word, written by one store in the machine: the map's
two model stores, both under the lock with the entry empty until the
second, are the one store of the C.

Remap / PTE move (vm/mremap.lean, vm/mremap_sim.lean,
vm/mremap_lend.lean -> vm/mremap.c; PEB-1209). `space_move_run(S,
old_va, new_va, n)` moves a run of at most `SPACE_RUN_MAX` leaf
entries under `S->lock` in three phases: (1) read each source entry (0
when no leaf table exists), save it into `S->move_saved[i]`, clear the
source PTE to 0, and record `flush = 1` if any cleared entry was
hardware-present (`PTE_P`); (2) if `flush != 0`, execute
`tlb_unmap_fence()` and shoot down `[old_va, old_va + n*PAGE_SIZE)`
across `S->cpus` via `xcall2` BEFORE any destination store; (3)
publish each nonzero saved word verbatim into its empty destination
slot (panicking via `space_bad_move_dst` if nonzero) and clear
`S->move_saved[i]`. Moving words verbatim conserves frame identity,
COW refcounts, `PTE_COW`, `PTE_KEPT` (`PROT_NONE`), `PTE_LAZY`, and
W^X without frame allocation or refcount churn. Proved in
`vm/mremap_sim.lean` for any `n` CPUs over `vm/tlb.lean`'s generalized
TLB machine and carried to the hand-off adaptive lock in
`vm/mremap_lend.lean`: at loop-2 entry
(`move_run_pre_publish_clean_lend`) every frame in the run is in no
CPU's TLB and no page table; at return
(`move_run_shootdown_clean_lend`) every old slot and scratch slot is
zero, every new slot holds the exact valid saved word, and no CPU
holds any TLB entry at `[0, old_va + j]`. `space_move_pages(S, old_va,
new_va, npages)` walks mapped/untouched runs in batches of at most
`SPACE_RUN_MAX`, reserving destination page tables per batch, and on
mid-move OOM rolls back every already-moved batch to `old_va` with
shootdown of `new_va` and trims empty destination tables
(`movePages_correct`).

Copy-on-write (space.c, trusted; memory_management/page_alloc/
share.lean for the count). A frame is mapped in more than one space,
or at more than one page of a space, only by a fork or because it is
the zero frame ("The zero frame and anonymous memory", below), each
mapping holding a reference to it. (Until PLAN.md's m5 this said
"only by a fork", which exec's zero pages had made false since n1c.)
Stated, and kept by the code below; proved so far only where the
paragraph says:

  a frame mapped writable (SPACE_PROT_W) is mapped by one space;
  a frame's references are its mappings (and a fault's or an unmap's
    hold between its shootdown and its frame_drop);
  no frame is freed while mapped: a mapping's reference is dropped
    after the mapping is gone and its shootdown is done.

space_fork(S) makes a space and, for each mapped page of S, in one
section of S's lock: if the page is writable, narrows it to
copy-on-write by tlb.lean's protocol (the store, the fence, one
cross-call over S's set), then takes a reference to the frame
(frame_share); and maps the same frame at the same page of the new
space with the same code (the emitted space_map), read-only,
executable and kept pages as they are, writable ones copy-on-write. A
second mapping of a frame therefore exists only after the flush of
the first's write permission is done: no CPU writes through a stale
writable pair to a frame two spaces map.

A missing leaf returns SPACE_FAULT_ABSENT. Only proc interprets the
mapping record and calls the filesystem. space_try_map reserves a table
under the caller's mm exclusion, then checks and publishes in one space
section. A lazy or kept entry is occupied. Success consumes one
reference. On failure the caller still owns the frame. File discard
uses the ordinary synchronous unmap and trim before refault.
install_empty models the leaf decision. fill_excludes_trim in
proc/mm_calls.lean uses the common mm lock. The C reservation and store
are trusted.

space_fault(S, va, kind) answers a page fault at va, in one section of
S's lock (two for the first write of an untouched page, "Untouched
pages", below). A write to a copy-on-write page whose frame has one
reference (frame_sole) makes the entry writable: a widening, no
flush; the sole holder stays sole because only a fork of S, which is
under the same lock for this page, could share it. A write to one
whose frame is shared gets a fresh frame (frame_alloc, under the
space's lock: frame ranks below), the old frame's bytes copied while
it is writable nowhere, the entry cleared, fenced and flushed from S's
set (the unmap's batch of one), the new frame mapped writable, and,
the lock released, the old frame's reference dropped: the faulting
space ends with a private frame of the same contents and the count
moved. Any other fault is answered by what the entry says now: true
(run the instruction again) if it allows the access, which is the
spurious fault of a stale pair or of a page another thread's fault
has just resolved, a thread that faults on the cleared entry between
the clear and the map among them; no (SPACE_FAULT_NO), the program's
own fault, if it does not. If the write is allowed and no frame can
be had for the copy (frame_alloc gave none, or the free frames are
at or below USER_FRAME_RESERVE, read under no lock), the answer is
SPACE_FAULT_NOMEM, a third answer since PLAN.md's m5 (until then
"false", and the process took SIGSEGV as for its own fault): the
section has read the entry and written nothing, taken no frame and
dropped no reference. What the caller does with it is "A write with
no frame", below.

The kernel's own write to a copy-on-write page, and its read or
write of an untouched one, faults as a user's
does (CR0.WP, arch/x86_64/INVARIANTS.md) at a user-access site, whose
landing reports it; the copy primitive, back in thread context, calls
space_fault_in on the range and copies again (hal/uaccess_wrap.c,
emitted; the calls around the raw copy are hal/user.c's). The locks
the fault path takes are the space's and, under it, frame: a copy
primitive's caller holds neither (root INVARIANTS.md, "Kernel-mode
faults"), and both rank below every lock of files and proc
(concurrency/LOCKORDER), which a copy may be made under.

space_unmap_pages(S, va, n) is munmap's: the pages whose frames are
S's alone go in batches through the emitted space_unmap_run and each
frame's reference is dropped after its batch's shootdown; pages whose
frames are shared go in runs of at most SPACE_RUN_MAX by hand
(unmap_shared_run, PLAN.md, m5; a page at a time until then: each
mapped entry of the run cleared, one fence, one cross-call over the
run to S's set, then each cleared mapping's reference dropped; the
fence and the cross-call only if an entry cleared was present,
PLAN.md, m5b), and
not through the emitted batch, because the
batch's chain is linked through frame->vnext, a word of the frame:
space_unmap_run's proof takes a frame to be mapped at one page of one
space (space.lean, "Assumptions"), and that is the caller's to keep
now that a frame can have two mappers. The destroy of a space drops
each mapping's reference with no chain (mmu_user_free).
space_unmap_run's callers keep n at most SPACE_RUN_MAX: this function,
whose runs stop there, and the boot's selftest (three pages). (An
undo of many pages was this function too, PLAN.md, m1: proc/sys.c's
eager mapping that ran out of frames part way. Since m5 a mapping
call takes no frame but its page tables', all or none, and has
nothing to undo.)
The zero frame and anonymous memory (space.c, trusted; PLAN.md, n1c,
m5 and m5b). One frame of zeros (space_zero_frame: made at its first
use, never written after its publication, never freed) is held by a
reference of the kernel's that is never dropped. So while it is
mapped anywhere its count is not one: no mapping of it is sole, a
write fault on a copy-on-write mapping of it always takes the copying
path, a request to make a mapping of it writable makes it
copy-on-write (space_protect_user), and an unmap or a destroy drops
a reference that is not the last. (With no mapping of it at all the
count is one, the kernel's; nothing asks then: frame_sole is asked
of a mapped entry's frame alone.)
Untouched pages (PLAN.md, m5b). space_map_zero(S, va, n, prot) makes
n unmapped pages untouched pages with prot: each entry is a word
that names no frame, PTE_LAZY and the permission the page is to
have (hal/mmu.h), with P clear, written by hand under S's lock, a
section a page table. The walker finds such an entry not present
and caches nothing for it (arch/x86_64/INVARIANTS.md, "A
not-present entry is never cached"), and to tlb.lean it is an empty
entry: writing it, changing the permission in it and clearing it
are no step of the machine. For an image's anonymous interval
proc_fault installs an untouched entry for the faulting page alone
before retrying space_fault. For other anonymous memory a page
brk, mmap, mprotect of a reservation or MAP_FIXED gives is an
untouched page, and MADV_DONTNEED makes a written page one again,
in one step to every other thread of the group (space_zero_run,
PLAN.md, m5c: until then an unmap and then a map, between which
another thread's touch of the page took SIGSEGV). MAP_FIXED over
pages already mapped is one step likewise (space_remap_zero,
PLAN.md, m5b; two steps until then, with the same window): a
section of S's lock at a time, each mapping of the section cleared,
flushed if any was present and replaced by the untouched word with
the caller's permission, each empty or untouched entry given the
word at once; a thread that touches a page meanwhile waits in
space_fault for the lock and finds the untouched page.
The page reads zero, and holds no frame and no reference to one.
The first touch is a fault (space_fault), answered in one store
under S's lock with no fence, no flush and no cross-call, tlb.lean's
`map`:
  a write, where the page is writable: a frame of the page's own,
    zeroed, mapped writable. The frame is taken and zeroed with the
    lock released and the entry read again under it; if it is no
    longer the word that was read (another thread's touch, a
    protect, an unmap) the frame goes back and the fault is
    answered from the entry as it now is;
  a read, or a fetch where the page is executable: the zero frame,
    mapped read-only (copy-on-write where the page is writable,
    executable where it is that), the mapping holding a reference
    (frame_share). A write after that is the copy-on-write fault
    above, the copying path with its flush: the page was readable
    and may be cached. The reference kernel does the same; the
    alternative, a frame at the first read, was measured and not
    taken (PLAN.md, m5b);
  a touch the page's permission does not allow: the program's fault.
Why no flush is owed (tlb_untouched.lean, proof-only, over
tlb.lean's machine with no step added): `untouched_uncached`, an
empty entry of a space's user half, with no operation in flight on
that half, is at no path of the cache of any CPU that has the space
loaded, itself or below; `map_noflush`, the store is `map`, which
changes no cache and opens no operation. The first holds of every
state reached from one where no CPU has cached anything
(`untouched_reach`): it needs, past `Inv`, that a pair is stale only
under the operation of its path's owner in the CPU's loaded space
(`Own`, kept by every step: `own_step`), which `Inv.tlbOK` does not
say (a CPU joining another space is in that space's set before it
has dropped the pairs of the one it has loaded). The premise "no
operation in flight" is the lock's: every store of or over an
untouched word, and every batch that clears a present entry with
its flush, is one section of S's lock, so whoever holds the lock
and reads an untouched word knows no CPU has the page cached. That
the kernel's by-hand stores are those steps is read, as for the
rest of space.c.
The kinds of an entry (PLAN.md, x-space-entry-kinds, piece (a)). A
leaf entry of a space's user half, the word mmu_upte and
mmu_upte_look return a pointer to, is of one kind by its bits
(hal/mmu.h); an entry of a table above the leaves is a table's
(present, with the table's frame) or zero, and is none of this
section's business: no function below is handed one.
  none            the word is zero. Written by every unmap (the
                  emitted space_unmap_run; unmap_shared_run, the
                  fault's copying path, space_zero_run and
                  space_remap_zero before their second store) and
                  left by a table's zeroing.
  mapped, present PTE_P set, PTE_LAZY clear: the frame of the
                  address bits, with US and the permission's RW, NX
                  and COW. Written as space_word(f, prot) for prot
                  R, W, X or COW: the emitted space_map and
                  space_protect, the fault (the first touch, the
                  widening of a sole page, the copy), the fork's
                  narrowing. The hardware adds A and D and nothing
                  else.
  mapped, kept    PTE_KEPT set, PTE_P and PTE_LAZY clear: the frame
                  of the address bits, no access. Written as
                  space_word(f, SPACE_PROT_NONE) by the emitted
                  space_map (the fork's kept page into the child)
                  and space_protect (mprotect's PROT_NONE).
  untouched       PTE_LAZY set, PTE_P and PTE_KEPT clear: no frame;
                  bits 12 to 14 are the permission the page takes
                  at its first touch. Written as lazy_word(prot) by
                  space_map_zero, space_zero_run, space_remap_zero
                  and space_protect_user, and copied as it stands
                  to the child by the fork (vm/space.c).
  no kind         any other word: not zero with P, KEPT and LAZY all
                  clear, or LAZY with P or KEPT. Nothing writes one.
Exclusive, by the bits: the three tests are of disjoint patterns.
Exhaustive over what the kernel writes, by reading the stores of a
leaf entry, which are those named above and no others (every
pte_write and emitted store of vm/space.c and vm/space_vm.c;
hal/mmu.c writes table entries and the kernel half): space_word
sets P or KEPT and never bit 11, a frame's address having bits 0 to
11 clear (frame_phys) and no permission's flag being bit 11;
lazy_word sets bit 11 and bits 12 to 14 and so neither P (bit 0)
nor KEPT (bit 9). PTE_MAPPED is P or KEPT and PTE_HELD is that or
LAZY, so on these words the kernel's tests agree with the table:
is_lazy, (x & PTE_HELD) == PTE_LAZY, is "untouched", and x &
PTE_MAPPED is "mapped".
space_entry (vm/space_prims.h), through which the emitted
space_unmap_run and space_protect read their entry, answers 0 for
none, the word itself for mapped of either sort, and
SPACE_UNTOUCHED (PTE_LAZY) for untouched and for a word of no kind;
the two panic on 0 and on SPACE_UNTOUCHED. So a mapped page, kept
ones included, is never taken for untouched: an mprotect or munmap
of a page with a frame cannot reach the panic through a
misreading, the answer for a word with P or KEPT and no LAZY being
that word, which is not PTE_LAZY. A word of no kind is a kernel
state not understood and ends in the same panic as an untouched
one. test/space_kind/run.py (vm/Makefile, check: `make` runs it)
compiles space_entry, space_word, space_prot, space_frame and
lazy_word for the host, unchanged, and checks the answer against
this table for each word the kernel writes (and that space_frame
and space_prot of a mapped answer are the frame and the code it
was made from) and for every combination of bits 0 to 14 and 63 at
four addresses. Assumed still: that the stores read are every
store of a leaf entry, and the hardware's A and D.
What each operation does with an untouched page:
  space_lookup answers the zero frame and the page's permission (to
    the callers above vm it is a zero page, as before m5b);
    space_next_mapped stops at it; mmu_user_walk visits it;
  the unmap (space_unmap_pages, by hand: unmap_shared_run) clears
    the word and drops nothing; a run in which no entry cleared was
    present (untouched, or kept with no access: `unreadable_uncached`,
    from `Inv` alone) is cleared with no fence and no cross-call
    (the page tables such an unmap empties go back with one, the
    trim's: "Empty tables", above);
  space_protect_user rewrites the permission in the word, one store,
    no flush, whichever way the rights go, PROT_NONE included (the
    page stays untouched, and mapped: it is not a reservation);
  space_fork copies the word to the child's entry: the parent's
    entry is not written, nothing of the page becomes readable in
    either space, no frame is shared and nothing is flushed;
  the destroy frees no frame for it (mmu_user_free: the word goes
    with its table's zeroing);
  the emitted space_map, space_unmap_run and space_protect are never
    called on one, and each stops the kernel if it is: space_map
    panics on any word that is not zero; space_unmap_run and
    space_protect, which need a frame, read their entry by its kind
    (space_prims.h, space_entry: none, untouched, or mapped) and
    panic on one that names no frame, by name and kind
    ("space_protect: page is untouched, its entry names no frame";
    PLAN.md, x-space-entry-kinds, piece (a)). So neither maps, nor
    hands to its caller to drop, a frame its entry did not name,
    whatever its callers do: that is the emitted functions' own, by
    the test in their text (vm/space.lean, `noFrame`) and the trust
    of space_entry (arch/x86_64/INVARIANTS.md, "vm/space_prims.h").
    What stays the callers' is that the panic is never reached.
    space_map's callers map pages they know empty (exec's fresh
    stack frames and the fork's mapped pages into a child
    nothing else writes), space_unmap_run's the pages
    space_unmap_pages found mapped on a sole frame, space_protect's
    pages space_protect_user found mapped, each under the
    space's mm lock or on a space no thread has yet, so no page
    becomes untouched, or is unmapped or mapped by another call,
    between the look and the call. The lock is one a space, not
    one a group (proc/mm.h; PLAN.md, m6): with two groups on a
    space and a lock each, the emitted two panicked on a page the
    other group had unmapped since the look, and space_map_zero on
    one it had mapped; and where the other group had unmapped the
    page and made it untouched again, space_protect took the
    untouched word to name a frame and mapped physical page 0x1000
    for the user (seen on main, PLAN.md, m6, "THE THIRD FAULT";
    vm/space_trim_sim.py's `directed`). proc/mm_calls.lean is the
    callers as a program, an entry none, untouched or mapped: with
    one lock no call reaches a panic (`one_lock_never_bad`) and
    none runs space_unmap_run or space_protect on an untouched
    entry (`one_lock_never_untouched`; both with the lock's real
    bodies in proc/mm_calls_c.lean); with a lock a group both are
    reached (proc/mm_calls_two.lean). That is a theorem of a model
    read from proc/sys.c, under sequential consistency; that the
    model is the kernel's callers is read. The two panics are
    judged by the boot: test/boot/run.sh's selftest=untouched-protect
    and selftest=untouched-unmap, kernel code that makes an
    untouched page in a scratch space and calls the function
    (boot/start.c, untouched_selftest; no program can make the
    state). In vm/space.lean both are paths proved dead of its
    test, whose owner maps frames and makes no untouched entry
    (`Inv.no_untouched`).
MAP_NORESERVE changes nothing of this: it is proc/sys.c's refusal at
the call and is not remembered.
Private anonymous memory therefore takes a frame when it is first
written, not when it is mapped, and nothing else gives such a page a
frame. Until m5 a mapping's frames existed from the call that made
it and a write to a mapped writable page that no fork shared could
not fault; neither holds now, and what is true instead is: a mapped
page has an entry and its page tables from the call (space_reserve,
all of a range's or none), its first read and its first write each
fault, and the write may find no frame.
The kernel's own first touch. A copy to or from user memory that
meets an untouched page faults at its site as a user's access
would, and the copy primitive faults the range in and copies again
(hal/uaccess_wrap.c, emitted: a copy out asks space_fault_in for a
write of each page, a copy in for a read, at most UACCESS_COW_TRIES
times). The one read made where a fault cannot be answered, the
futex word's under the sleep queue's lock, comes back as a fault to
proc/sys.c, which faults the word's page in for a read and waits
again (PLAN.md, m5b, has the list).
A write with no frame. space_fault answers SPACE_FAULT_NOMEM
(above). From ring 3, hal/user.c's user_fault ends the thread's
group with SIGKILL, taken by no handler: the process is killed, as
the reference kernel's OOM killer kills one, with this difference,
that the victim is always the writer. From the kernel's own write
at a user-access site, space_fault_in fails as for a fault
that is the program's and the copy fails (EFAULT to the call; a
signal frame that cannot be written is SIGSEGV, proc/signal.c),
where the reference kernel would kill: kept as m5 left it (PLAN.md,
m5b). An anonymous read uses the existing zero frame. A file read
can fail for lack of a frame. Nothing is leaked
on either: the fault took nothing, and the exit unmaps as any exit
does.
The zero frame's count. Two words of 64 bits, `shared` and `dropped`,
each grown by one a share or a drop (share.lean), never reset for a
frame that is never freed; share.lean assumes no wrap. What bounds
them is the number of calls ever made, not the mappings standing:
2^64 shares is out of any machine's reach (arch/x86_64/INVARIANTS.md,
"vm/space.c"). The mappings standing at once are bounded far lower,
by the frames for the page tables that hold their entries.
What is proved of it and what is trusted. Proved, the same programs
with a new caller: the count (share.lean: count_refs, held_live,
freed_alone, sole_sound, free_equal, of frame_share, frame_drop and
frame_sole whoever calls them, the caller of frame_share a holder,
which the kernel is of the zero frame); the entry store of each zero
page (until m5b by space.lean's emitted space_map; since, an untouched
word by hand and at a first read the zero frame's word by hand,
space_prot.lean's encoding still: copy-on-write is read-only to the
walker); and, of the model the fault, the fork's
share and the unmap will be printed from (cow_thm.lean and
cow_tlb.lean, below; nothing is emitted from it, so of space.c these
are read), the statements that speak of any entry whose frame has
more than one reference, which a zero page's is: fault_private (the
first write ends with the entry writable on a frame nothing else
refers to), count_mappings, writable_single (the zero frame, never
sole, is mapped writable nowhere), mapped_live (it is not freed
while mapped), fault_clean and unmap_clean (no CPU remembers the
zero page's translation when the fresh frame is stored or the
reference dropped). In that model the kernel's reference is a
mapping no step removes (the test maps a frame, shares it to a box
and maps the box elsewhere, any number of times); that the kernel's
is a variable and not an entry, and that a first read's share by
a holder outside any entry keeps the count's equation, is read.
Trusted (arch/x86_64/INVARIANTS.md, "vm/space.c", "proc/exec.c",
"hal/user.c"; proc/INVARIANTS.md for sys.c): space_zero_frame and
its never-written, never-dropped frame; the untouched word and
every by-hand store of or over one (space_map_zero, the first
touch, the protect, the fork's copy, the unmap, space_zero_run's
and space_remap_zero's replace), of which tlb_untouched.lean
proves the machine's side
and no program is emitted; unmap_shared_run, whose run
of more than one entry no model has, and space_zero_run, that run
with a store of the untouched word after it in the same section
(m5c, m5b); the fault's third answer and
the reserve; user_fault's SIGKILL; and proc/sys.c's choice of ranges
and its order (tables, then the zero frame, then the unmap, then the
map, under the space's mm lock, so nothing fails between the last
two; for MADV_DONTNEED the zero frame, then space_zero_run).
Exec constructs private image VMAs without reserving tables or
installing entries. A missing file translation follows proc_fault
and space_try_map. The validated fill has a private frame. Fork
shares resident pages as usual, with writable pages copy-on-write.
Missing pages stay absent in the child and fault from its pinned
records. A missing bss page uses the anonymous path above.
Bounds for an existing untouched entry follow. The first touch
takes two sections of the space's lock (adaptive, with
preemption and interrupts on) for a write, a look of at most four
entries each, with a frame_alloc and a page zeroed between them
under no lock, and one section for a read; one store; no fence, no
cross-call, no mm lock, nothing masked. A copy-on-write fault is one
section, as it was for a fork's page: the look, a frame_alloc, a
page copied, the clear, the fence, one cross-call to the space's set
and a store. A mapping call holds the space's mm lock for a count
of its pages, a section of the space's lock a page table, at most
PT_ENTRIES stores each (before m5b a frame_share and a section a
page; before m5 a frame_alloc and a page zeroed each); a call that
unmaps, a run of at most SPACE_RUN_MAX pages a section, with a
cross-call if an entry of the run was present; MADV_DONTNEED passes
an untouched page with a lookup and replaces the rest in such runs,
a section, a cross-call and a store a page each (space_zero_run);
MAP_FIXED's replace is a section a page table or SPACE_RUN_MAX
mappings, whichever ends first (space_remap_zero).
Nothing masked grows
with a range: INTR_OFF_MAX is as it was.

What is not mended (PLAN.md, m1). A lookup (space_lookup) reaches its
entry through mmu_upte, which makes the missing tables, so a lookup
over a range never mapped (this function's, mprotect's, madvise's,
MAP_FIXED's ownership check) leaves empty tables until the destroy,
and a page-table frame the allocator cannot give panics (hal/mmu.c,
table_below: "no frame for a page table"), in a lookup or in
space_map alike. A munmap of 64 GB never mapped does that from user
space.

space_protect_user(S, va, prot) is mprotect's: an untouched page
takes prot in its word (above); a mapped page asked writable
whose frame is shared is made copy-on-write instead. space_lookup
reports a copy-on-write page as writable, which is what it is to its
program. Under the space's mm lock, which a fork of the space also
takes (proc/mm.c, mm_fork), so no fork shares the frame between the
question and the store.

What is proved and what is trusted. The count's own theorems are
share.lean's. The code SPACE_PROT_COW is in the proved encoding
(space_prot.lean: read-only to the walker, `takes_right_iff`) and in
the emitted space_map and space_protect, whose test program maps and
protects with it. The steps above (fork's page, the fault, the unmap
of a shared page) write entries by hand, each
the protocol of an emitted function (the narrowing of space_protect;
the batch of one of space_unmap_run and the store of space_map; a
widening), and are trusted (arch/x86_64/INVARIANTS.md, "vm/space.c"):
that each is a run of tlb.lean's steps, and the three statements at
the head of this paragraph, are owed as an emitted program with the
share count in its state (PLAN.md, item 9). The differential test
user/t_cow.c exercises the paths against the reference kernel.

The model that program will be printed from is proved (cow.lean,
cow_inv.lean, cow_step.lean, cow_thm.lean, cow_tso.lean; nothing is
emitted from it yet, so it says nothing of vm/space.c): the steps
above and the map as one program over two spaces' entries, the share
count's words in its state, a space's lock as its specification, any
number of CPUs. Of every state reached under SC, and of every state
reached under x86-TSO with its buffers drained (`cow_tso`; a CPU
outside a section has nothing buffered, `cow_buffers_tso`, and what
one inside has buffered is to its own space's entries): a frame's count is its mappings and the
references in transit (`count_mappings`); a frame mapped writable has
that one mapping and no other reference (`writable_single`); a mapped
frame, or one a reference to which is in transit, is not free
(`mapped_live`, `ref_live`); two CPUs in sections of one space's lock
are one (`section_excl`); the fault's copying path ends with the
entry writable on a frame nothing else refers to, the old frame's
reference in hand (`fault_private`), and its sole-holder path with
the entry writable on the frame it had (`fault_widen`); an entry
mapped writable stays so, on the same frame, across every step of
every CPU but the write-protect of a share and an unmap's clear by a
CPU in a section of that entry's own space (`writable_kept`): another
space's fork, fault or exit never takes a writable page away, which
is what bounds the copy-out's retries (arch/x86_64/hal/user.c) by a
race with the caller's own group. The same program is linked to
tlb.lean's machine (cow_tlb.lean, SC; a leaf of the machine is a
mapping, an entry of a space's table, since a shared frame has
several): each step is a run of the machine's steps (`sim`), the
cross-call one step as in space.lean, and along every trace of the
program and the hardware together a cached pair that allows writing
is of an entry mapped writable now or of a space with an operation in
flight (`cached_write`); when the share is about to count its
reference, after the write-protect and its cross-call, no CPU holds a
pair for the entry that allows writing (`share_clean`); between the
fault's cross-call and the store of the fresh frame no CPU remembers
the entry's mapping (`fault_clean`); after the unmap's cross-call,
before it drops the frame, no CPU remembers the cleared entry's
mapping (`unmap_clean`). Not in that model: a frame's
bytes. With the lock's real bodies in place
of its specification the count, the single mapping of a writable
frame and a mapped frame's life hold under SC (cow_ref.lean,
`count_mappings_c`, `writable_single_c`, `mapped_live_c`,
`ref_live_c`), and so do `writable_kept` for a step of that program
(`writable_kept_c`, the protect and the clear said through the pc map)
and, along its traces with the hardware (cow_ref_tlb.lean,
`CReachC`, every concrete step with its run of the machine,
`creachC_sim`), `share_clean` (`share_clean_c`); the first three also under x86-TSO with its buffers drained
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
(cow_ref_tso.lean, `cow_c_tso`, the same three of `T.view`; a CPU
outside a section, inside a lock body included, has nothing buffered,
`cow_buffers_c_tso`; the owner word, moved by locked instructions
only, names the holder in memory, `cow_owner_c_tso`).

Shared file translations (PEB-1207). The cache and each PTE hold
separate references. Only MAP_SHARED can install write permission on a
tmpfs or FUSE frame. Private file writes detach through COW. The copy
uses atomic byte loads from either mutable cache and carries the
USER tag. A shared writable file translation keeps write
permission at fork. VM.FilePage.permission checks the decision used at
install, upgrade and fork.

A truncate compares the partial-page frame under space before removal,
preserving detached copies. Whole pages include kept and private
entries. Clear, fence and synchronous shootdown precede mapping drops.
The shared path uses a batch array and never chains frames through
vnext. A moved futex waiter can pin the allocation of a space header
beyond destruction of its page tables.

Not yet here: copy-on-write's fault and fork steps as emitted
programs with their theorems (above); memory objects and a pager
(PLAN.md, "Frame ownership": until then the mappings of a frame are
its owner together, and a page that is not mapped has no owner to ask
for it); the area's
paging-structure pages as pages of the model (mmu_kpte makes them and
nothing frees them, so the model sees one table), a space's tables as
more than one page of the model (the destroy frees them as one
subtree, which is what the model says, and since PLAN.md's m3b the
trim detaches and frees the model's one table under the unmap's
protocol and a reserve maps it again; but the HAL has three levels
below the root and many tables at each, and that the trusted
mmu_utables_detach and space_reserve are those steps at every
level, a table at a time, is read, not proved), the walker's reads
of `pte`
and `prm` as part of the TSO machine (the two orderings relied on
above, the join's and the initiator's fence, in their TSO forms;
`drf_tso` and `drf_tso_foot` cover the program's words, not the
walker's), and of the region allocator, that pages are conserved
(above).
