Shared file pages and revocation
================================

PEB-1216, V2.g4-design. Line numbers refer to e5a597a6. This
replaces the sharing proposals in doc/pager-design.md. Keep g2's
unlocked fault preparation, no-fault locked copies and retry only
before progress. Keep g3's private ELF clipping. Nothing changes
in the running kernel here.

One object per file
-------------------

Give each regular file a mapping object on its canonical vnode.
Hard links, independent opens and unlinked but pinned mappings
all find the same object. Intern FUSE identities per connection
and live node generation, with lookup references until final put.
Never key by descriptor, path, handle, inode number alone or VA.
Index by page-aligned byte offset. The object owns the cache,
reverse links, invalidating bit, target range, trunc_seq and wait
sequence. Its lock is tmpnode on tmpfs, a new equal-rank object
lock elsewhere. Never nest two. Hold a vnode through every use.
The embedded cache needs no self reference. Drain it on final
vnode release after the last mapping, filler and walker.

In proc/sys.c:842-883 keep fd, O_PATH, shape, range, overflow and
W^X checks. Replace the blanket shared rejection. For supported
regular files apply these access checks before making a VMA.

* Shared write needs FMODE_WRITE's equivalent and all file maps
  need read access. Thus only O_RDWR can map shared writable.
  Either missing right gives EACCES, including O_RDONLY on a
  read-only mount. A writer open on that mount fails earlier
  with EROFS (files/vfs.c:276-282). Do not test mount before
  descriptor rights or invent a second writer acquisition at
  mmap. Maintain the writable mount guarantee through the open.
  Refuse unsupported pagers with ENODEV. Keep anonymous policy
  separate.
* Linux v6.12 mm/mmap.c do_mmap checks write then read and
  clears VM_MAYWRITE for shared read-only descriptors. Its
  mmap_region keeps get_file(file). See fs/open.c do_dentry_open
  and file_get_write_access, fs/namei.c inode_permission and
  fs/file_table.c __fput in the same tag. A writable open already
  owns the inode and mount writer counts. Even a read mapping
  through that open prolongs them.
* Retain the file in vma.handle for every writer open, including
  private mappings, and for FUSE. Keep the direct vnode pin too
  (proc/mm.h:31-40, proc/mm_alloc.c:49-85). Copy both on split,
  snapshot and fork. Release both on rollback or retirement,
  outside locks. PEB-1198's signed writecount stays positive
  through last file_put (files/wcount.h:9-39, vfs.c:310-326).
  A denied writer open or competing exec gets ETXTBSY. No extra
  unit per alias. tmpfs.c:854-873 keeps wopen against remount
  (EBUSY). A transient read-only flag during a failed remount
  cannot cancel a live writer. Save VMA_MAYWRITE for shared
  tmpfs only with that right. Deny later upgrades without it
  with EACCES. Private write still needs only a readable file.

Storage and reference transfers
-------------------------------

Use files/tmpfs.h:37-41,61 and files/tmpfs_pages.lean:14-47
directly. For page i use root[i/512][i%512]. Under tmpnode check
EOF first, then tmpfs_page_find. For a shared hole even a read
fault must materialize a real zeroed slot before mapping. A
global zero PTE could hide a subsequent write. Use the same
tmpfs_page_make as write (files/tmpfs.c:790-796). Take one unit
from room before raising used, refund on failure, count the data
page once in n->pages. Index frames cost no size= units. ENOSPC
on a current fault gives SIGBUS, allocator exhaustion follows
SPACE_FAULT_NOMEM. Never allocate past EOF. For a private hole
allow a private zero snapshot. A resident slot is exactly the
frame used by read and write (tmpfs.c:748,796). Replace the g2
copy at 993 for hits. No flush or second data store. All tmpfs
data is authoritative and unevictable. Conservatively mark dirty
and update modification times on writable exposure, including
upgrades. No persistent writeback contract.

For initramfs use ifs_page_read (files/initramfs.c:168-177) into
a fresh clean page, including zero padding. Do the same with
ff_page_read (files/fuse_vnops.c:817-841) only on an explicitly
immutable read-only export with stable size and handle-independent
bytes. A read-only fd alone cannot promise this. Require opt-in
at mount and prohibit writable remount for such an export. Keep
mutable FUSE on g2 private reads, reject shared maps there until
daemon invalidation and writeback exist. Validate reply length
against pinned size, reject inconsistent short reads with EIO.
No lock across READ or GETATTR. Pin the handle until completion.
Race duplicate fills off-list, compare epoch and recheck slot
under object lock, install one winner and drop losers. Never
cache errors. Use these clean frames for shared reads and private
text across processes. Copy clipped ELF pages separately before
zeroing any bytes. Never patch a cached page for one image.

Follow memory_management/page_alloc/share.lean:19-48 and
frame.h:76-89. Allocation contributes one reference. Transfer
it to the slot. A hit takes frame_share under the object lock,
including for the winner's own fault. Transfer this pin to the
PTE on successful install, frame_drop on every other exit.
Each additional PTE takes one share, each revoked PTE drops one
after synchronous shootdown. A detached list takes over the
slot reference without changing the count. Final frame_drop
alone can recycle shared storage. Separate data drops from index
frame_free (files/tmpfs.c:166). Never borrow frame->vnext for a
shared page. Audit owner tags for FRAME_OWNER_TMPFS in vm and
destroy paths. Panic before overflow of any 64-bit sequence,
identity or reference counter, including cumulative share/drop
increments. Use checked CAS where concurrent. No rollover path.

Pass file sharing policy to vm/space.c:661-681,699-743 from
the stable VMA under mm. Shared writable stays writable through
fork and mprotect, even with many references. Private cached
PTEs get read or execute permission or SPACE_PROT_COW for write.
Their cache hold prevents the sole shortcut at space.c:356.
On write allocate one fresh user frame, copy, replace after
shootdown and drop the old PTE reference. Only the copy becomes
writable. Fork can share private copies under ordinary COW.
Revise the stable-source assumption at space.c:366 for tmpfs.
Use race-safe byte loads and stores for kernel copies involving
shared data, including ordinary I/O. Concurrent unsynchronized
stores may yield a mixed snapshot. Keep file PTEs absent on
DONTNEED and refault by VMA. Never replace them with lazy zeros.

Revocation protocol
-------------------

concurrency/LOCKORDER:8-42,124-130,275-295,519-536,568,616
gives mm (proc 1) > tmpnode/rmap (files 7) > space (vm 0) >
frame (memory_management 1). Scheduler core locks are leaves.
One mm and one space at a time. A files entry point must drop
ALL files locks before calling the proc walker. Never acquire mm
under tmpnode, even by trylock. Never call files under space.
Use an unlocked continuation into proc for the sweep. Change
the existing lock registry comments and bounds along with code.

Embed one weak mm link per file VMA, private included. Maintain
pending and visited lists by object. Only read link membership,
owner and visit state under object lock. Range and PTE work
requires mm. Never retain a link pointer across unlock. Reset
intrusive fields on copy, including stack snapshots. Keep a
stable vnode for the operation. Use a sequence word per object
for waits. Sample under object lock, drop every lock, compare
and enqueue via sleepq_wait, then recheck from scratch. Advance
under lock and wake all after unlock on relevant transitions.
A change before enqueue fails the compare. No wait with mm,
file position, object or space held.

1. Enter via files/calls.c:830-888 or tmpfs.c:854-900, including
   O_TRUNC. Validate size, access and resources before commit.
   Serialize size changes. With tmpnode held, wait by the above
   rule if busy. Claim intent to exclude competing truncates and
   new fork builders, then wait unlocked for existing builders
   to drain. Once back under tmpnode set invalidating, advance
   trunc_seq, record new size privately and make every old link
   pending (list splice). On shrink detach pages i >= ceil(new/P)
   for P = PAGE_SIZE. Retain all their slot holds and charges.
   For zero take the entire root. Otherwise transfer whole leaves
   and the cut leaf's suffix to a private list using preallocated
   scratch for the boundary slots. Replace immediate frees in
   tmpfs_pages.lean:325-332. Keep the partial page indexed.
   Drop tmpnode. From here finish even on signal or low memory.

2. Under object lock pick a pending link. mm_try_get loads refs
   and loops a checked acquire-release CAS from positive n to
   n+1, retrying with the observed value. Zero loses. The list
   lock protects that memory until unlock. On loss wait for
   unlink via the object sequence, never touch the dying mm
   after unlock. On success keep only mm and object pins.
   Drop object lock, acquire mm and re-find ALL aliases of this
   object in its current list. For each intersect file offsets
   with the revoke interval and translate back using checked
   differences. Include PROT_NONE and private dirty copies
   wholly beyond EOF. A missing run needs no action.

3. Under mm call space_unmap_pages (vm/space.h:258-266,
   space.c:450-527). Clear entries, fence, synchronously flush
   the space CPU set, then drop mapping references. Keep the
   shared batch array path. No table allocation. Once space
   is released take object lock under mm and move this mm's
   remaining links to visited. Release both, then mm_put with
   no locks. Repeat. Never hold the list lock during shootdown.
   A walker can itself do the last put.

4. For shrink to a partial page include its cached aliases in
   the sweep, starting at floor(new/P), including private maps
   still pointing at the slot. Preserve already detached private
   copies on that page so their valid prefix survives. Compare
   actual PTE frame with the pinned slot under space, atomically
   with removal, to serialize fast COW. Private suffix bytes
   there remain private. When pending is empty under tmpnode,
   zero the cached suffix from new EOF through the page end.
   Only now are all writable translations gone. Publish size,
   page count and times, clear intent and invalidating and signal
   waiters.
   Drop detached references and refund charges once outside the
   lock. Late fault pins delay actual reuse. A later whole-page
   fault beyond EOF gives SIGBUS. A regrown hole has fresh bytes.

5. Stores past EOF in a mapped partial page cannot grow a file.
   Before growth by truncate or write exposes such bytes, revoke
   cached aliases of the old partial page and clear its suffix
   again. Do this even after a previous shrink. For extending
   write stage input unlocked, release position and node locks
   before the walk, reacquire in file then node order, recheck
   position, append and size, retry before progress on change.
   Commit gap clearing, staged bytes, size and position before
   reopening admission. Serialize other reads, writes, seeks and
   size observations at the node gate. Change calls.c:101-117
   and positional paths to back out of both locks before waiting.
   Never wait for a fault while owning invalidation. Finish a
   short write on progress, preserve g2's self-I/O retry rule.

Races at the gate
-----------------

* proc/sys.c:750-813 snapshots pins and sequence under mm then
  object. If busy, release and wait. Fetch with mm released.
  Reacquire mm then object. Revalidate record, access, generation,
  current size, slot identity and empty PTE before publication.
  Keep both through space_try_map. For an error check currency
  before signalling. Drop losing pins unlocked and restart for
  any stale result, including equal-size regrowth. A space-only
  fast COW may replace an existing entry before its zap. It
  cannot install over absence. Always reread under space.
* In edit (proc/sys.c:599-704) reserve splits and pins first.
  Under mm, zap removals before unlink, including MAP_FIXED.
  Replace reverse links atomically per object under its lock.
  Transfer retained coverage on splits and merges, enqueue
  replacements pending during a sweep, even after mprotect.
  A brand new mapping starts empty. No PTE can escape a visit
  by changing its run. Never recreate an absent PTE on upgrade.
  Defer puts until unlocked. To bound churn close admission to
  new links and splits for a busy object after visiting the
  initial number of links (or sooner if pending empties). Back
  out before mutation and retry unlocked. Reserve edit counts
  per object as for fork, allowed until cutoff. Wait unlocked
  for admitted edits before the final pass. Pure removals may
  proceed. Only finish once admission is closed, no edit is
  reserved and pending is empty under the same lock.
* Replace proc/mm_alloc.c:87-97 with a two-phase fork. Under
  parent mm reserve each file run by incrementing its object's
  builder count under that lock only without intent or active
  invalidation. On conflict undo prior reservations, unlock
  parent, wait and restart. Never wait for a second object
  while reserving the first. After all reservations, clone
  records and space and register child links while still
  reserved. Initialize child refs and space
  before exposing any link to walkers. Only then release counts
  and publish. No failure after first registration. On failure
  destroy unpublished PTEs before releasing reservations, drain
  retired pins unlocked. No child mm lock under parent mm.
  A truncate thus either sees the child or precedes the copy.
* Extend proc/mm.lean:29-44 and mm.c:82-107 with walker refs.
  Last put wins 1 to 0 before teardown. Keep weak links through
  space_put and synchronous retirement of all translations
  (mm_alloc.c:99-105). Then unlink under each object lock and
  signal before dropping VMA pins and freeing mm. A zero-count
  owner stays allocated while linked. Never skip it and clear
  the gate early. Teardown and failed-fork cleanup must never
  wait on invalidating.

Futex channels
--------------

proc/sys.c:263-285 always returns (space,uaddr), masks off
FUTEX_PRIVATE_FLAG and ignores val3. WAIT at 288-318 retries a
fault outside sleepq. WAKE at 319-332 batches. REQUEUE at
333-358 handles identical channels specially. CMP_REQUEUE is
defined in syscall/syscall.h:320 but falls through to ENOSYS.
Keep the two uint64_t words and full equality in
scheduler/sleepq.h:49-65. Hash collisions only share a lock.

After command, alignment, user bounds and count checks resolve
one key or both requeue keys together. With FUTEX_PRIVATE_FLAG
skip VMA lookup and mm locking completely. Return (space,uaddr)
for each. Otherwise take mm once (proc/sys.c:492-502), find each
containing record at 513 and copy keys by value. Anonymous and
MAP_PRIVATE still give (space,uaddr). For a shared file use

    a = object.obj_id
    b = vma.file_off + (uaddr - vma.va)

Check all four bytes in range and checked addition under the
mapping offset limit. Missing required mappings give EFAULT.
Use byte offsets, including the word within its page. Allocate
obj_id once before publication from a global monotone uint64_t
odd sequence starting at 1, step 2, panic before wrap. Reserve
odd first words exclusively for this use. Audit kernel channels
and assert pointer alignment, including space. A sleeping or
moved waiter stores only numbers, so unlink, last unmap and
vnode address reuse cannot redirect a wake. No vnode reference
or handle needs to cross sleep. Preserve identity on truncate.

Normally the sleeping thread keeps its own space alive. For a
move to a private destination the sleeper can be foreign. Give
each such moved waiter a pin on the destination space address
until dequeue or next move. Use a separate allocation lifetime
count, initialized with the space's own unit. Delay reuse of
the space header only. Take pins by checked atomic increment
from the syscall's live space. Transfer displaced pins to a
batch array, drain outside both locks. Carry the dequeue pin
to the returning waiter for disposal, including cancel paths.
No allocator or destructor under sleepq.

Release mm BEFORE any queue lock. For non-private WAIT sample
an even mm edit sequence with the keys. Bracket VMA changes
with odd then next even (ordered atomic operations). Under the
source queue lock do the no-fault word comparison, then verify
the same even sequence before committing. On change unlock
and resolve again. Writers start the odd interval before PTE
changes. Use full barriers bracketing the word sample. A wake
on the original key after validation must pass this queue lock.
On SLEEPQ_FAULT unlock, fault in and recompute, retaining the
retry bound and timeout deadline. Preserve EAGAIN on mismatch,
EFAULT on failed access, timeout and signal exits. Unmapping
after enqueue provides no automatic wake. Use the same unflagged
resolver for clear_child_tid (proc/proc.c:370-371).

WAKE keeps the resolved channel across batches. REQUEUE uses
the pair snapshot even for distinct aliases of one word. Keep
FUTEX_BATCH, same-key count and ordered bucket acquisition
(scheduler/sleepq.c:216-270), taking equal indices once. For
CMP_REQUEUE add an emitted conditional first batch, comparing
the source against low 32 bits of val3 under those locks before
any wake or move, even with zero counts. Check sequence as for
WAIT. On mismatch return EAGAIN unchanged. On fault release
both before preparation and restart both lookups. Never retry
or compare after progress. Document the existing inter-batch
interleaving as a limitation relative to Linux. Under two core
locks use wake lists, never rq or mm (LOCKORDER:46-55).

Proof scope
-----------

proc/rmap_model.lean projects a serialized history onto one
object page wholly revoked and one cache lifetime. Arbitrary
link multiplicity includes aliases and fork descendants. fork_gate
keeps provisional child holds out of the sweep. Each must publish
or abort before detach. Select permutes the list, splitLink
resets the visit for retained coverage and unlink includes final
teardown. The list is the VMA projection, so every PTE has a
reverse link by construction.
A visit includes the TLB acknowledgement. Finish checks visit
bits only. coverage proves what a visit means even after other
steps. swept then excludes every old PTE including private
copies. no_new_alias and closed prevent new cached mappings and
pins after detach. stale_fill checks the epoch comparison even
after regrowth. conservation counts slot or detached hold,
PTEs, aggregate private copy references, fault pins and direct
VMA, snapshot and truncator vnode references at every prefix.
last_drop excludes reuse while any old translation survives.
A fault pin bundles frame and vnode from acquisition to release.
Earlier vnode-only snapshots follow pager_model's pin ledger.
File-internal vnode holds are outside this direct count.

Life models a single mm from allocation to free. no_resurrection,
lifetime and walk_safe cover weak lookup and counted walks.
lock_order and no_inversion check the listed acquisition stacks
and queue separation. shared_key allows different VAs and VMA
starts, private_key requires distinct spaces, no_aba requires
fresh object numbers. namespaces separates odd object numbers
from aligned spaces. Natural numbers assume checked arithmetic.
The model assumes atomic sections, correct link registration,
successful shootdown, reference primitives and object identity.
It does not prove C refinement, progress, partial-page contents,
daemon honesty, queue linearizability or hardware ordering.

Implementation cuts and judges
------------------------------

PEB-1207 (V2.g4), in dependency order

1. Emit slot lookup, charge, pin, publish, loser cleanup and
   detach decisions in files/page_cache.lean and tmpfs_pages.lean.
   Prove unique slots and charge balance. Trusted files/vfs.c,h,
   tmpfs.c,h, initramfs.c and fuse_vnops.c supply storage, locks,
   object IDs, bytes and daemon I/O. Update calls.c and rw.lean
   for admission and retry. Audit share.lean and owner checks.
2. Emit reverse-list transitions, epoch validation and sweep in
   proc/rmap.lean. Extend mm.lean and caller proofs for try-get,
   builder and teardown. Extend vma.lean and pager.lean for
   access, edit and install decisions. Keep trusted mm_alloc.c,
   mm.h and sys.c for allocation, lock adapters and syscall glue.
   Extend vm/space.lean for shared protection and shootdown,
   space.c,h for PTE walks, fork and HAL calls. Prove refinement
   to the model including publication barriers and unwind.
3. Emit key selection in proc/futex.lean and comparison and
   movement in scheduler/sleepq.lean. Extend sys.c, proc.c,
   sleepq.h and thread.h for lookup, pins and ABI glue. Prove
   conditional move and retry safety. Update local invariants,
   LOCKORDER, syscall/ABI.md and uaccess site census.
4. Add user/t_mapshared.c. Compare distinct-VA parent and child
   aliases, independent opens, bidirectional stores and read/write
   coherence, sparse quota BUS, MAP_PRIVATE isolation, close and
   unlink, fork, mprotect, MAP_FIXED, ETXTBSY and read-only errors.
   Barrier shrink against fill, fork, split and last exit. Check
   SIGBUS address beyond EOF, private revocation, tail zeros and
   regrowth. Exercise WAIT/WAKE across processes at different VAs
   with nonzero offsets. Use a bounded wake-until-one handshake,
   negative private and wrong-offset controls, requeue to another
   page, same-key aliases, comparison failure and vnode reuse.
   Test delayed FUSE fills and abort separately.

PEB-1208 (V2.g5). Emit bounded scan, isolate, recheck and drop
in files/reclaim.lean. Start with clean immutable pages only.
Pin vnode and candidate, close admission and invalidate the
epoch, reuse the reverse sweep matching exact frame identity.
Leave private copies intact. Recheck slot, cleanliness and pins
under object lock. Drop only with cache and scanner holds alone,
otherwise restore eligibility. Reopen admission on either exit.
Prove bounded work and last-reference safety with share.lean.
Trusted memory_management/page_alloc retry glue runs unlocked
in thread context, never under space or frame. Test refault,
pressure, pinned skips and survival of tmpfs and private bytes
in user/t_mappressure.c.

Register judges in user/Makefile, user/initramfs.manifest, root
USER_PROGS and test/diff/run.sh. Compare deterministic t: lines
with Linux 6.12, isolate deliberate differences on d: lines.
Keep failure injection and ledger counts in host or boot tests.
Run make, boot and differential gates for both kernel cuts.
