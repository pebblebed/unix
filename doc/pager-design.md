File pages, the fault and the mapping record
============================================

V2.g1, PEB-1203. Contract for g2 and g3, against dc39db4e. The
model is proc/pager_model.lean. Nothing in this grain changes a
running kernel. sys_mmap still returns EBADF for a file, exec still
copies, and vm still knows nothing of vnodes.

Put the fault coordinator in proc. The mm owns the interpretation
of a missing translation. A space knows how to install, protect,
share and revoke a translation. A filesystem knows how to produce
bytes. Decision 16 (2026-11-13, doc/plan-board.html) lets a fault
ask for bytes only after dropping the address-space lock. There is
a second problem even before the first such fault. A read into a
mapping of the file itself can already hold that file's data lock.


The calls that can fault
------------------------

Audit at dc39db4e. Search all kernel C, headers and assembly for
uaccess, copy_from_user, copy_to_user and copy_str_from_user. The
last three are spelled differently here. Follow both raw sites
through hal/uaccess_wrap.c and each of the eleven syscall/ucopy.c
wrappers back through the emitted callers, including file_ops
callbacks and their begin/end brackets. The following are source
line numbers in the C, grouped where the same rule covers every
site. HAL paths below are under arch/x86_64/hal.

  Entry or caller                              Locks at the copy

  boot/start.c 1322 (user_word), 1432, 1436,   none, preemption off
    1442, 1446, 1450                            bare test space
  scheduler/sleepq.c 124 (sleepq_wait_any)     SQ_LOCK(i), core
  proc/sys.c 324 (futex read fault-in)         none, after wait
  hal/sigframe.c 44 (signal_frame_put)         none
  proc/proc.c 370,663 (clear tid, parent tid)  none
  scheduler/sched.c 264 (child tid)            none
  proc/exec.c 110 (pack_str, argv and env)     none
  files/calls.c 140,440 (path, second path)    none
  files/mountcall.c 57,67 (type, data)         none
  files/pollscan.c 33,40 (pollfd)              none
  files/epoll.c 168 (epoll_wait_user)          none
  files/sockcall.c 241,252 (control)           none
  files/netdev_glue.c 264 (iov_sum)            none
  files/fuse_glue.c 286 (fuse_iov_room)        none
  files/rw.c 54,110,169,190                    see below

In syscall/dispatch.c, match left = followed by copy_in_*,
copy_out_*, vfs_copy_* or exec_path against dispatch.lean.
There are 102 matches at lines 62 through 2533, all unlocked.
They comprise 30 scratch in, 42 scratch out, 23 word in, two
word out, two chunk in, one random out, one exec path and one
FPU image. Of these, 101 call ucopy.c directly and copy_in_fpu
forwards via hal/fpu_image.c:72.

Count the other unlocked forwarding calls too. There are 33
vfs_path_in, seven vfs_path2_in, exec_arg, exec_env, clone_settid,
two mount strings and two socket controls. That gives 149 calls
through line 2605. rename, renameat and renameat2 copy both paths
at 2551/2557, 2574/2580 and 2599/2605 before sys_renameat2.

In syscall/ucopy_sites.lean, rows_count and rows_cover account
for 167 dispatcher sites. Add 13 file ranges and two poll scans
to those 149 for 164 joined sites. The remaining three are the
futex word and two retained tid pointers. Count distinct PCs
in site_calls. Five extra calls share PCs without copying.
body_calls lists ten wrapper sites. The eleventh, pipe staging,
has its own stage_within proof. These proofs check ranges and
lengths. Audit the lock set separately, including calls through
file_ops. Each vector's sys_read or sys_write returns before the
next iovec load. A retained descriptor, socket call, pending
clone, reserved fd or staged record carries no mutex by itself.

In particular proc_thread_exit stores before taking proc_lock,
clone_settid between prepare and make, user_thread_start after the
scheduler handoff. Both take_one and proc_fault_signal release
proc_lock before enter_handler. epoll_wait_user releases ep->lock
before the copy and reacquires on error. pollscan probes between
copies. sys_fd_record sums vectors after fd lookup and before
record submission. The FUSE device is a FILE_STREAM character
device. Its room check precedes taking a request. sock_glue.c also
uses fuse_call_room and fuse_iov_room on streams, including UDP.
Neither the socket's tx lookup nor a pipe ring section spans those
copies. No proc, mm or vm lock spans any user copy found here.

The exceptions in files/rw.lean, by operation and dynamic caller

  54   vfs_read_user       vfs_copy_out_chunk
  110  vfs_getdents_user   vfs_copy_out_chunk
  169  vfs_write_user      vfs_copy_in_stage (pipe)
  190  vfs_write_user      vfs_copy_in_chunk

  * files/fdcall.c:45-47,73-75,101-103 bracket the loops with
    file_pos_lock/unlock. On every non-stream, file (f->pos_lock)
    spans 54, 110 or 190. On a regular tmpfs file, files/calls.c
    pos_lock also takes tmpnode across 54 and 190. A directory has
    only file at 110. For ordinary FUSE writes, line 190 copies
    under file before file_write_chunk passes the kernel chunk
    (files/vfs.c:922) to ff_write (files/fuse_vnops.c:728).
    FUSE drops file around daemon I/O and reacquires it before
    returning. The daemon call makes no further user copy.
  * files/calls.c:890,900 pio bypasses file. At 54 and 190 tmpfs
    holds tmpnode alone. Other regular files and the memory device
    branch have neither. tmpfs is the vnode_ops.lock provider.
  * Streams skip pos_lock. files/vfs.c file_read_begin and
    file_write_begin invoke files/pipe_alloc.c call_begin on pipe
    ends. p->call (class file) spans 54, 169 and 190. Writes of at most
    SYS_WRITE_MAX use 190. A wait releases and reacquires it.
    p->lock (class pipe) is down by the copy.
    Other streams have no call mutex. A socket using pipe internals
    does not inherit the pipe file's call_begin.

g2 must change the retry boundary before enabling any file mapping.
hal/trap.c still fixes up the raw ring-0 access. uaccess_enter
disables preemption and installs the space. uaccess_leave_retry
tests nesting before enabling preemption. Nesting suppresses the
retry under SQ_LOCK, as required. sys_futex faults the word in
outside and retries the locked comparison, never sleeping on the
strength of an unlocked load. Leave boot and this path alone.
Preemption depth alone does not detect an adaptive lock.

Use two explicit modes in uaccess_wrap.lean and ucopy.lean.

  Ordinary copies, after leaving the raw site, run proc_fault_in
  on the checked range, one page at a time with read or write
  intent, then retry within the existing wrapper bound. No lock on
  entry. Check this with lockorder.c. Neither pager nor filesystem
  uses the calling thread's scratch, chunk, pack, pio fields or
  staged request as workspace. An inner read could corrupt the
  very syscall it is servicing.

  Before file_pos_lock, pio's data lock or pipe call_begin, pin
  the file, check the range and run proc_fault_in unlocked for
  each vector. Use read intent for write, write intent for read
  and getdents. Try space_fault_in first as described below.
  Bound preparation by the request, check fatal signals between
  pages and stop at the first failure. Preparation can read ahead.
  A bad unused suffix must not turn a short read or EOF into an
  error. Keep no VMA pointer across a lock drop.

  Inside those brackets explicitly select space-only retry at
  all four rw sites. Lazy zero and COW can resolve there. Never
  take mm or enter the pager. Keep ordinary mode for unlocked
  streams. Distinguish a copy miss from an operation error.

  On a miss, account for bytes kept or committed across the
  entire call, including earlier vectors. Return the short count
  on progress. Never replay a committed operation. At zero bytes,
  undo tentative effects under lock, end the call bracket and
  drop all file, tmpnode and pipe locks. Keep the file reference.
  Run proc_fault_in on the missed range unlocked, reacquire in
  order, recheck state and retry. Limit these retries to
  UACCESS_PREFAULT_RETRIES per call. On exhaustion return EFAULT
  at zero progress. Preserve fatal signal handling.

  In particular, defer position and directory cookie commits
  or restore them before unlocking, including FUSE cursor state.
  Leave uncommitted pipe peeks unconsumed and release staging.
  After relocking use the then-current shared position. Keep
  explicit offsets separate. Preserve pipe atomicity and the
  final fault path. Test replacement after preparation, repeated
  misses, partial progress, self-read, self-write, pipe, pio and
  directory reads.

  In PEB-1204 extend hal/uaccess_retry.lean (retry_whole and
  its neighbors) and the wrapper and rw proofs. Prove the outer
  retry bound, unlocked fault-in and no replay after progress.
  Compose with raw_calls_bounded, fault_in_asked and their read
  counterparts. A prefault cannot guarantee retry_whole's
  writable window against concurrent unmap.


One ordered table
-----------------

Replace reserve and nreserve in proc/mm.h and mm_alloc.c. Keep
refs, space and exe at their present offsets. Keep the scalar brk
and descending mmap accounts. Append head and nvma to mm.

    struct vma {
        uint64_t va, end;
        uint64_t prot, flags;
        struct vnode *vn;
        uint64_t file_off, file_end;
        struct file *handle;
        struct vma *next;
    };
    struct vma *head;
    uint64_t nvma;

All under mm->lock. Sorted by va, nonempty half-open intervals,
page-aligned, disjoint, end <= USER_TOP (2^47). Validate lengths
by subtraction before rounding or adding. file_off is the aligned
byte offset at va. Check off < 2^63 and rounded length <= 2^63-off.
file_end is an exclusive absolute clipping offset, UINT64_MAX for
ordinary mmap. It is never a cached file size. Keep it unchanged
when splitting. flags keeps the sharing mode, anonymous origin,
MAP_NORESERVE and internal image, heap, stack and may-write bits.
Use effective R/W/X bits in prot (x86 reads W or X too), zero for
PROT_NONE. Translate explicitly to SPACE_PROT_* where R is zero.

One vnode_get per file record. handle is normally NULL. On FUSE
keep an additional file_get per record for the open fh and its
release, independent of the fd. Pin both across a fault. Anonymous
records have both pointers NULL and no file offset semantics.
Reserve, committed anonymous, heap and stack use the same table.
Keep PTE_LAZY for existing demand-zero runs and present PTEs for
the built stack. g2 seeds the eager image and stack from loader
ranges, g3 builds those records directly. Track rounded brk changes,
including holes, under mm. A missing PTE in an accessible anonymous
VMA means demand zero, including large g3 bss. A missing file PTE
means ask the pager. Never encode a file as PTE_LAZY. PROT_NONE
can cover absent, lazy or resident pages. Preserve resident bytes
under SPACE_PROT_NONE. Absence without a record is a hole.

Use sorted slab nodes. At 72 bytes the old 128-entry reservation
array alone would need 9216 bytes, past kmalloc's 2048 ceiling.
Choose USER_VMA_MAX = 65536 per mm as a policy bound. At a 128
byte class this costs at most 8 MiB of node slots, allocated as
used. Keep the sorted list for PEB-1204. An absent fault costs
O(USER_VMA_MAX) per lookup in the worst case. Edit and fork scans
have the same bound. Charge these and sparse page table walks
separately in MM_MAX. Use one cursor per locked range walk.
Defer a balanced tree until we can emit it from a proof.

ELF_PHNUM_MAX is 73.
One contiguous replacement producing at most two runs increases
the count by at most three, hence at most 219 plus stack before
heap and mmap. The old bound is inadequate even for this envelope.

Go reserves several ranges up to 512 MiB and commits islands by
MAP_FIXED (doc/net-survey.md). user/t_range.c reserves 2 GiB.
Both need space proportional to runs. One interior mprotect
adds two boundaries, one interior munmap one net record. As a
sizing check, host CPython 3.14.4 under python3 -I, importing mmap
and counting /proc/self/maps lines, went from 53 to 309 holding
256 mmap.mmap(-1,4096) objects. This exercises distinct shared
objects on Linux, not a Punix compatibility result. Record high
water counts with t_gohello, t_gotimers and the eventual Python
judge. Return ENOMEM at the cap and test cap and cap+1.

Edit [a,b) in one mm section. Check coverage for mprotect and
the existing mmap_own restriction for MAP_FIXED (only previously
given, still covered mmap space). munmap tolerates holes. Check
W^X, may-write and overcommit before committing. Resolve the fd
to a counted readable regular file before mm acquisition. EBADF
for bad fd or O_PATH, EACCES for write-only, ENODEV without a
pager or for unsupported shared file maps in g2. Require one
sharing mode, aligned offset and nonzero length. Preserve anonymous
ABI, mmap_next, USER_BRK_MAX and the guard below the stack.

  1. Count final nodes and preallocate up to two split nodes plus
     the input runs. Acquire all additional pins, reserve needed
     page tables and zero frame for eager commits. On failure
     release temporaries outside mm, leave old mappings intact.
     Keep a fixed amount of temporary slack outside the live cap.
  2. Split first at a, then b. At an interior split x the right
     copy advances file_off by x-old.va and takes a new pin pair
     if applicable. No split at an endpoint or in a hole.
  3. Detach middle for unmap or replacement. Insert sorted new
     runs. For protect keep middle and change prot only. Coalesce
     adjacent equivalent records with contiguous offsets, identical
     clipping and handle for files. Retire one pin pair per merge.
     Update resident and lazy entries via space_protect_user or
     unmap with the existing synchronous shootdown before reuse.
     Skip absent entries. Never call a mapped-only helper on lazy.
     MADV_DONTNEED drops private file PTEs back to absence, keeps
     the record, and retains the zero reset for anonymous pages.
  4. Release mm, then drain retired nodes and pins.
     No allocation or fallible I/O after the first destructive
     change. Make proc_mm_noaccess and the reserved_all, madvise
     and ownership walks query records, including absent pages.

The fault, in order
-------------------

concurrency/LOCKORDER ranks outer to inner. syscall > proc >
files > vm > memory_management > threads > time > scheduler >
devices > concurrency > arch, with the scheduler core leaves as
registered. proc(0) precedes mm(1). In files the order is fd(0),
fs(1), file(2), pipe or unixname(3), epoll(4), mount(5), fuse(6),
tmpfs or tmpnode(7). Equal ranks never nest. There is no separate
vnode lock class. vnode_get in files/vnode.c is an atomic add.
tmpfs's vnode_ops.lock takes tmpnode, never tmpfs as well. The
fuse class guards the node table, not the wait for a reply. space
is vm(0), never nested with kva or another space. slab(0) and
frame(1) are in memory_management.

Add proc_fault(mm, page, kind) returning OK, NO, BUS, NOMEM or
INTERRUPTED. hal/user.c user_fault reads CR2 before unmasking and
passes PF_ERR_WRITE and PF_ERR_FETCH as today. The current group
owns the mm throughout (proc/sys.c mm_lock, last thread rule).
Bare exercises with no proc keep space_fault.

First try space_fault in user_fault and space_fault_in in
unlocked proc_fault_in, under space->lock alone for translation
lookup. Keep the existing frame operations beneath space. Present
translations, stale hardware faults, PTE_LAZY and COW need no
mm->lock or VMA scan. This covers virtually all Go anonymous
heap and stack faults and already mapped I/O buffers. Extend
the space results to distinguish absence from denial and OOM
and identify the missing page in a range. Only absence escalates.
Release space before entering proc_fault and resume the range
after success. No callback from space.c.

  A. mm -> space -> frame. Under mm find the covering record
     in the sorted list and check effective access. Probe again
     under space in case of a rival fill. Resolve a nonempty
     entry there. On anonymous absence reserve one translation
     and map zero, then fault it. On file absence release space.
     Under mm take vnode_get and optional file_get and snapshot
     the record by value (ignore next), page and kind. Release
     mm. No proc_lock or backing lock in A.

  B. Empty lock set -> frame, release. Allocate a private frame.
     Empty set -> page_read -> filesystem locks only, release.
     The call can sleep. No mm, space, fd, position or pipe lock.
     On allocation failure drop all pins and return NOMEM.
     A read error still owns the frame.

  C. mm -> space -> frame. Under mm re-find the covering VMA.
     Compare the full record with A, including bounds, pinned
     vnode and handle, file_off, file_end, mode and effective
     access for the requested kind. A mismatch requires a retry.
     An identical record suffices even after replacement. An
     unrelated edit such as Go's background MADV_DONTNEED on
     another range cannot invalidate the snapshot.

     Under space check for an empty PTE even on read error or
     EOF. Install only on a successful read with valid > 0.
     Reserve missing tables fallibly before publication. Use
     space_try_map consuming the frame only on success. Never
     compose an unlocked test and an asserting space_map. Use
     current VMA protection. The private copy can be writable.
     The unmap fence and cross-call exclude stale translations.

     For V2.g2 MAP_PRIVATE, B supplies the bytes and EOF test.
     C takes neither tmpnode nor the FUSE publication lock and
     checks no backing epoch or size. No mm -> tmpnode nesting.
     A later truncate can race installation just as it can
     leave an installed private page intact until V2.g4.

  D. Release space then mm. Free a losing frame and run file_put
     and vnode_put outside both locks on every path. A winner
     transfers exactly one reference to the PTE. On mismatch
     or a rival PTE discard even a BUS result and retry from
     the fast path. If still current and empty, report EOF,
     read error or table OOM as appropriate. Check fatal state
     before retry. Bound each attempt. Continuous edits can
     starve a fault. Never install on retry budget exhaustion.

No mm change counter is needed. Punix panics on 64-bit counter
overflow. This never becomes a user-visible allocation failure.

Every edit in proc/sys.c holds mm from coverage check through
shootdown. A concurrent fork holds the same mm across record
copy and space_fork. For CLONE_VM just mm_get. Otherwise allocate
the child and nodes before sharing, copy every record with its
pins and take the independent exe pin.
Parent and child space locks are taken separately. Absent stays
absent, lazy copies the word, present private pages use fork_page,
frame_share, write downgrade and flush before child publication.
Keep PTE_COW for resident private pages. The record says whether
a write may ever be private. Never turn a multiply held read-only
page writable without the COW check on later mprotect. Failed
fork unwinds child after releasing parent mm. A downgraded sole
parent can widen again on fault. A fetch straddling fork either
precedes its walk or installs only in the parent after it.

Exit and exec detach the group before mm_put. No new last put
under proc_lock. A faulting thread cannot leave until D. Last
put has exclusive ownership. Detach the list and space_put
(evict, shoot down, drop PTEs). Drain handle and vnode references,
drop exe once and free mm. No mm or space lock across a put.
Change today's exe-first order explicitly in proc/mm.lean and
reprove the last-put window.
vnode_put can run release, including tmpfs or FUSE cleanup.


The pager operations in files/vfs.h
------------------------------------

    struct page_info {
        uint64_t valid;
    };
    uint64_t (*page_read)(struct vnode *, struct file *,
                          uint64_t off, struct frame *dst,
                          struct page_info *);

Borrow both inputs. off = file_off + page - va, aligned. page_read
fills the caller's exclusive frame through frame_virt. Return zero
on success with valid bytes from the read, at most PAGE_SIZE.
valid = 0 means the page starts at or beyond EOF.
Clear every remaining byte before exposure. Keep the original
valid count for the EOF test even if an ELF limit clips more.
ERR values transfer nothing. Revalidate mapping and PTE before
reporting errors, without inspecting uninitialized info. Never
change the file position.

  initramfs.c. Use ifs_read from the immutable archive into dst.

  tmpfs.c. Under tmpnode sample n->v.size and use tmpfs_read,
  including zeros from absent slots. No recursive getattr.
  A sparse hole below EOF is data. For both local filesystems
  valid = min(PAGE_SIZE, size-off) if off < size, else zero.
  Document g2's private truncate behavior in syscall/ABI.md and
  the differential judge, including an in-flight snapshot.

  fuse_vnops.c. Borrow the mapping's open ffile handle. Use its
  fh and nodeid in a fresh fuse_read_in, size FUSE_IO_MAX (4096),
  explicit offset, via call and fuse_request (fuse.c and
  fuse_glue.c). No ff_read position or busy mark. Use one
  FUSE_READ per page. Accept a positive reply up to the request
  length as the snapshot and zero any tail. Only on a zero-byte
  reply use GETATTR if needed to distinguish EOF (SIGBUS) from
  an unexplained empty read below EOF (EIO). Reject malformed
  or overlong replies as EIO. No coherence guarantee against
  unannounced daemon mutations. Shared writable FUSE mappings
  need invalidations and writeback.
  Use separate request storage. A daemon faulting on its own
  unanswered mount can deadlock in userspace. Require killable
  waits and connection abort, exercise daemon death and late reply.
  EINTR from fuse_fatal means unwind to the pending fatal exit.
  For a nonfatal interruption unwind for signal delivery and retry
  the instruction on return. A daemon's explicit error including
  EINTR without local interruption, EIO and ENOTCONN give BUS.

User-visible results (Linux 6.12 differential target, mmap(2),
https://man7.org/linux/man-pages/man2/mmap.2.html)

  * No mapping gives SIGSEGV, SEGV_MAPERR. Denied access, including
    PROT_NONE, NX and write to read-only, gives SIGSEGV, SEGV_ACCERR
    before any read. Preserve the reason from A for absent entries.
  * A file page starting at or past EOF gives SIGBUS, BUS_ADRERR.
    One byte remaining suffices for a valid page. Its suffix reads
    zero. Pass original CR2 as si_addr via proc/signal.c, which
    currently supplies code zero for non-SEGV faults.
  * Frame or page table exhaustion on user fault gives SIGKILL
    (Punix m5 policy, no promise about Linux's OOM victim). VMA
    allocation failure at syscall time gives ENOMEM. After the
    bounded retries a kernel copy reports its residue, normally
    EFAULT or a short count. Never send a synchronous user BUS
    for a kernel copy. Preserve signal frame failure and ignored
    tid-store rules.


Hidden private maps for exec
----------------------------

In proc/exec.c exec_into create the unpublished mm immediately
after space_create. Transfer img and space once on mm_new success.
On failure put both directly. Thereafter mm_put unwinds the whole
build, including a lost proc_exec_sole_thread race. Preserve the
EINVAL past-placement fatal path and the old image on recoverable
failure. Build without proc_lock. Retain the sole-thread switch,
old mm_put, close-on-exec and register setup.

PEB-1121 holds mm->exe even if every image VMA disappears. Keep
this reference distinct from the mapping pins on fork, unmap and
exit. PEB-1198 (ETXTBSY) is deferred on this base. Require it for
mutable demand exec. Under tmpnode acquire an exec denial before
reading even the header if there are no writers. Otherwise fail
ETXTBSY. Serialize writer opens, O_TRUNC and explicit truncation
against that count, tracking open descriptions until final close.
Inherit denial on fork and release it with exe including rollback.
Ordinary private mmap confers no denial. Keep image_open's regular
file, execute bit and vnode read requirements. Writable FUSE
needs a stable executable snapshot or a daemon exclusion contract
before enabling exec.

In proc/exec_load.lean retain the ELF and program header reads
and validation. Keep ELF_PHNUM_MAX, EXEC_MIN_ADDR, EXEC_OFF_MAX,
p_filesz <= p_memsz, offset congruence modulo PAGE_SIZE, W^X and
the subtraction check against EXEC_STACK_BASE. Check every sum
including rounding and file offset extent before use. Preserve
the AT_PHDR rule when p_offset <= e_phoff < p_offset+p_filesz,
namely p_vaddr + (e_phoff-p_offset). Keep entry, phent, phnum,
the maximum memory end for brk, and exec_stack.lean's aux vector.

Replace the page loops with one internal fixed splice per PT_LOAD
in header order, later segments replacing whole overlapped pages.
Bypass the public mmap_own check only on the unpublished image.
No fd lookup, no charge to mmap_next. For P = PAGE_SIZE let

    a = down(p_vaddr)             o = down(p_offset)
    f = p_vaddr + p_filesz       m = p_vaddr + p_memsz
    b = p_filesz ? up(f) : a     e = up(m)

Skip empty memory segments. For [a,b) use private image records
at o with effective segment protections, including X for PF_X.
Read the leading page prefix too. When filesz < memsz, clip at
file_end = p_offset+p_filesz and zero the suffix of the last
page, even if the file contains more bytes there. When equal,
leave file_end unlimited (ordinary mapped last page). EOF still
wins on a wholly absent file page. [b,e) is anonymous demand zero
with identical permissions, including a pure bss segment. Test
unaligned pure bss and non-writable tails explicitly. The old
loader clears a partial tail only for pw == 1. Uniform clipping
is the proposed ELF rule, flag any Linux difference in ABI.md.

Delete EXEC_MAX_PAGES (8192), EXEC_ZERO_MAX_PAGES (65536), both
counters and the page-fill primitives. Split out the remaining
exec_page_frame use in stack construction into a fallible fresh
stack frame helper bounded by EXEC_STACK_PAGES. No PTE walk
proportional to segment length. Keep the fixed stack and guard.
A readable image can now fault after exec succeeded. Test BUS at
the load instruction, including an instruction-fetch fault.


Sharing, truncate and eviction
-------------------------------

Open proposals only. MAP_SHARED, truncate revocation and reverse
maps require their own design round before V2.g4 (PEB-1207).
That round must also settle validation of in-flight fills during
shrink and regrowth. The private g2 protocol cannot supply this.

Process-shared futexes are required for shared file mappings.
proc/sys.c:279 futex_chan keys by (space, va) today. To synchronize
process-shared mutexes across aliases, key shared waits, wakes and
requeues by (backing object, offset), with stable object lifetime.
Keep private futex keys local. Test different VAs in two processes.

One possible page_get returns an owned frame reference on a hit.
Drop that reference on a lost race. Keep a separate cache pin.
Share archive pages only when aligned and pinned with no unrelated
bytes visible. Keep page_read for private copies and clipped ELF
tails. Never zero an ELF tail in a shared frame.

Key cache entries by pinned backing object and aligned offset,
never by fd, VA or a reusable node number. Use tmpfs's indexed
frame itself. A shared sparse hole must get a real zeroed slot
under tmpnode before writable sharing. Recheck capacity and size
when publishing, BUS on filesystem space failure. Ordinary reads
and writes use the same slot. Require readable fd and for shared
write a writable fd, writable mount and enduring writer hold.
Keep may-write across mprotect. Shared read-only on immutable
backing is possible. File writes via PTEs need dirty tracking,
tail clearing on size changes, and a defined writeback contract
before extending to persistent filesystems.

Use a reverse link per file run, including private copies. Protect
the list by the backing lock. Pin the mm without resurrecting
a zero count (try-get CAS under the list lock, last put unlinks
before freeing). Never dereference a detached VMA after dropping
that lock. Truncate sets invalidating and advances epoch under
tmpnode, detaches but retains the old frames. Drop tmpnode before
taking mm. Walk one pinned mm at a time, re-find the object's
ranges under mm, zap affected pages including private COW beyond
rounded EOF with mm -> space, fence and shoot down before dropping
refs. Release mm before mm_put. Mark links visited for this
epoch under mm -> tmpnode. New or split links go on the unvisited
list. Fork must register inherited PTEs before publishing the
child and recheck invalidation under the node lock. If already
invalidating, discard affected child entries before publication.
Serialize concurrent truncates. Block new fills and conflicting
writes until the sweep completes, waiting with no locks and
restarting. Handle a dying mm by waiting for its unlink and
eviction outside the list lock. Complete partial-page clearing
after write revocation, then publish size, clear invalidating,
wake and drop detached frames. Never wait for mm under files.
This turns the logical epoch transition into a revocation
protocol. It needs a separate proof, including concurrent splits,
fork and last put.

Evict only reconstructible, clean cache pages. First isolate a
candidate under its object lock, take a pin and prevent new maps.
Use the same reverse walk and shootdowns, recheck dirty state and
pins, then remove and drop the cache reference or put it back.
Never lose a private dirty copy, tmpfs's only data, an ELF-clipped
private page mistaken for a file page, or a pinned I/O buffer.
Start with immutable pages. A frame allocation under space cannot
re-enter files. Run reclaim in unlocked thread context with a
bounded scan and a fallible retry.


What the model buys
-------------------

proc/pager_model.lean is a sequentially consistent specification
of critical sections like the caller abstraction in mm_calls.lean.
Fits uses page indices. splitAtPage, change and splice_ok give
the table operations including holes, the extra boundary gets
and the retired list's puts, per vnode. lookup_unique and
byte_bounds connect membership to an unambiguous page and the
byte limit. change assumes the caller checked the new protection.
Splice assumes the replacement fits its window.

Step projects onto one page with arbitrary attempt ids. Start
snapshots and pins, unlock clears the local lock list and oom
ends an attempt without a frame. Read saves the pinned vnode's
rounded EOF with the result. read_snapshot ties that observation
to B. install_safe requires data below that EOF, matching Area
(including handle), permitted access and an empty PTE. eof_bus
covers a current page wholly past the end. stale_rejected rules
out a different or missing record. same_record permits publication
despite unrelated edits. resolve, winner and lost_race
cover the atomic validation and publication decision.

Edit models a splice revoking the projected PTE. splice_step
embeds the table edit. A truncate changes only the vnode's size.
Retained translations across VMA edits, fork's frame shares and
shared revocation lie outside this first-fill model. conservation
holds at every prefix. pin_identity and provenance track the
temporary vnode pin separately from the table ledger. The model
compares handle identity but counts only vnode pins. Each id
names a fresh allocation lifetime. transfers and frame_balance
account for later drops. terminal and one_shot prevent reuse.
pager_unlocked covers the read. No eventual reply is assumed.

The model assumes serialized validation, fresh lifetimes and
working reference primitives. It does not verify actual lock
bodies, filesystem bytes, daemon behaviour, word arithmetic,
TLBs, the HAL or any emitted C. The frame count proof lives in
memory_management/page_alloc/share.lean (older surveys call it
vm/share.lean). Leave Guarantees.lean's running-kernel census
unchanged until the programs and their links exist.


Cut order and acceptance
------------------------

g2, PEB-1204. Start with the two uaccess modes and regression
tests above. Extend proc/mm.lean, mm_gen.lean, mm_* proofs,
mm_calls.lean and mm_ref_sim.py with VMA pins and fork failure.
Emit splice and fault decisions from new proc/vma.lean and
proc/pager.lean. Prove lookup equivalence, checked arithmetic,
no stale publication, error cleanup and the lock trace against
the model. Keep allocation, accessors and syscall glue in
mm_alloc.c, mm.h and sys.c. Extend vm/space.lean and space.c/h
at their existing emitted and trusted boundaries, prove empty
install, trim exclusion and shootdown. Wire hal/user.c, signal.c,
files/vfs.h, vfs.c and the three filesystem adapters above.
Update concurrency/LOCKORDER, syscall/ABI.md and local invariants.
Regenerate from Lean only. Add user/t_mmapfile.c for close/unlink,
offsets, holes, EOF boundaries, handler address and code, W^X,
fork isolation, DONTNEED and fixed replacement. Barrier a FUSE
READ reply across protect, unmap, same-address replacement and
a rival fill. Test stale errors, abort and low-memory unwind.
Verify that unrelated discards do not restart a read. Measure
t_gohello and t_gotimers before and after the change, including
VMA high water, fast-path hits and absent-fault scan lengths.

In the V2.g2 cut, syscall/ABI.md must document the temporary cost.
Until the shared page cache (V2.g4, PEB-1207) and clean-page
eviction (V2.g5, PEB-1208) land, every touched private file page
takes a private frame per process, unreclaimed under pressure.
Program text is not yet shared across processes. Mapping and
touching a file larger than RAM ends in OOM SIGKILL.

g3, PEB-1206. Change exec_load.lean, exec_load_gen.lean,
exec_load_prims.h, exec.c and the mm proofs as above. Retain
ehdr_within, phdrs_within, field_index, set_result and no_wrap.
Replace frame_page, tail_page, fill_within and zero_tail by
interval, byte-source and clipped-tail proofs. Test t_exec,
t_execimg, t_execrace, t_bigroexec, t_bssexec and new sparse
images exceeding both old caps, overlapping headers, PHDR,
SIGBUS and denial lifetime. Include Go startup and failed exec.

Remaining V2 work, proposed cuts

  g4, PEB-1207. Design shared pages and MAP_SHARED first. Add
  files/page_cache.lean and proc/rmap.lean, emitted pin,
  publication and reverse-walk decisions, trusted storage in
  files/tmpfs.c and initramfs.c. Extend tmpfs_pages.lean and
  vm/space.c fork handling. Prove unique slots, no shared COW,
  lifetime through invalidation and no stale TLB after shrink.
  user/t_mapshared.c covers alias writes, fork, truncate/regrow,
  private pages and last close.

  g5, PEB-1208. Add files/reclaim.lean, emitted isolate/recheck/drop,
  and trusted allocator retry glue in memory_management/page_alloc.
  Prove bounded scanning, dirty exclusion and last-reference
  safety with share.lean. user/t_mappressure.c refaults clean
  pages under pressure and checks private and tmpfs bytes.

  g6, PEB-1205. Put the COW mark in the VMA. Join the caller
  and count proofs, attach the emitted claims to Guarantees.lean,
  audit all trusted boundaries and add
  user/t_maprace.c for simultaneous faults, clone, exec, truncate,
  replacement and exit. Repeat the lock audit and stress OOM.

For each new judge register user/Makefile, user/initramfs.manifest,
root USER_PROGS and test/diff/run.sh. Compare deterministic t:
lines to Linux 6.12, isolate deliberate differences on d: lines,
and keep allocator failures and internal counters in boot or host
tests. Run make, test/boot/run.sh build/kernel.bin and
test/diff/run.sh build/kernel.bin for kernel cuts.
