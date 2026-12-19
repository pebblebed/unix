File invariants.

This directory is the file layer: the virtual filesystem (vfs.h,
vfs.c, and the references to vnodes and to open files, vnode.lean
emitted as vnode.c, with vnode_prims.h its calls through the tables
of operations), descriptor tables (fdg.lean emitted as fd.c, fd.h, with
fd_alloc.c making and freeing them) and filesystem contexts
(fscontext.lean emitted as fscontext.c, with fscontext_alloc.c
making and freeing them), the
copies between user memory and a file (rw.lean, emitted as rw.c),
the first filesystem (initramfs.c, over the archive the boot loader
places in memory), the tmpfs (tmpfs_dir.lean and tmpfs_pages.lean
emitted as tmpfs_dir.c and tmpfs_pages.c, with tmpfs.c the glue: the
first filesystem that can be written) and the first devices
(memdev.c over mem.c and the random generator for major 1,
consdev.c for the console until it is a terminal). The primitives
the proved dispatcher invokes are in calls.c.
PLAN.md, item 13 and decision 16.

Access checks
-------------

vfs_search_step checks search permission even for dot and dot-dot.
On denial it drops the same input reference as a failed step.
access_resolve scopes the real-ID choice to the calling thread's
walk, including symbolic links. A permission check uses one
credential snapshot. No proc_lock is held across vnode operations
or user copies. The effective pair alone is one atomic word, also
used when filling Unix peer credentials and FUSE requests.

tmpfs serializes inserts, removals, renames and ownership or mode
changes under its mutation lock. Recheck sticky entries there
before changing either name. The VFS checks permissions on held
vnodes. Multiple checks in a syscall can see different snapshots.
For FUSE, the daemon owns final serialization of its mutations.

A single-threaded FUSE server may read the requester's groups via
/proc/PID/task/PID/status. If it serves the root, asking it to
look up proc again would block both parties. After mounting on a
direct child of that root, mount_remember verifies the name and
covered vnode. mount_child pins that vnode under mount_lock for
the normal crossing. The name is cleared on reuse or pivot. This
shortcut assumes stable covered names. It handles absolute paths
with a single non-dot-prefixed component, including /proc.

The layer is three tables of operations, each an interface with a
contract written here, and a core that calls through them. A
filesystem, a device or a kind of open file is added by filling a
table and is listed below against its contract; the core does not
change. The contracts are what the core relies on and what every
implementation guarantees, so a reader of one filesystem has this
file and that filesystem's, and the proofs over the core (owed; the
proof backlog) are against the contracts as abstract bodies
(model/Refine.lean), each implementation's obligation being to
refine them.


Definitions
-----------

Vnode: a filesystem's object as the core sees it (struct vnode): a
type and mode (S_IF* and the permission bits), an inode number, a
size, a device number for a device node, a link count, the mount it
belongs to, a count of references, and the filesystem's private
data, with the filesystem's vnode_ops; for a symbolic link, its
target (`link`: NUL-terminated, at most PATH_MAX_KERNEL - 1 bytes,
the size its length, written before the vnode is reachable and
never after, so read with no lock). The core never looks inside
a filesystem's data.

Open file (struct file): the state of one open: the vnode (none for
a pipe), the flags (the access mode's two derived modes, O_APPEND,
O_NONBLOCK, O_NOATIME and FILE_STREAM for a stream), the position
with its lock, a count of references, the operations' private data,
and its file_ops. Shared by dup and across fork.

Descriptor table (struct fdtable): a group's slots, FD_SMALL (64)
when the table is made and FD_MAX (1024, which prlimit64 reports as
RLIMIT_NOFILE, by that name) from the first install, reserve or
dup2 that needs a slot at or above FD_SMALL, which grows the table
once inside a section of its lock (PLAN.md, c26 and c26b; a copy
has its source's size; no table shrinks); each slot empty or a
reference to an open file, with a close-on-exec bit and a reserved
mark, in a storage the table names, under one adaptive lock; a
count of the groups sharing it. A growth that finds no memory
answers ENOMEM and changes nothing. A slot is reserved from fd_reserve to the
fd_commit that puts a file in it or the fd_unreserve that gives it
back: taken, and naming no file (Linux's get_unused_fd_flags,
fd_install, put_unused_fd).

Filesystem context (struct fscontext): a group's root and current
directory, each a vnode reference under one adaptive lock, an
independently exchanged umask and a count of the groups sharing it.

Mount (struct mount): a filesystem instance: its type, its root
vnode (one reference), the vnode it covers (one reference; none for
the root mount), its device number, and whether it is read-only
(rdonly: 0 from mount_alloc, written by the filesystem's mount
before the record is published, and after that only by a remount
under the mount lock — FUSE by MS_RDONLY, tmpfs by MS_RDONLY or ro, and
by its remount, "A tmpfs's remount", below). The records are a pool
of MOUNT_MAX, linked into one list at boot for good; a record is
free, claimed, or published (its root set). The initial image keeps
its root reference for life. A pivot can change which mount is
the namespace root and give the initial image a covered vnode. A
mount made after boot has its words written and taken
out again under the mount lock ("The mount table after boot",
below). The mount table is the list of records; the root mount is
the namespace's root.

Path walk: the resolution of a path to a vnode by the core:
absolute paths from the context's root, relative ones from its
current directory or from a directory descriptor (the at-calls);
each component looked up by the directory's filesystem, "." and
".." by the core (".." at the namespace's root is the root; at a
mount's root it continues from the covered vnode), a vnode a mount
covers replaced by that mount's root. A symbolic link that a step
arrives at (mounts crossed first, as Linux orders it) is followed:
always where it is not the path's last component, or a slash comes
after it, or it is met in another link's target; as the last
component where the caller follows (PLAN.md, F4f): stat, faccessat,
chdir and execve follow. lstat, newfstatat and faccessat2 with
AT_SYMLINK_NOFOLLOW, and readlinkat answer a last link itself.
openat follows unless O_NOFOLLOW or an exclusive create (O_CREAT
and O_EXCL without O_PATH) asks for the link itself. With a
trailing slash a create walks only to the parent, so the walk
never reaches the last name.
An absolute target starts at the context's root and a relative
one at the directory the link is in. The rest of the path follows
the target. At most SYMLINK_MAX (40, Linux's
MAXSYMLINKS) links are followed in one walk and the forty-first is
ELOOP, which is also what a loop of links answers. A component
longer than
NAME_MAX is ENAMETOOLONG where it would be looked up in a directory
and ENOTDIR under anything else, as on Linux; a path longer than the
dispatcher's PATH_MAX_KERNEL (EXEC_STR_MAX) is ENAMETOOLONG before the
walk, where Linux allows 4096 (so "file/" followed by a name too long
is ENAMETOOLONG here and ENOTDIR there: the one difference left, and
the limit's). What forty-one forms of path name, and with which
error, is compared with the reference kernel line for line
(user/t_file.c, "names"): slashes repeated and trailing, "." and ".."
anywhere, ".." at the root, through a file, through a missing name,
relative and absolute, the empty path.

Chunk: the calling thread's chunk buffer of SYS_WRITE_MAX bytes
(threads/thread.h, exec_buf::chunk), through which every byte between
user memory and a file passes, but for a staged write's.

Sets: a select's descriptor sets, three in and three out of
SEL_SET_BYTES = FD_MAX / 8 bytes each, with the time left after
them, in the first bytes of the calling thread's pack area
(threads/thread.h, exec_buf::pack) for the length of the call. The
pack is execve's strings and is idle outside an execve, which reads
only what it packed after exec_begin reset it.

Above SYS_WRITE_MAX, pipes, record files and FUSE regular files use
one FRAME_OWNER_STAGE frame for copies of up to PIPE_BUF bytes.
The emitted writeLoop returns the frame on every exit. A pipe takes
each piece whole. A record can gather the entire call. A FUSE file
gathers up to eight pages per batch and can commit several batches.

Modes of an open file: derived from the access mode at open as Linux
derives them, by (flags + 1) & O_ACCMODE: O_RDONLY reads, O_WRONLY
writes, O_RDWR both, the fourth value neither; O_PATH neither. read
on a file without the read mode and write without the write mode
are EBADF.


Relies
------

The dispatcher hands a primitive here a user range only after
checking that it lies inside the user half and is bounded, and hands
a path only after copying it into the thread's path buffer through a
checked site (syscall/INVARIANTS.md, sites_checked): read, write and
getdents64 receive the whole checked range, and poll and ppoll the
whole range of their pollfds, `8 * nfds` bytes with nfds at most
POLL_MAX_FDS; the structure copies go
through the thread's scratch area; getcwd's copy out is of the
length the primitive reported, which the dispatcher proves at most
the checked size.

The HAL's copy primitives move bytes between a kernel buffer and a
user range through the user-access sites, reporting a fault as a
count (arch/INVARIANTS.md, "User memory access"), with the calling
thread's space installed.

The slab gives and takes objects, and the frame allocator frames,
answering FRAME_NONE rather than waiting (memory_management/INVARIANTS.md);
the adaptive lock gives mutual exclusion (concurrency/INVARIANTS.md).

The boot loader places the initramfs in memory and the boot
allocator keeps its pages out of every allocator for the kernel's
life (memory_management/boot_alloc.c, boot_module).

A thread group names its descriptor table and filesystem context
and drops them when its last thread leaves (proc/INVARIANTS.md).


Guarantees
----------

User memory. The file layer touches user memory at exactly five
sites, the copies of rw.c (vfs_copy_out_chunk, vfs_copy_in_chunk,
vfs_copy_in_stage) and of pollscan.c (copy_in_scratch of a pollfd,
copy_out_scratch of its revents), through the HAL's primitives, with
the chunk buffer, or for the third the write's stage frame, or for
the last two the thread's scratch area, as the kernel side; every
other function of the layer, and every filesystem's and device's
operation, sees kernel buffers only. Proved for the copies
(files/rw.lean, copy_within): in every reachable state, at the copy
out the chunk `[p + i, p + i + got)` has `i + got ≤ n` and
`got ≤ SYS_WRITE_MAX`, and at the copy in `[p + i, p + i + k)` has
`i + k ≤ n` and `k ≤ SYS_WRITE_MAX`, and at the stage's copy in
`i + k ≤ n` and `k ≤ PIPE_BUF` (copy_stage_within), so with the dispatcher's
`p + n ≤ USER_TOP` (dispatch.lean, read_checked, write_checked)
every byte copied lies inside the user half and inside the range the
program named. The three loops are the one text (readLoop for read
and getdents64, writeLoop for write; calls_eq lists their calls), and
the chunk primitives behind them (vfs.c) check each implementation's
count against the chunk and panic on a violation, which is what lets
the model draw the count below k + 1. A read peeks a piece chunk by
chunk and commits it when it ends (PLAN.md, p3): its count is at most
n where it is answered (count_within) and changes only at a commit,
to the bytes copied out, and at a fault's keep (done_writes); it
waits only for its first byte (vfs.c's file_read_peek: past it, a
file with a poll operation is read only when poll answers it would
not wait, but a record file, whose read resumes the record it
began). A pipe's read end has its own peek and commit (a piece is the
rest of its oldest record or of the bytes the call still wants, taken
only at its commit); every other file's piece is one chunk. A read and
a write of a pipe's file hold its call mutex across the call
(file_read_begin and file_read_end, the write's, in vfs.c: calls with
no result in rw.lean's text), and a write whose copy in faults returns
the file's file_write_fault result. A pipe uses pipe2.lean's
`writeFault`. FUSE can keep the copied prefix. The fault_prefix
theorem proves that subtracting the uncopied suffix cannot wrap and
that the prefix ends within the checked range. Other files answer
EFAULT unless earlier pieces made progress. The copies are
emitted as well (syscall/ucopy.lean, vfs_copy_out_chunk and
vfs_copy_in_chunk: the chunk they are given is the range they ask
the HAL for, at most the chunk buffer), and
syscall/ucopy_sites.lean joins the dispatcher's check, the loop's
chunk and the body's copy to the HAL's machine (chunk_copy_out,
chunk_copy_in); the stage's body is emitted and proved alike
(ucopy.lean, vfs_copy_in_stage, stage_within: at most PIPE_BUF, the
frame's), and its join there is owed (PLAN.md, the pipe's row).
Proved for poll's scan likewise (files/pollscan.lean, PLAN.md c24):
in every reachable state, at the copy in of a pollfd `q = p + 8 i`
with `i < nfds` (copy_in_within) and at the copy out of its revents
the same (copy_out_within), so `[q, q + 8)` and `[q + 6, q + 8)` lie
inside `[p, p + 8 nfds)`, the range the dispatcher checked
(dispatch.lean's clause at sitePoll and sitePpoll), and
syscall/ucopy_sites.lean joins it to the HAL's machine
(scan_copy_in, scan_copy_out). A scan makes at most nfds passes
(passes_bounded), so at most nfds examinations and 2 nfds copies; its
count is at most nfds (ready_bounded), and its answer is EFAULT or
the count (result_is).

No file is resolved in interrupt context. A path is resolved, a
lock of this layer taken and a filesystem's operation called by a
thread, unmasked: never by a stub, a cross-call's handler or the
scheduler's pass (the tree's words for a handler's "top half":
INVARIANTS.md, "Stub", "Interrupts are threads"). The owner,
2026-11-25: "Nobody should be resolving files from the "top half"
of the interrupt handlers. (Please prove and assert this.)" By
kind (concurrency/INVARIANTS.md, "No lock above the core is touched
masked", has the lock's half and all that is read):
  Proved (files/unmasked.lean, files/unmasked_lend.lean,
    concurrency/unmasked_rest.lean, concurrency/unmasked_lend.lean,
    model/FlagStmt.lean; Guarantees.lean, "Interrupts are
    threads" and "Stubs are bounded"): no instruction and no `.call`
    text of this layer's emitted programs writes the interrupt flag
    (`never_masks` and statement-level `stmtFlagFree`, closing the
    `.call ... .skip` hole that compiled instructions alone cannot
    see), so a CPU that enters one unmasked is unmasked at every
    acquire of its lock, through the section and at the release:
    tmpfs_dir_unmasked and tmpfs_rename_unmasked (a tmpfs's name lock), tmpfs_held_unmasked
    and tmpfs_held_unmasked_lend (a tmpfs's held count, abstract and
    hand-off), tmpfs_pages_unmasked (a tmpfs file's index, under its
    node's lock), mtabd_unmasked (the mount lock), fuse_node_unmasked,
    epoll_unmasked, pipe2_unmasked, fscontext_unmasked and
    fdg_unmasked (each of the listing with the previous lock's bodies
    too, and of the one with the hand-off bodies, the kernel's lock,
    files/unmasked_lend.lean), unixname_unmasked (the local sockets'
    names, n2f.2's), vnode_unmasked (the references and the walk:
    vfs_step, vfs_walk and its loop), and vcount/calls_fdg/walk.
    Caveat: `Unmasked` and `stmtFlagFree` are checks on names, so a
    trusted callee that masks internally under another name (such as
    the cross-call `xcall2`/`xcall_issue` or `fpu_sync`) is outside
    the theorem and is accounted for separately in
    concurrency/INVARIANTS.md and arch/x86_64/hal/intr_off_max.lean.
    And the stubs' programs name nothing of this layer
    (`*_clean`: no call and no primitive of a stub mentions a stem
    of fileWords, a reading of the names files/ exports).
  Checked by every build (tools/stubcheck.py): from every stub
    and from the scheduler's pass, the linked kernel's call graph
    reaches no function whose code the linker's map places in an
    object under files/. Exact, of the object code, where
    fileWords is a list of names.
  Asserted at run time: at every acquire and release of every
    lock of this layer (concurrency/lockorder.c), and, in every
    build, at each entry of path resolution: files/vfs.c's
    vfs_lookup, vfs_lookup_root, vfs_lookup_parent and vfs_path_of
    panic when entered masked (resolves_unmasked), since a walk on
    the initramfs alone takes no lock for the first to see.
  Read: the trusted C of this layer between those points
    (calls.c, vfs.c, tmpfs.c, the FUSE and socket glue), which
    calls no function that writes the flag.

Executable exclusion (`[PEB-1198]`). Each vnode starts with
writecount zero. It equals the number of writers minus the number
of executable holds. At least one of those numbers is zero. Every
unit has a live vnode reference behind it. The finite memory for
files, threads and mms bounds both totals below INT64_MAX.

A writer increments a nonnegative word, an image decrements a
nonpositive one. Both retry a failed CAS from the observed word
and refuse the opposite sign with ETXTBSY. Release always moves
one unit toward zero. files/wcount.lean proves this accounting and
exclusion for the atomic transitions (`conservation`) and that a
parent image suffices for another image hold (`fork_allowed`).
files/wcount_sim.c checks the trusted C helpers against separate
holder counts on the host. The sites are trusted too.

  file_for_vnode takes a unit for a regular writer or O_TRUNC
  before vnode_ops.open, covering tmpfs and FUSE. It returns the
  unit on failure or after a read-only truncation. Otherwise
  file_release returns it at the last file_put, even after a
  failed file_ops.open or fd_install. Dup shares that file.
  The mount's wopen count still serves remount alone.
  sys_truncate holds a temporary unit across the size change.
  ftruncate and writes already hold the writer file. O_PATH,
  ordinary readers and name changes take no unit.
  proc/exec.c takes the opposite unit before reading the image.
  See proc/INVARIANTS.md for the transfer to the mm.

References. A vnode's count is the number of open files over it,
filesystem contexts naming it as root or cwd, mounts naming it as
root or covered, address spaces naming it as their running program's
executable image (struct mm::exe; proc/INVARIANTS.md, "The mm's
count", `[PEB-1121]`), and path walks holding it, each taken by
vnode_get and dropped by vnode_put; the filesystem's release runs at
zero, by whoever dropped the last reference, with no lock held. An open
file's count is the number of descriptor slots naming it across all
tables plus the callers inside an operation on it (fd_lookup takes
one, file_put drops it); the file is freed at zero, after its
release operation, and its vnode reference dropped. A descriptor
table's and a context's count is the number of groups sharing it; at
zero the table closes every slot and the context drops its two
vnodes. Proved for open files and tables over fd.c's text, the
growing table's (files/fdg.lean's `progC`, the lock's real bodies;
files/fdg_cinv.lean carries the specification's proof to them by
model/Refine.lean, files/fdg_tso.lean to x86-TSO; for any number of
CPUs; carried to the LENDING bodies too, PEB-1099, S4b, sequential
consistency only, the x86-TSO theorems staying of the present bodies,
PEB-1125, part 2: files/fdg_lend.lean, fscontext_lend.lean and
tmpfs_held_lend.lean their files' theorems, calls_fdg_lend.lean the
joined program's refinement, calls_fdg_inv_lend.lean the nine
theorems read off it and fdg_thm_lend.lean files/fdg_thm.lean's ten
and the two counts, not `access_out`, which stands on the x86-TSO
argument's check of every instruction; under the lending contract's map, which keeps every word but the
lock's own, fdg_lend.lean's view excludes the table's three logical
words, slot, cloex and resv, by name, where the present one excludes
them by not keeping them; SINCE THE LENDING SWITCH, PEB-1099, S5,
2026-12-04, THE LENDING BODIES ARE THE KERNEL'S LOCK: the `_lend`
forms are the theorems of what the kernel links, Guarantees.lean
cites them, and `progC`'s, files/fdg_tso.lean's and
files/calls_fdg_tso.lean's are of the previous lock's bodies, a
model, so that of the kernel's descriptor table and its calls
there is no x86-TSO theorem: concurrency/INVARIANTS.md, "The
adaptive lock's contract", WHAT THE SWITCH WEAKENS, (1)), each of a state the program reaches beside a state of the
logical program, whose slots, flags and marks are this memory's
storages' words through each table's storage and size:
c_open_file_count, a file's count is the slots naming it in every
table (shared, copied or being closed) plus the references the CPUs
hold (in an operation, or the caller's); freed_unnamed
(files/fdg_thm.lean), at count zero no slot names it and no CPU
holds it, so it is freed exactly when the last reference goes;
named_live, a file a storage's slot below its table's size names is
not freed; get_live, every file_get (the copy's, the lookups', the
dup2's) is of a file a slot under the lock names; c_table_count, a
table's count is the shares held; teardown_alone, while the last put
closes a table with no lock, no other CPU holds a share of it or has
a stake in it (its lock, a copy into it, its allocation). Proved of
the reserved slots, over the same text: c_reserved_empty
(files/fdg_cinv.lean), a reserved slot's own word in its storage is
empty, so it holds no reference (the count counts none for it) and
no lookup, close, copy, exec or teardown finds a file in it;
reserved_count and reserved_alone, a slot's mark is the number of
CPUs holding it reserved, which is at most one, so a reserved slot
is one CPU's from the reserve until it is committed or given back
(a CPU holds at most two at once in the proof's test, both in its
own table); handout_unreserved, fd_install's and fd_dup2's stores of
a file and each fd_reserve's store of the mark are to a slot whose
mark, in the storage the section loaded, is clear, read under the
lock still held, so a reserved slot is not handed out again;
reserved_unseen, fd_lookup's load of a reserved slot reads no file
and gets nothing. Proved of the table's size: size_read, fd_size
answers the size the table has at its release, FD_SMALL or FD_MAX,
of a table with a storage, the caller holding its lock, so a growth
on another CPU is wholly before the answer or wholly after it
(size_read_tso and size_unpending_tso the same under x86-TSO: no
other CPU has a store to the size pending); select cuts its
descriptors to it (files/calls.c), as the reference kernel cuts n to
its table's max_fds. The statements differ from those of the table
of one size this text replaced, whose slots were its own words, by
where a slot is: the logical state's word or the storage's.
fd_commit and fd_unreserve rely on their caller: the slot is one it
reserved in this table and has neither committed nor given back (fd.h),
which the proof's test does and each emitted caller's own theorem says
of its text (pipe2call.lean). The proof's test has, beside its
twelve operations on a table, two in the shapes of the call layer's
texts (grain c16;
every theorem of this paragraph is of the test with them) and the
size's read (c26c):
sys_fcntl's, of which sys_dup's is one arm (a file looked up and
held while it is installed, or while the descriptor's flag is read
or set in a second section of the table's lock, and put unless a
slot took it), and sys_pipe2's with its two second halves (two files
made, a slot reserved and then a second, the record of them kept and
read back, then both committed, or both given back and both files
put; a reserve that fails gives a first slot back and puts both).
The link of those callers' own runs to this invariant is proved
("The calls joined to the table", below): at each fd_commit and
fd_unreserve of sys_pipe2's three the slot is marked and held
reserved by the calling CPU and by no other (resv_own_at), which is
what fd.h requires of the caller, there a theorem and no longer a
contract. The model of a file's
count is file_get and file_put as an atomic increment and a
compare-and-swap decrement (the count at one is the last: the
release and the free act on nothing fd.c reads), which is their
emitted text (vnode.c, below; they were vfs.c's, trusted, when
the first table was proved), and of fd_alloc.c
a storage no one has with every slot, flag and reserved mark zero
(fdslots_new), a table no one names with such a storage, its size,
its lock free and one share (fdtable_new, FD_SMALL slots;
fdtable_new_big, FD_MAX), and a free of a storage its one holder
gives back (fdslots_free) and of a table whose slots are empty and
whose last share is gone, its storage with it (fdtable_free),
trusted with that contract, and with this for x86-TSO: each of
them executes a locked instruction before it hands out or takes
back anything (files/fd_alloc.c's header says which), so the
caller's pending stores are in memory first.
A table is a struct fdtable from the slab, and a storage of
FD_SMALL slots is from the slab too (1024 bytes). A storage of
FD_MAX slots is FDS_PAGES (4) pages, past the slab's largest
class and a frame: fd_alloc.c takes a slot of the storages' arena
(vm/slot_arena.h; fdtable_slots slots of FDS_PAGES pages over one
stretch of the kernel virtual area that fdtable_init takes from the
region allocator at boot and never gives back), maps a frame of its
own at each page (kva_map, FRAME_OWNER_FDT) and zeroes it, and
frees by unmapping the slot's pages as one batch (kva_unmap_run),
giving each frame back zeroed and then the slot, whose number it
reads off the storage's address: vm/INVARIANTS.md's rules for a
slot's holder, kept by trusted C. Trusted too, read: the arena's
slots out at once are at most fdtable_slots = thread_cap + 1 (the
boot's cap on threads; fdtable_init fixes the count), a full
storage for each process with a thread that has its place and one
for the bare threads (a table has one storage; a growth takes the
full one while the table's is the slab's, and a copy of a grown
table is the new process's), past which the arena answers no slot
and the growth ENOMEM (vm/INVARIANTS.md, "The runs out at once",
has the reading). It assumes of the arena, and its
reading supplies the premise of each: that it frees only slots it
was handed, each once (slot_arena_step.lean's bad_dead, so the
arena's bad path is dead), and that a slot out is in one hand and
two holders' slots do not meet (slot_once, va_apart), so a
storage's pages are its own. It takes slab, or slotarena, kva
(frame under it) and frame, one after another, with no lock held
or with one table's lock (fd.c's fdtable_copy and fd_grow; the
files layer over vm's and memory_management's, concurrency/
LOCKORDER); each may sleep on those, a maker answers NULL when
memory is not to be had, and a full storage's free may sleep
across the unmap's shootdown, inside the growing table's section
when it is the growth's.

The descriptor calls read, write and getdents64 (files/fdcall.lean ->
fdcall.c; they were calls.c's, trusted) are one shape, get, use, put:
the file a descriptor names with a reference (fd_file, fd_lookup's),
its mode checked, the use under its position lock for a positioned
file, the one file_put. Guarantees, of each, run alone from any
answers of its primitives (shape_tr, model/Seq.lean): the result is
EBADF with no file or an O_PATH one (file_is_path, as Linux's
fdget_pos; grain c11), the call's errno on a failed check (EBADF for a
read or a write without the mode, ENOTDIR for getdents64 on a file
with no readdir), else what the use returned; a run that got a file
puts that file exactly once and one that got none puts nothing, and
the calls the text makes are the get, the O_PATH test, the check, the
lock, the use, the unlock and the put (calls_eq), so no other count is
touched; the use runs with the lock taken once and not released for a
positioned file, and on every path the lock is released as often as
taken.
Relies on fdcall_prims.h's contracts (calls.c: fd_file is the
caller's table's fd_lookup; the tests read f->flags and f->ops; the
position lock is taken and released for a file without FILE_STREAM,
a bit set at open that every later store to f->flags keeps, and none
of them touches a count) and on the
uses' (rw_prims.h). That these steps are fdg.lean's sixth operation's,
so that open_file_count covers a CPU inside the call, is proved
(files/calls_fdg.lean with calls_fdg_tab.lean and calls_fdg_sim.lean,
grains c10 and c26b; below, "The calls joined to the table").
lseek is a fourth instance of that shape (grain c2): ESPIPE on a file
with no lseek operation, the operation under the position lock
(file_has_lseek, file_lseek). fstat and ioctl are a second shape, get,
use, put, with no check and no lock (shape2_tr): the result is EBADF
with no file, for ioctl also with an O_PATH one (Linux's fdget; fstat
takes one, as fdget_raw), else what the use returned (fstat:
file_stat, calls.c's stat_of of the file and its vnode into the
scratch area; ioctl: file_ioctl, below). A run that got a file
used it once unless it refused it and put that file exactly once.
The calls are the get, ioctl's O_PATH test, the use and the put.
Both sys_ioctl_len and sys_ioctl take a uint32_t request. Thus
the size lookup and the operation see the same low word.
For FIONBIO, file_ioctl checks the four bytes at arg and copies
them in after the descriptor checks, with the file held and no
lock. A fault leaves the flags alone. Zero clears O_NONBLOCK and
any other value sets it, one atomic update of the shared open file
that preserves every other bit.
FIONREAD also bypasses the dispatcher's copies. The file pins the
object while file_ioctl fills four scratch bytes, then copies out
only on success, with no lock held. For regular files it subtracts
the position under its lock, modulo 2^32. tmpfs holds the data
lock too. FUSE gets the size by GETATTR before taking the lock.
Both pipe ends and FIFOs sample len under the ring lock. AF_UNIX
streams use the receive ring's len. Record sockets inspect message
lengths under that lock, the first for datagrams and the sum for
sequenced packets. No message or passed file changes hands.
Other requests go to the file's
ioctl over the scratch area or return ENOTTY when it has none.
FUSE clone takes and drops its own source file reference within
the operation, even when the two descriptors name one file.
The fdcall_prims.h operations preserve the caller's reference.
The link to fdg.lean is the same theorem for all six.

The calls joined to the table (files/calls_fdg.lean, calls_fdg_tab.lean,
calls_fdg_sim.lean, calls_fdg_ci.lean; proof only), over the growing
table's program (files/fdg.lean's progP, its slots, flags and marks
the storages' words). Where a slot moved into a storage a guarantee
is said of the logical state's word or of the storage's
(freed_unnamed_j, call_live, resv_own_at of the word the C stores to;
PLAN.md, c26b, step 2); Guarantees.lean cites these. The program:
every CPU, forever, makes
any number of descriptor calls, then the first part of a round of
fdg.lean's own test, then, where that round ends with one of its last
two operations or neither, sys_dup or sys_fcntl, sys_pipe2 with its second
half, or nothing; the round ends also with the size's read (c26c).
A call is fdcall.lean's statement for sys_read,
sys_write, sys_getdents64, sys_lseek, sys_fstat or sys_ioctl,
fdtab.lean's for sys_close, sys_dup2, sys_dup3 or sys_dup,
opencall.lean's for sys_openat, fcntl.lean's for sys_fcntl, or
pipe2call.lean's for what the dispatcher runs (sys_pipe2, its copy, then
sys_pipe2_commit or sys_pipe2_abort), as emitted, with fd_file,
fd_lookup, file_put, fd_table, fd_close, fd_install, fd_get_cloexec,
fd_set_cloexec, fd_reserve, fd_commit and fd_unreserve given the bodies
fdg.lean proves, pipe_create the making of two files with one reference
each or of none (pipe.h's contract, as a body), the three primitives
that answer a test in sys_fcntl and sys_pipe2 a choice (file_is_path,
pipe2_flags_ok, the dispatcher's copy), and every other primitive the
body its own module gave it, any answer; the calls' texts are unchanged
(calls_texts, calls_texts2). What the environment picks before a call
(the descriptor; sys_fcntl's request; the install's flag and lowest
slot; the flag to set; each commit's flag; fd_dup2's flag) is any value,
the texts' own arguments among them; sys_dup2's two descriptors are
picked before the call into the test's own locals and handed by the call
to fdg.lean's operation, its sixth when they are equal (the lookup and
the put) and its eighth when they differ (fd_dup2), chosen at the first
call on the table. Guarantees, of every state that program reaches, for
any number of CPUs, over the lock's specification, sequentially
consistent: joined, the state is related to one fdg.lean's program
reaches, with the same slots, flags, marks, counts and lock owners, each
CPU at a mapped place with the same values of fdg.lean's locals, so
fdg.lean's invariant holds of it (joined_inv); open_file_count, a file's
count is the slots naming it in every table plus the references the CPUs
hold, a CPU inside one of the fifteen calls among them; freed_unnamed,
at count zero no slot names the file and no CPU holds it, inside a call
or out; call_holds, from a call's test that found a file to its put, at
every instruction of the O_PATH test, the check, the position lock and
the use, the CPU holds exactly the file it got; call_file and call_live,
that file is not NULL and its count is at least one, so it is not freed
under the call (those three of the first seven calls); call_holds_hf,
inside sys_dup or sys_fcntl, from the test that found a file to its put
or to the store that hands it to a slot, the CPU holds that file, it is
not NULL and its count is at least one; call_holds_ab, inside sys_pipe2
and its second half, the dispatcher's copy between, from the first
reserve to the first put or the first commit, the CPU holds both files
pipe_create made and each count is at least one; resv_own_at, at each
fd_commit and fd_unreserve of sys_pipe2's three, at the store that takes
the mark away, the slot named is below FD_MAX, is marked, and is held
reserved by this CPU and by no other. How: each instruction of the
program is checked a stutter (it writes no word and no local fdg.lean's
program has: the checks, the lock, the use and the results are these), a
match (fdg.lean's own instruction at the mapped place), or one of
forty-two places argued by name, where fdg.lean's program takes the
steps its round has and the call's text has not, or the two test different
locals that are equal (model/Sim.lean); sys_pipe2's three have none,
fdg.lean's fourteenth operation being their text test for test, and
sys_dup and sys_fcntl four between them, and sys_dup2 and sys_dup3 ten,
with two facts of regions of their text (inside their arms the CPU has a
table; the descriptors it hands over are below the choices' bound), and
sys_openat five, with one fact of a region of its text (the open's
answer a function of the making's exchange) and three of fdg.lean's read
with its invariant (the install's answer a slot or an error where its
ways out meet; the file made, a file; the file the round drops, a file).
In sys_openat the resolve and the five tests are a choice of their
answer, the open fdg.lean's making of a file (a file of the test's taken
from count 0 to 1, or none and ENFILE), the install fdg.lean's on the
caller's table and that file, its flag and lowest slot any. Relies on
what the modules joined rely on: fdcall_prims.h's, fdtab_prims.h's,
fcntl_prims.h's and pipe2call_prims.h's contracts and pipe.h's, now for
this alone, that calls.c's functions are the bodies the model gives them
(fd_file and fd_table the calling thread's table; the tests, the
position lock, the uses and the status flags reading and writing nothing
of a table or a count; pipe2_kept answering what the thread's last
pipe2_keep stored, with nothing between the two halves but the
dispatcher's copy: the model's record is five locals of the CPU that
only those two assign). With the lock's real bodies (grain c18;
files/calls_fdg_inv_tab.lean and calls_fdg_inv.lean): every guarantee
above holds of the same test over adaptive.lean's acquire and release,
as the C calls them (progR, 5200 instructions): it is refined to the
test over the specification by the lock's contract, as fdg_cinv.lean
is (model/Call.lean: the pc map constructed from the test's
statement, the lock's private words and locals dropped, no check of
the inlined program), and the map composed with c10's is the
relation; the
statements are those above, each CPU read at the composed map's
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
place. Under x86-TSO (files/calls_fdg_tso.lean): fdg_foot.lean's
footprint over progR, its windows and its checks of the text read
through the composed map, so every state progR reaches under TSO has
its buffers-drained view reachable under SC (calls_tso), what may be
pending is a slot, flag or mark of a table its CPU has a stake in or
the count of a table it alone shares, and the file counts are in
memory as the view has them: open_file_count_tso, freed_unnamed_tso,
call_live_tso, call_holds_hf_tso, call_holds_ab_tso, and
resv_own_at_tso of the view. The calls' own instructions store
nothing, so the windows are fdg.lean's own sections. The vnode side
of sys_openat (vnode.lean's count across the resolve, the open and
the put) is the vnode calls' link below, in a program of its own.

The vnode calls (files/vncall.lean -> vncall.c) get, use and put
a reference. For sys_stat and sys_faccessat, at_tr proves the
result and the reference counts of atS for all primitive answers.
A bad stat flag or access mode gives EINVAL with nothing acquired.
For an empty name with AT_EMPTY_PATH and dirfd other than AT_FDCWD,
fd_file takes one file reference or fails with EBADF. This includes
O_PATH. The call uses that file once and puts it once. It never
looks up the descriptor again, even if another CPU reuses the slot.
All other names go through vn_resolve. A failed lookup returns its
error. Success gives one vnode, used once and put once. In either
arm the result on success is the use's answer. The calls and their
order are pinned by calls_eq. The joined program below includes
both arms and their puts.

The uses touch no count (vncall_prims.h and fdcall_prims.h).
file_stat is fstat's own primitive. A held file pins its vnode if
present, so file_access can use vn_access directly. With no vnode
both operations use calls.c's stream_stat. Socket modes include
execute bits. Pipe modes and the shared anonymous inode mode of
epoll and eventfd have none. Root passes read and write checks on
all four kinds regardless of which end of a pipe is open.
For statx the dispatcher validates flags and mask before path
input. statx_begin prepares an empty path for NULL with a
nonnegative descriptor and AT_EMPTY_PATH. sys_statx drops the
sync hints and calls sys_stat, including its held file path for
pipes, sockets, epoll and eventfd. stat_of saves a kstat prefix
and mount and birth details in thread scratch before the put.
The pinned vnode keeps its mount live. A tmpfs node's birth time
is fixed before publication. No pointer into either survives
the put. The stat calls copy just the 144-byte prefix. statx
packs a fresh 256-byte result with reserved words zeroed.

Which last link each follows is the get's text, pinned by calls_eq
(grain F4f): stat's and faccessat's atflags, readlinkat's
AT_SYMLINK_NOFOLLOW; resolve turns it into the walk's flag.
For access and faccessat the dispatcher passes zero flags. For
faccessat2 it first checks mode and flags with faccessat2_args_ok
(calls.c), before copying the path. AT_EACCESS changes no IDs here.
resolve handles the empty name at AT_FDCWD and tests
AT_SYMLINK_NOFOLLOW for the last component of a nonempty name.
readlinkat takes an empty path itself before resolve is asked, as
Linux's do_readlinkat looks it up from dirfd (grain c15; readlink_tr):
ENOENT for AT_FDCWD (the cwd, a directory), EBADF with no file,
ENOENT for a file with no vnode (a pipe) or a vnode that is no link
(vn_readlink's EINVAL), else vn_readlink's answer; the file got is
put exactly once, the vnode got is put exactly once, and resolve is
asked exactly when the path is not empty. Relies besides on
resolve_prims.h's resolve_path_empty and fdcall_prims.h's fd_file.
Trusted, read (calls.c, grain F4b): vn_readlink(v) is, for a
symbolic link whose filesystem has a readlink, that operation into
the thread's scratch area with n = SCRATCH_LEN, its count returned
and a count over SCRATCH_LEN a panic; EINVAL for any other vnode.
It touches no count. The dispatcher copies the target out, at most
the caller's size (syscall/dispatch.lean, grain F4c).

The calls joined to the vnode count (files/calls_vn.lean,
calls_vn_tab.lean, calls_vn_sim.lean; proof only; grains c22 and c23,
by the construction of "The calls joined to the table"). The program: every
CPU, forever, makes any number of calls, then a round of vnode.lean's
own test. A call is vncall.lean's statement for sys_stat,
sys_faccessat or sys_readlinkat, cwdcall.lean's for sys_chdir or
sys_getcwd, or opencall.lean's for sys_openat, as emitted, made by a CPU with both
of the test's hands empty, with resolve.lean's resolve as the body of
vn_resolve and its start_dir as the body of start_dir, and each call
that touches a count given the test's own text for it: file_vnode_get,
vnode_put, file_put and file_open_vnode vnode.c's functions on the
hand (the test's ninth, third, eighth and fourth operations);
vfs_lookup the test's thirteenth, vfs.c's lookup by its references,
the caller's put of its start and the result's way into the hand
after it; vfs_path_of its fifteenth, vfs.c's function by its
references, then any result; and the three that are another module's as this one sees
them: fd_file a descriptor's reference into the hand and another
given back (the seventh and the sixth: descriptors are the count fext
here), fd_install the hand's file given to a descriptor or an error
(the sixth and the eighth, or nothing), fscontext_set_cwd the hand's
vnode kept elsewhere and one kept elsewhere put (the first, third,
second and third: the contexts' words are the count ext here), and
fscontext_cwd a reference kept elsewhere into the hand and another to
that vnode given back (the second and the first). Every other call
answers a test or uses the vnode and is a choice of its answer. The calls' texts are unchanged (calls_texts). Guarantees, of
every state that program reaches, for any number of CPUs, under
sequential consistency and under x86-TSO as stated (the program's
only plain stores are sys_getcwd's two to the caller's own word, len,
which no instruction loads or exchanges, prog_dead; calls_tso, by
model/Erase.lean's ReachT_dead: a state reached under x86-TSO has the
CPUs, the contexts and, off len, the memory of one reached under SC,
its buffers holding stores to len only; the word len itself is
claimed nothing of): joined, the state is related to one
vnode.lean's program reaches, with the same counts, file words and
mount words, each CPU at a mapped place with the same values of
vnode.lean's locals, so vnode.lean's invariant holds of it
(joined_inv); vnode_count, a vnode's count is the references kept
elsewhere, the files' and the mounts' words naming it and the
references the CPUs hold, a CPU inside a call among them; file_count,
the same of a file's; freed_unnamed, at count zero nothing names the
vnode and no CPU holds it, inside a call or out; use_live, at each
use of a vnode by a call (vn_stat, vn_access, vn_readlink) the vnode
is not NULL, is the one reference in the CPU's hand, and its count is
at least one, so it is not released under the call; path_live, at
sys_getcwd's use (vfs_path_of) the vnode used is the hand's, the one
reference the CPU holds, and where it is a vnode its count is at
least one (the model's fscontext_cwd may answer none, which the C's
does not: fscontext.lean, never_null; so not NULL is not claimed
here); path_reach_joined (files/calls_vn_path.lean, proof only,
grain x-getcwd-vnode-path), vnode_path.lean's PathOK of every CPU as
the map sees it, its clauses reading the CPU's place through the map
and six locals the map keeps, no shared word: so at sys_getcwd's
copy of vfs_path_of (getcwd_copy: its pcs map into that function's)
getcwd_stops, getcwd_step_from, getcwd_next, getcwd_loop_zero,
getcwd_answer and getcwd_up_record say of a CPU inside the call what
path_stops, path_step_from, path_next, path_loop_zero, path_answer
and mount_up_record say of vnode.lean's (SC; the first and the fifth
under x86-TSO too).

The joined program also has the six-step bound after mount_up or
mount_rooted_at answers NULL (files/calls_vn_path.lean). In every
copy of the loop, up_step proves that each step of the CPU lowers
the positive rank by one and the last step exits the loop. The map
keeps the three locals m, c and x that the rank reads. At each pc
where the rank can be positive, up_table checks that the instruction
matches one vnode instruction. Other CPUs leave the rank alone.
Thus up_ranked and up_bounded give at most six of that CPU's own
steps on any schedule. This does not bound earlier crossings.

In the general simulation each instruction is checked as a stutter
(it writes no word and no local vnode.lean's program has), a match
(vnode.lean's own instruction at the mapped place), or one of three
cases. These occur where vnode.lean's program chooses an operation
and walks to it, where it chooses which lookup, and where, after a
lookup from no start, it tests for a start to put (the hand is empty
there: hand_empty, a fact of the joined text). Relies on what the
modules joined rely on, now for this alone: that calls.c's and
vfs.c's functions are the bodies the model gives them. Read, not
proved: vfs_lookup's text (vfs.c, trusted) against the test's
operation; that the tests and the uses (stat_of, the mode tests,
vn_readlink, cwd_is_dir, the open's flag tests) touch no count; and
the three bodies above for another module's function, which stand
where a program with that module's own instructions would have them.
In one sys_openat the two joins meet at file_open_vnode and
fd_install: files/calls_fdg.lean has the call's instructions with the
resolve a choice, the open fdg.lean's making of a file and the install
fdg.lean's own; this program has them with the resolve and the open
vnode.c's own and the install a choice. Each proves its module's
count across the call and takes the other's steps as any answer;
they are not one program. Owed: the calls over one program with
fscontext.lean's and fdg.lean's own instructions (files/vcount.lean's
kind of join, then this construction onto it), which would make the three bodies above
those modules' texts.

The calls on the descriptor table close, dup, dup2 and dup3
(files/fdtab.lean -> fdtab.c; they were calls.c's, trusted) take the
caller's table (fd_table, calls.c's files()) and call fd.c's
operations. Guarantees, of each, run alone from any answers of its
primitives (close_tr, dup_tr, dup2_tr, dup3_tr, model/Seq.lean): the
result, errno for errno the hand-written C's (EBADF with no table;
close and dup3 the table's answer, dup3 first EINVAL for oldfd =
newfd or a flag other than O_CLOEXEC, dup3_mask; dup EBADF with no
file, else fd_install's answer; dup2 with oldfd = newfd EBADF with no
file and newfd with one, else fd_dup2's answer); close and dup3 get
and put no reference; dup2 puts exactly the file it got; dup's file
got is handed to a slot (fd_install answered a descriptor) or put (an
error), exactly one of the two on every run; and the calls the text
makes are those and no other (calls_eq). Relies on fdtab_prims.h's
contract (fd_table is the calling thread's table, cleared only by its
own exit, and touches no count) and on fd.h's (fd_install takes over
the reference exactly when it answers a descriptor). The link to
fdg.lean's invariant is proved for all four ("The calls joined to
the table", above).

fchdir and chroot use the same directory check and reference
transfer as chdir (cwdcall.lean, change_tr). cwd_fd holds the file
through file_vnode_get and drops it on both outcomes. chroot
installs the directory in slot 0 and leaves slot 1 intact. The
context proof selects slot 0 or 1 in the same critical section
(fscontext_set.lean proves the effects for the printed bodies).
A cwd outside the new root reaches a self-parent and returns ENOENT.

The calls on the working directory, getcwd and chdir
(files/cwdcall.lean -> cwdcall.c; they were calls.c's, trusted), in
the same form. getcwd gets the cwd with a reference
(fscontext_cwd), takes its path into the scratch area with the bound
cut to SCRATCH_LEN (clamp_len, pack.lean's), and puts it; chdir looks
the path up and hands the vnode to the context (fscontext_set_cwd)
or puts it when it is not a directory. Guarantees, run alone from
any answers of their primitives (getcwd_tr, chdir_tr, model/Seq.lean):
getcwd's result is EPERM with no context, 0 when the path's answer
is a length, else that error, and *len is that length on success and
0 on every other path, no other word written; a run with a context
gets one reference and puts it exactly once, after the use. chdir's
result is EPERM with no context, the lookup's error, ENOTDIR for a
vnode not a directory, else 0, memory as it was; a run that got a
vnode either puts it or hands it to the caller's context, exactly one
of the two, and one that got none does neither. The calls each text
makes are listed (calls_eq). Relies on cwdcall_prims.h's contracts
(calls.c: cwd_fs is the calling group's context, borrowed; the
scratch area and the path buffer are the thread's; cwd_is_dir reads
the mode; none touches a count) and on vfs_lookup's and
vfs_path_of's (vfs.c, trusted) and fscontext_cwd's,
fscontext_set_cwd's and vnode_put's (emitted). The link to
vnode.lean's invariant is proved for both ("The calls joined to the
vnode count", above); to fscontext.lean's it is not proved for
either.

sys_fcntl (files/fcntl.lean -> fcntl.c; it was calls.c's, trusted)
gets the file a descriptor names in the caller's table (fd_table,
fd_lookup) and then dispatches on the request into six arms, as
Linux's fdget_raw and do_fcntl (grain c11). Guarantees, run alone from
any answers of its primitives (fcntl_tr, model/Seq.lean): the result
on each arm (EBADF with no table or no file whatever the request, and
on an O_PATH file for any but the dups, F_GETFD, F_SETFD and F_GETFL;
then F_DUPFD and F_DUPFD_CLOEXEC fd_install's answer, its minimum cut
to 32 bits; F_GETFD and F_SETFD fd.c's answer; F_GETFL the file's
status flags; F_SETFL the setter's result, any other request EINVAL).
A file is got
exactly with a table and a file, and is handed to a slot (a dup whose
fd_install answered a descriptor) or put, exactly one of the two on
every run; F_SETFL calls the setter once on the file got when it is
not O_PATH; and the calls the text makes are those and no other
(calls_eq).
Under fcntl_prims.h's contract, file_status_flags reads the flags.
file_set_status_flags changes only O_APPEND, O_NONBLOCK and
O_NOATIME in one atomic release store. It preserves FILE_STREAM.
Neither primitive touches a count. The proof also relies on
fdtab_prims.h, fdcall_prims.h's file_is_path and fd.h's.
The link to fdg.lean's invariant is proved ("The calls joined to the
table", above).

Advisory file locks (files/flock.c, trusted)
--------------------------------------------

The dispatcher routes the three record requests to sys_fcntl_lock
after copying 32 bytes to thread scratch. files/fcntl.lean's
lock_tr proves the lookup and put balance and EBADF for a missing
or O_PATH file, assuming the same primitives as fcntl_tr and an
arbitrary result from posix_lock. The range edits, waits and close
hooks below are trusted. The dispatcher checks the copy ranges.
Neither user copy holds a lock.

mount_lock (files rank 5) protects each vnode's list, initially
empty, ordered by first byte, and the list of sleeping requests.
Each entry names either an open file or a descriptor table. Only
entries of the same family and different owners can conflict, and
only where their inclusive ranges overlap and one is exclusive.
A POSIX owner's intervals are disjoint. Adjacent intervals of one
type merge. Replacing a range can leave at most one right fragment
and one new interval. Allocation precedes mutation, so ENOLCK
leaves the previous intervals intact.

The descriptor table identifies the group through exit and across
threads. Fork copies slots into a fresh table. CLONE_FILES shares
the owner. The PID recorded at grant is reported by F_GETLK.
file_close_put is fdg.lean's closePut, one count decrement like
filePut. After removal of a slot and before its put, it releases
all that table's records on the vnode. This covers close, dup2
and dup3 replacement, close on exec and the last fdtable_put.
Ordinary temporary references never trigger this rule.

Only the empty-list test in posix_lock_release_proc runs outside
mount_lock. All accesses to v->locks use atomic acquire loads and
release stores. Writers under mount_lock edit through a local head
and publish the final head once. In particular, replacing a range
cannot expose a temporary NULL before reinserting a fragment.
Removing another owner's record cannot publish NULL while any
record remains. The closing file keeps the vnode alive. A non-NULL
sample may already be stale, so close takes mount_lock and reloads
the head before following any pointer.

Each grant attempt, including a retry after sleep, checks that the
slot still names the held file under t->lock. It holds that lock
through publication under mount_lock. Close, dup replacement and
close on exec clear or replace the slot under t->lock and release
it before file_close_put. If the grant comes first, the lock
handoff orders publication before close's test. If close comes
first, the old slot cannot authorize a grant. A grant through a
different live slot or a reinstalled file can race the test. An
empty test orders close before such a publication. Otherwise the
scan under mount_lock releases the table's records present then.
The last fdtable_put has exclusive access after its final acq_rel
reference decrement, so no grant can race that teardown.

On x86-TSO, gatelock2.c takes the owner word with a locked
compare-exchange. Every adaptive_release starts with an acq_rel
exchange of that word, even with no waiters. Memory xchg is
implicitly locked. It drains earlier stores before later loads,
both publishing a grant before the next holder's acquisition and
ordering the slot store before close's head load. An acquire load
alone would not provide that StoreLoad ordering.

SEEK_CUR and SEEK_END sample position or size under file_pos_lock
before either mutex. A waiter samples the vnode generation under
mount, drops all locks and uses sleepq's interruptible word wait.
Every removal or conversion advances the generation and wakes
waiters. A reverse POSIX wait edge of the same generation gives
EDEADLK. The waiting thread holds its file through removal of its
stack entry. Longer wait cycles are outside this check.

A flock entry pins the vnode until unlock or file_free, the last
step of file_put after the ordinary vnode put. The pin is dropped
outside mount. An open file has at most one entry and its pin is
recorded in flock_v. A failed upgrade gives up the shared lock.
A record is covered by a slot or the reference being closed, and
a flock by its pin, so teardown reaches no vnode with entries.

sys_openat (files/opencall.lean -> opencall.c; it was calls.c's,
trusted) gets the open's vnode with a reference (open_resolve,
calls.c, trusted: the path resolved by resolve, its last link
followed unless O_NOFOLLOW or an exclusive create as above, or
for O_CREAT where the path names nothing, the file its directory's
filesystem makes, vnode_ops.create,
the directory found by vfs_lookup_parent: "The tmpfs", above),
refuses in this order a create where the filesystem makes nothing
or the directory is on a read-only mount (EROFS: the initramfs, a
read-only tmpfs; a missing parent stays ENOENT), an exclusive
create of a name that was there (EEXIST), a directory that is not
one (ENOTDIR, a link resolved itself among them), a truncate of a
file of a read-only filesystem or mount (EROFS) and a truncate or a
create of a directory (EISDIR), opens a file over the vnode (vfs.c's
file_for_vnode, trusted: ELOOP for a link resolved itself without
O_PATH, as Linux's may_open; with O_PATH the link itself; a regular
file's filesystem is asked, vnode_ops.open, which empties the file
for O_TRUNC), puts the vnode, and installs the file. A full
descriptor table is found after the truncation, where Linux finds it
before (syscall/ABI.md). Guarantees, run
alone from any answers of its primitives (open_tr, model/Seq.lean):
the result is EPERM with no table, the get's error (EROFS for
ENOENT where open_creates says yes), the refusal's errno, the open's
error, else the
install's answer; a run that got the vnode puts that vnode exactly
once on every path, the four refusals and the open's failure among
them; a file is got only when the open succeeded, and is then either
the slot's (the install succeeded) or put, exactly one of the two; the
calls the text makes are calls_eq's. Relies on fdtab_prims.h's
(fd_table) and opencall_prims.h's contracts (calls.c: open_resolve,
NULL exactly when no vnode is handed out, the error in r, one
reference with a vnode; the five yes-or-no reads of the flags, the
vnode's mode and operations, and what open_resolve left), on
file_open_vnode's (the file takes a vnode reference of its own) and on
fd_install's (the table takes the reference over on success only).
The link to fdg.lean's count equation is proved ("The calls joined
to the table", above: grain c17), and to vnode.lean's ("The calls
joined to the vnode count", above: grain c22), each in a program of
its own.
sys_pipe2 and its two ends, sys_pipe2_commit and sys_pipe2_abort
(files/pipe2call.lean -> pipe2call.c; sys_pipe2 was calls.c's,
trusted): the table (fd_table, calls.c's files(); EPERM with
none), the flags (EINVAL for any but O_CLOEXEC and O_NONBLOCK), both
before anything is made; pipe_create's two files; two descriptors
reserved (fd_reserve), the files put and a first slot given back
when a reserve fails; the two numbers kept in the scratch area
(pipe2_keep) for the dispatcher to copy out; then exactly one of the
two ends, by the dispatcher (syscall/dispatch.lean, outThen): each
file committed to its slot (fd_commit) when the copy moved every
byte, or both slots given back (fd_unreserve), both files put and
EFAULT when it faulted. This is Linux's do_pipe2: a faulting pointer
leaves no descriptor installed, and nothing is undone by descriptor
number (until 2026-11-14 the files were installed as they were made,
a failed second install closed the first by number, which another
thread could have closed and reused meanwhile, and a faulting copy
left both installed; PLAN.md, c8 and c13). Guarantees, of the
sequence the dispatcher runs, from any answers of the primitives
(whole_tr, model/Seq.lean): the result on each of the seven ways out
(EPERM, EINVAL, pipe_create's error, the first reserve's, the
second's, EFAULT, else 0); each slot reserved is committed or given
back, exactly once, and it is that slot; each file made is committed
to a slot or put, exactly once, the read end to the first slot and
the write end to the second; nothing is committed unless the copy
moved every byte; the numbers kept for the copy are the two reserved;
the calls each text makes are those (calls_eq). Relies on
fdtab_prims.h's (fd_table) and pipe2call_prims.h's contracts
(calls.c: the flag test reads its argument; pipe2_kept answers what
the thread's last pipe2_keep stored, and neither touches a count),
pipe.h's pipe_create (pipe_alloc.c: two distinct files with one
reference each, or an error and nothing made), fd.h's fd_reserve,
fd_commit and fd_unreserve (above), and on the dispatcher calling an
end only after a sys_pipe2 that answered 0 with nothing but its copy
between (its text). The link to fdg.lean's invariant is proved for
the three ("The calls joined to the table", above: the two files
held and not freed, each slot held reserved at its commit or its
giving back). Not proved: the link to pipe2.lean's invariant (the
ends' counts).

The dispatcher sign-extends each directory descriptor from its low
32 bits before passing it to the file layer. Thus the word compared
with AT_FDCWD is the same for all encodings of -100, including in
the empty-path cases and in both lookups of a two-path call.

The path calls' get, start_dir and resolve (files/resolve.lean ->
resolve.c; they were calls.c's, trusted; vncall.c's vn_resolve and
calls.c's callers call resolve). Guarantees, run alone from any
answers of their primitives (start_dir_tr, resolve_tr,
model/Seq.lean): start_dir's result and start errno for errno the
hand-written C's (0 and no start for AT_FDCWD; EBADF with no file;
ENOTDIR for a file with no vnode or one not a directory; else 0 and
the directory); the file it gets is put exactly once, and the vnode
it gets handed out through *start or put, exactly one of the two.
resolve's result errno for errno Linux 6.12's where grain c14 made
it so (for the empty path: ENOENT without AT_EMPTY_PATH, before dirfd
is looked at; for AT_FDCWD vfs_lookup's answer, the cwd; else EBADF
with no file, ENOTDIR with no vnode, and 0 with the
descriptor's vnode, whatever its type; for an absolute path
vfs_lookup's answer from no start, dirfd not looked at; for any other
path start_dir's error, else vfs_lookup's answer); the file got (start_dir's or the
empty path's) put exactly once when the call asks for the dirfd at
all; the vnode got, when there is one, handed out through *out or
put, exactly one of the two; a result of 0 with *out a vnode with one
reference (the descriptor's or the lookup's, one of the two), an
error with no vnode and *out as it was; the calls the texts make are those and no other
(calls_eq). Relies on resolve_prims.h's contracts (calls.c: fd_file,
cwd_is_dir, resolve_path_empty, resolve_path, resolve_path_absolute,
resolve_at_empty and resolve_follows (AT_SYMLINK_NOFOLLOW not in
atflags, the follow flag each of resolve's lookups is given in its
text, calls_eq; grain F4f) read
and touch no count but fd_file's one reference; vfs.c's vfs_lookup:
the last link followed exactly when the flag says,
0 with *out a vnode and one reference for the caller, or an error
with *out untouched, start's reference its own to take and drop; the
empty path names start itself, the cwd when start is NULL).
The link to vnode.lean's invariant is proved, with these two texts
inside each caller and vfs_lookup's references the proof's test's
own operation ("The calls joined to the vnode count", above; grains
g7 and c22). Not proved: the link to fdg.lean's invariant (fd_file is
a descriptor's reference as vnode.lean sees one there).

Proved for the contexts over fscontext.c's text in the same style
(files/fscontext_inv.lean): vnode_count, a vnode's count is the
contexts' root and current-directory words naming it plus the
references the CPUs hold (inside an operation, in a caller's hand as
a path walk leaves one, or to drop); freed_unnamed and named_live, at
count zero no word names the vnode and no CPU holds it, and a vnode a
word names is not released; get_live, every vnode_get is of a vnode
whose count is not zero (new's two of the caller's, the copy's and
the two reads' of the vnode the word under the lock names, which is
never NULL: never_null, an allocated context's root and current
directory are set but while a CPU is filling or closing it, and
locked_set, under its lock both are); context_count, a context's count
is the shares held; teardown_alone, while the last put drops a
context's two vnodes with no lock, no other CPU holds a share of it or
has a stake in it. This is the contexts' share of a vnode's count: the
references open files and mounts hold (vfs.c, trusted) are the
callers' in the model, counted with what the CPUs hold. Relies on, of
the callers: the vnode handed to fscontext_new or fscontext_set_cwd is
a vnode, not NULL, and the caller holds a reference to it, which
set_cwd takes over. The model of a vnode's count is vnode_get
and vnode_put as an atomic increment and a compare-and-swap decrement,
their emitted text (vnode.c, below), and of fscontext_alloc.c a
context no one names with its two vnode words NULL, its lock free and
one share, and a free of a context whose words are NULL and whose last
share is gone, trusted with that contract.

The same program lets each CPU exchange its own context's umask
after any round. The caller supplies a mask in 0..0777 (sys_umask
in files/calls.c, trusted). For any argument, fscontext_umask stores
it and returns the old word in one step, leaving all other memory
unchanged (files/fscontext_umask.lean, umask_step). At the exchange
the caller holds a share of a live context (Inv.umask_live). The
invariant covers these interleavings for any number of CPUs
(inv_reach, refines and refines_lend), including the hand-off lock
under SC. The joined vnode count below includes the exchange too.

Proved for the rest of a vnode's count over vnode.c's text
(files/vnode_inv.lean, for any number of CPUs; no lock is taken
there): vnode_count, a vnode's count is the references the rest of
the kernel keeps (the contexts' words, above; a filesystem's own),
the open files whose vnode word names it, the mounts naming it as
root or as covered, and the references the CPUs hold (a path walk's,
a caller's, one on its way into a word or out of one); freed_unnamed,
at count zero none of those is left, so vnode_put's release runs
exactly when the last reference goes; named_live and mount_live, a
vnode that a file's word or a mount's names is not released;
get_live, every vnode_get in vnode.c (gets_listed) is of a vnode
whose count is not zero: the caller's own (file_open_vnode's and
mount_make's of the vnode they are handed), the vnode of a file the
caller holds (file_vnode_get), or the one the root mount's word
names (mount_root_get, in vfs_root; mount_covered_get, which has no
caller now); the walk's crossings of a mount are files/mtabd.c's
(mount_up, mount_down), to this module a vnode handed out with its
count incremented as a filesystem's lookup hands one out, and that
those two gets are of a vnode not released is files/mtabd_thm.lean's
get_live, under the mount lock;
put_live and file_put_live, no count is decremented from zero. An
open file's hold: file_open_vnode
takes the file's reference and stores it before the file's open
runs and before any other CPU can hold the file, and the put that
takes the file's count to zero takes the vnode out of the word and
puts it; fv_by_stake, a step that changes a file's vnode word is by
the file's opener or its closer, and teardown_alone, no descriptor
names the file then and no other CPU holds it, so the word is stable
for everyone who holds the file. A mount's hold: mount_make takes
the reference to the covered vnode, asks the filesystem to mount,
and stores the two words only when it has succeeded (a refusal puts
the reference and frees the record); mount_rooted
(files/vnode_path.lean), a record that is live has a root or is
some CPU's to fill, from mount_alloc's claim to the store of its
root or to its free on a refusal, so a mount is never made with no
root, and mount_root_stored, the one store of a root word is of a
vnode; mroot_for_good and
mcov_for_good, a word of a mount made by mount_make, once set, never
changes in that model. The C now calls mount_root_get under
mount_lock because pivot_root can change the namespace root and
the boot mount's covered word outside that model. mount_make is
the boot's, for the root mount (files/vfs.c calls it for nothing
else: read), and a mount made after boot is not this module's but
files/mtabd.lean's, its words and references to this module among
the references kept elsewhere. The path walk's (vfs_walk_step and
vfs_walk are vnode.c's too, with vfs.c reading the path's text for
them): its
references are among what the CPUs hold in vnode_count, so it leaks
none and puts none twice on any path through it; lookup_holds, the
core calls a filesystem's lookup holding its reference to the
directory; step_result and walk_result, where a step or the walk
returns with answer zero the CPU holds exactly its result, one
reference to a vnode that is not released, and with an error nothing
of the walk's: the reference it started with is consumed either way
and the root's was borrowed. The step's crossings (files/
vnode_path.lean, grain X17): mount_up_record and mount_down_record,
mount_up and mount_down are asked of a record, never of NULL. The
walk up through the mounts (the loop at "..", in the walk's
copy of the step and in vfs_path_of's) leaves its loop: up_step
and up_bounded, once mount_up or mount_rooted_at has answered NULL
the CPU is at the instruction after the loop within UP_TAIL of its
own steps (6 model steps), on every schedule, whatever the other
CPUs do and whatever the table does (the tail reads no shared
word). Not proved, under any hypothesis this module can state: how
many passes come before that. A pass is one crossing mount_up
answered with a vnode, and has a put whose compare-and-swap is
tried again when another CPU moved that count; this program takes
any answer of the table's readers, so it bounds neither. For a
table that does not change during the step there is at most one
crossing, by files/mtabd_thm.lean's no_mount_on_root (the vnode a
record covers is no record's root, so mount_rooted_at of it
answers NULL): read, not joined to this program. For a table that
changes between the step's readings, of files/walk.lean's program
beside files/mtabd.lean's: a second crossing in one climb needs a
mount to have landed on the vnode climbed to
(climb_again_needs_mount, "The mount table after boot", below), so
the passes are at most one more than the mounts that land under the
walk; the lock's wait and the put's retries are bounded by neither. The walk follows symbolic links (grain
F4d): vfs_walk makes the frames of the links being followed on its
stack and unwinds them, and vfs_walk_run, its loop, keeps its
reference to the directory it stands in across a step (the step is
handed a second one), so that a relative target is read from a
directory it holds: walk_dir_held, at every instruction of the step
the walk calls that directory is a vnode the walk holds a reference
to; push_holds, a link is pushed with the reference the step gave the
walk, which the frame takes; frames_held, the link of every open
frame is a vnode whose count is at least one, from its push to the
pop or the drop that hands it back, so a link's text is read under a
reference; walk_restart_held, the walk goes on from a directory it
holds (the one the link was found in, or the root, whose get is of
the root the lookup holds: get_live, walk_root_held);
frames_unwound, where vfs_walk's last drop answers NULL no frame is
open, so on every way out, ELOOP and a refused step among them, each
link an error left in a frame has been put; walk_result as before,
at vfs_walk's return, with no frame open. step_result's statement
changed with the kept reference: where vfs_walk_step returns the walk
holds its own reference to the directory beside the step's result,
where it held nothing of its own before. Read, not proved, of the
frames: vfs.c's walk_init, walk_push, walk_pop and walk_drop are a
stack (a pop answers the newest link pushed and not popped, NULL
with none), which the model has as one local of the CPU, the links
newest first, since its language indexes no local: a push is of a
vnode of the test and a pop takes the newest link and the rest from
the environment until they are that (files/vnode.lean, `pushS`,
`popS`: a CPU that would push anything else, or pop from a number no
push made, stays where it is); that at most SYMLINK_MAX frames are
open (walk_push panics on one more: the emitted count of links
bounds it, which is read); and walk_link, walk_last and
walk_wants_dir, which read the text, the link's mode and the frames
and touch no count (which link is followed, and that a slash asks
for a directory, are theirs and files/path.c's: that the walk then
arrives where the path names is walk_arrives, below, of a
transcription of them). The walk's two callers (grain g7):
vfs.c's vfs_lookup and vfs_lookup_root, by their references, are an
operation of the proof's test in their own shape (the root from the
caller's context with a reference, or no context and EPERM with
nothing taken; the walk's start a second reference to the start the
caller holds or, with none, the context's working directory; for
vfs_lookup_root both from the root mount's root; the walk; the
root's put), so the theorems above are of a program in which they
run: walk_start_held, the walk begins holding its start;
walk_root_held, at every instruction of the walk and of the put
after it the root is a vnode the lookup holds a reference to, so the
root the walk borrows is not released under it; lookup_result, where
either lookup returns, with answer zero the CPU holds exactly the
result, one reference to a vnode that is not released, and with an
error nothing of the lookup's, the start its caller handed in still
its caller's; get_live and put_live cover the lookups' gets of the
start and of the root mount's root and their put of the root.
The reverse step (vfs_step, grain c23) serves vfs.c's vfs_path_of.
Its references are part of the proof's test too (the root from
the caller's context with a reference, or no context and EPERM with
nothing taken; a reference of its own to the vnode it is asked
about; up its loop one more to where it stands, which the step
consumes; the parent put where the name is not found or does not
fit, else the vnode stood on put and the parent stood on; after the
loop both put): path_get_live, its gets are of vnodes not released;
path_step_held, at every instruction of the step it calls the root
and the vnode it stands on are vnodes it holds a reference to, and
at the step's first instruction so is the directory handed in;
path_result, where it returns the CPU holds the vnode in its hand
and nothing else, whichever way the loop was left; get_live and
put_live cover the step's copy and the puts. Where its loop stops
and what it answers (files/vnode_path.lean, proof only, grain X17:
a second record of a CPU's locals by pc, `PathOK`, kept by every
step of the same program beside the invariant, path_reach; SC and
x86-TSO, any number of CPUs): path_starts, it begins standing on
the vnode it was asked about; path_stops, at every instruction of
the loop's body, the step it calls among them, the vnode it stands
on is not the caller's root, so it asks for no parent of the root
and takes no step past it (path_step_from: the directory handed to
the step is that vnode); path_next and path_w_kept, after a pass it
stands on the vnode the step answered; path_answer, where it
returns, with no context the answer is an error, and with one the
answer is zero exactly where the loop ended by its test, standing
on the root, and an error exactly where a pass was left standing
on another vnode. That is the vnodes visited (the one asked about,
then each step's answer), their order and the stopping point. It
is not: that the step asked for is ".." (the call's argument,
vfs.c's text: the model's step takes any kind of name); that the
step's answer is the parent (the filesystem's lookup; the model
has no tree, so "not past the root" is that no step is taken from
the root, not that the vnode asked about is below it: of one that
is not, the loop ends by the step's or the name's error, name_in's
to give); which error is answered (the model sees not zero); and
any byte: name_in's entry, path_prepend, path_root, path_out and
the length or ERANGE vfs_path_of returns after the loop are
trusted, read. So is which entry name_in looks for: the child's
number, or at a mount's root the covered vnode's (vfs.c's
listed_ino, under the mount lock; arch/x86_64/INVARIANTS.md), the
step's ".." having crossed up to it (grain x-getcwd-vnode-path;
before it every cwd at or under a mount's root answered ENOENT).

When a mount covers a parent, vfs_path_of needs the directory that
lists the child. Its step crosses up from a mount root as usual.
After lookup it keeps the parent reference without descending into
a covering mount. The ordinary walk (vfs_walk_step) still enters a
covering mount. user/t_getcwd.c compares the path and buffer sizes
under a covered ancestor and after chdir("..") against Linux.

The count test and its joins allow any covering mount at this point.
In files/vnode_path.lean, parent_prog checks that using pathOf with
the emitted reverse step changes just that choice to NULL. By
parent_step and parent_reach every execution of this specialization
is an execution of the count test. Thus the count and PathOK proofs
apply. In the specialization, path_parent proves that the crossing
test goes straight to the return with w unchanged. These proofs
allow any answers on the climb, including changes concurrent with
the call. The directory contents and path bytes remain the C's.

Read,
not proved, of the lookups and of vfs_path_of: that the test's
operation is vfs.c's
text (hand-written and trusted, read against the C: six lines each),
and vfs_lookup_parent, whose text is vfs_lookup's but for the walk's
want_last, which this model does not read; and that vfs_lookup and
vfs_lookup_root pass the walk their caller's follow and
vfs_lookup_parent passes false (grain F4f; the model does not read
the flag either: whether a link is followed is walk_link's answer,
and the model takes both). file_count, a file's count is the
references the descriptors keep and the CPUs hold: the model here
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
keeps the descriptors' as a number, and fdg_tso.lean's
c_open_file_count is what that number is. The contexts' share and this
one meet at vnode_get and vnode_put, which vnode.c has and
fscontext.c calls: each proof takes the other's words as references
kept elsewhere. The two are one theorem of one program
(files/vcount.lean with vcount_step.lean, vcount_inv.lean and
vcount_c.lean, for any number of CPUs): every CPU runs a round of
vnode.lean's test or of fscontext.lean's as it chooses, the vnode in
its hand passing between them (a walk's result set as a current
directory, a context's root opened or mounted on), over the lock's
real bodies and vnode.c's own vnode_put at fscontext's calls of it
(and over the LENDING bodies, files/vcount_lend.lean, PEB-1099, S4b:
the same four theorems by a three-call contract of its own, under
sequential consistency only; they are the kernel's since the
lending switch, the ones over the previous lock's bodies a model's).
vnode_count_c, in every state that program reaches a vnode's count is
the filesystems' own references, the contexts' root and
current-directory words naming it, the open files' words, the mounts'
root and covered words, and the references the CPUs hold, the vnode
in a CPU's hand counted once; freed_unnamed_c, at count zero none of
those is left, so the release in vnode_put, under the test that its
exchange replaced a one, runs only when nothing names the vnode and
no CPU holds it; named_live_c and held_live_c, a vnode that a
context's, a file's or a mount's word names, or a CPU holds, is not
released. Neither half assumes anything of the other there: what
vnode.lean took of whoever moves `ext` and fscontext.lean of whoever
hands it a vnode is the other's code. The proof re-proves neither
module: each module's invariant is stated of its view of the joined
state and a joined step is a step of one module's program on its
view (files/vnode_gauge.lean and fscontext_gauge.lean have what each
invariant does not read). Read, not proved, of that join: that the
adaptive lock's release may be inlined with its locals `w` and `m`
renamed (vnode.lean has locals of those names; the C's are each
function's own); and the x86-TSO form, which fscontext.lean's plain
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
stores make a port of files/fscontext_tso.lean's theorem to the
joined program (owed; each half has its own). Relies on, of the
callers: the vnode handed to
file_open_vnode or mount_make is one the caller holds, and the file
handed to file_get, file_put or file_vnode_get likewise; that the
start handed to a lookup is one its caller holds, and that
fscontext_root and fscontext_cwd answer a vnode with a reference for
the caller (files/fscontext.lean proves it of them: taken under the
context's lock, of the vnode the word names; in this module's test
any vnode's count is incremented there, as for a filesystem's
lookup); that the vnode vfs_path_of is asked about is one its
caller holds; and of
vfs.c, that mount_make and mount_root_get are called for the root
mount only, at boot and of it. The model of the storage is
vnode_prims.h's contracts: file_for_vnode and file_new hand out a
file no one names with one reference and no vnode, mount_alloc a
record with both words NULL, file_free and mount_free take back one
whose words are NULL; and of the tables, that a filesystem's mount
returns its root with one reference or fails with none, that its
lookup returns a child with a reference the caller owns or fails with
none, and that the releases act on nothing the counts read. What the
walk reads of a path's text (which kind of component comes next) and
of the mount table (which mount a vnode is the root of, which covers
it) the model of the references takes as any answer: that proof is of
the references, not of where the walk arrives.

A path's text. The four functions that read it for the walk are
emitted (files/path.lean -> path.c; they were vfs.c's, trusted):
step_kind, path_begin, path_component, path_wants_dir. Guarantees
(files/path_run.lean), of each run alone on a CPU from its first
instruction to its last, over any memory: it ends; step_kind's answer
is stepKindSpec (a non-directory; "." or ".." at the caller's root;
".."; a name); path_begin leaves the cursor past the leading slashes
and says absolute exactly when there was one (begin_run);
path_component's answer and what it stores are compSpec of the
component of k bytes at the cursor and the m slashes after it
(component_run: the end of the path; a name over NAME_MAX, ENOTDIR
under a non-directory and ENAMETOOLONG under a directory; the last
component, with whether the walk is to stop before it; a step);
each changes no local of its caller's and loads only bytes between
the cursor and the first byte that ends what it reads, so inside the
string and its terminator. Relies on: the string is NUL-terminated
in memory no CPU writes during the walk (the thread's path buffer,
filled by syscall/ucopy's copy before the walk; kernel callers pass
literals), which is why alone is how a reader runs; the walk state
and the two outputs are the caller's own stack. Not yet joined to
vnode.lean's walk, whose model still takes any answer in their place.

Kernel memory written at a computed offset (files/pack.lean ->
pack.c; these lines were vfs.c's, trusted). dirent_pack writes one
getdents64 record into a caller's chunk of n bytes at done;
path_prepend, path_root and path_out build a path from the end of a
buffer of PATH_MAX_KERNEL bytes and hand it out. Guarantees, of each
as a function run from start to finish (model/Seq.lean: a run that
exists is one in which no index left its array): direntPack_tr, from
done at most n it ends, a record that does not fit is not begun
(the answer is 0 and memory is as it was), one that fits is the
header, the name and its NUL rounded up to eight bytes, ends at or
before n, and holds the name and the NUL; pathPrepend_tr, from end at
most PATH_MAX_KERNEL it ends, a name that does not fit is not begun,
one that fits is before the old end after its slash, and nothing at
or after the old end is written; pathRoot_tr, from end below
PATH_MAX_KERNEL it reads and writes inside the buffer; pathOut_tr, it
reads from end to the buffer's end and writes that many of the
caller's n bytes, or none when n is fewer. And three pieces of
arithmetic. span_len, how much the initramfs's read copies out of
the archive: spanLen_tr, the answer is at most n and off plus it at
most size (the copy itself is lib's memcpy, from the archive's bytes
that initramfs.c found at mount). clamp_len, getcwd's size cut to
the scratch area's SCRATCH_LEN (calls.c, sys_getcwd): clampLen_tr,
the answer is at most both arguments and is n when n is at most the
bound. seek_pos, regfile_lseek's new position and dir_lseek's
SEEK_CUR: seekPos_tr, for
any 64-bit base and off it answers seekSpec, base moved by off read
as a signed offset when the result is a position (not negative, at
most INT64_MAX) and UINT64_MAX otherwise, and forms no sum that
reaches 2^64 and no difference below zero, so the model's numbers
are the C's. Relies on: the caller's
done at most n and end below PATH_MAX_KERNEL (dir_readdir adds what
dirent_pack answers to a done that began at 0; vfs_path_of begins at
PATH_MAX_KERNEL - 1 and takes only what the three answer: read there,
vfs.c, trusted); the name's namelen bytes readable (a struct
kdirent's, the filesystem's); the record's layout
(pack_prims.h, static asserts); sums below 2^64 (n a chunk's size).
The chunk is one array of bytes in the model and, for the record's
four fields, four arrays indexed by the record's offset: that a
field's bytes are the chunk's is the layout's, not a theorem.

The mount table's readers (files/mtab.lean -> mtab.c; they were
vfs.c's, trusted). mount_rooted_at(dir) and mount_covering(v) are
what the walk asks of the table. Guarantees, of each as a function
run from start to finish: rooted_tr, it ends with memory as it was
and answers raOf, dir's mount when dir is that mount's root and NULL
otherwise; covering_tr, over a table that is a list of records from
`mounts` through next (Chain), it ends with memory as it was and
answers cvOf, the first record that covers v or NULL. These are the
walk theorem's `ra` and `cv`. boot_one (files/mtab_boot.lean): a
table of one record that covers nothing, the root mount, with these
two as `ra` and `cv`, is one of Boot for any caller's root; so for
this kernel walk_arrives asks of the mount table only that it is
that one. The table's writer, mount_link(m) (mtab.lean -> mtab.c;
it was two stores in vfs.c's vfs_mount, trusted): link_tr, from a
table that is a list L and m neither NULL nor in L, the table after
is the list m :: L. Relies on: vfs_mount calls mount_link only with
the record mount_make has just filled from mount_alloc, so not NULL
and in no list (vfs.c, trusted), and nothing unlinks one; every vnode's mnt is a record of the table or NULL
(the filesystem's, when it makes a vnode); the root's ".." is the
root (initramfs.c's lookup). The two readers' bodies are in the
walk's program (files/mtab_run.lean has them as runs, the form
files/alone.lean carries into it), so what they answer is no
hypothesis of the walk's theorem, and walk_arrives_boot is that
theorem for the table of one root mount. The table as vfs_mount
builds it: link_boot (files/mtab_boot.lean), one mount_link of a
record M not NULL from the empty table (mounts NULL) leaves Chain
[M], which is boot_one's hL. Read in the C still, the rest of
boot_one's hypotheses: that start.c's vfs_mount is the one link
(at NULL; vfs_mount refuses a second root, no system call mounts);
mcov M = 0 (mount_make with at NULL stores it, files/vnode.lean's
mountS); M's root R not NULL (stored only when mount_fs answered 0,
initramfs.c's ifs_mount); vmnt R = M and every vnode's mnt is M or
NULL (initramfs.c's node_new stores the mount it is given, and there
is one); the root has no parent, so its ".." is itself (node_new
with parent NULL); and the caller's root not NULL (the caller's).

Pivot (vfs.c, trusted). proc_lock serializes pivots and the
publication of private context copies. The caller pins all three
directories. Under mount_lock the new mount must descend from
the old and the destination from the new. The old covered reference
moves to the new mount. The destination takes a reference and the
displaced mountpoint loses one after unlock. The roots keep their
mount references. With mount_lock released, each live group's context
lock protects comparison and replacement of both matching slots.
Each replacement takes one reference before publication and puts
one after unlock. A shared context already updated needs no change.

The mount table after boot (files/mtabd.lean -> mtabd.c, with
mtabd_inv.lean, mtabd_step.lean, mtabd_thm.lean; PLAN.md, u1b). A
mount can be made and unmade while walks on other CPUs go on: by
mount(2) and umount2(2) for user mounts (files/mountcall.c)
and by start.c's selftest. The kernel's side is
vfs_mount with a vnode to cover and vfs_umount (files/vfs.c,
trusted), over four emitted functions.
The design. The records are a pool (MOUNT_MAX, files/vfs.c), linked
into the table's list once at boot by mount_link and never unlinked
or freed, so the list the readers walk never changes and a record's
address is a record for the kernel's life. What changes is a
record's two words. Every write of them after boot is an exchange
made under one adaptive lock, the mount lock (concurrency/LOCKORDER,
class mount), by mount_add or mount_remove; so is a vnode's mounted
flag, set while a record covers it. The walk's two questions,
mount_rooted_at(dir) and mount_covering(w) (files/mtab.c), take no
lock. What takes the lock is the reference: mount_up(m, dir) and
mount_down(m, w) take it, look at the record again (is dir its root
now; does it cover w now: it may have been unmounted, and used for
another mount, since the question was answered), read the other word
and take the vnode's reference before they release it. An unmount
takes the words out under the same lock and puts the two references
after its release. A walk holds the lock for two loads and an
increment, only at a mount point, never across a lookup or a sleep;
what it holds across a sleep is a vnode's reference, as before.
MNT_EXPIRE (tmpfs and FUSE, PEB-1104). The mark belongs to the
mount record. mount_alloc clears it before publication. With the
root held, tmpfs_expire or fusefs_expire checks for other holders
and exchanges the mark for 1 on an idle mount. A previous 0 gives
EAGAIN. A previous 1 lets the unmount proceed to its usual busy
check. After each successful vfs_walk_step, walk_link sees the resulting
vnode with its reference held. On an ordinary walk it clears a set
mark by exchange, including at the mount root and before a further
component can fail. The reference keeps the record from being reused.
Only vfs_lookup_umount sets the walk's umount flag, so looking up
the target for umount2 leaves the mark alone. The flag and the
mark are trusted bookkeeping in files/vfs.c outside the walk's
model of references and names. The judges are t_tmpmount,
t_fusemount and t_fusehello.
A mount's lifetime: from mount_add's store of the root to
mount_remove's clearing of it. mount_add(m, at, root) publishes a
claimed record: it refuses a mount on a mount's root (EBUSY) and so a
second mount on one directory, which a walk reaches as the first
mount's root (the reference kernel stacks the second on the first:
measured on Linux 6.12, mount of a tmpfs twice on one directory
answers 0 twice and the first is under the second; syscall/ABI.md,
mount); a mount on a vnode already covered (EBUSY:
two mounters that both walked before either mounted); a root that is
the mount point, is not the record's, or is covered (EINVAL, EINVAL,
EBUSY: a filesystem's mistake); and with every record in use
mount_alloc answers ENOSPC, as Linux does past fs.mount-max.
mount_remove(m, root) refuses a record whose root is not `root` now
or that covers nothing (EINVAL: not mounted, used again, or the root
mount) and a filesystem that says it is busy (EBUSY), which is the
reference kernel's rule for umount2 with no flag: while any vnode of
the mount is referenced. The question is the filesystem's (fs_ops'
busy, asked under the mount lock, when no walk can cross into the
mount; a walk already inside holds a vnode and is seen): the vnode
count says who holds a vnode, and which vnodes are a mount's only
its filesystem knows. A filesystem with no busy is never unmounted.
What a walk is promised. Each question it asks of the table is
answered for the table as it is at one instant between the call and
the return. mount_rooted_at reads one word that changes, the
record's root, once. mount_covering reads each record's covered word
once; at most one record covers a vnode (Tab's uq), and a covered
word changes only from NULL to a vnode or back (mcov_step), so if it
answers a record, that record was the one covering w when its word
was read (scan_some), and if it answers none, at some instant
between its first read and its last none of the list's records
covered w (covering_none: files/mtabd_lin.lean, of every run of the
program; that files/mtab.c's loads are those reads, in the list's
order, is read). mount_up and mount_down answer for the instant of
their release (up_sees, down_sees). So a crossing, which is a
question and then mount_up or mount_down, crosses as the table was
at one instant.
A walk makes several crossings, each at its own instant: where a
mount or an unmount lands between two of them, the walk arrives
where the path names in the world its own crossings saw, which need
not be a table that ever held. The mixture, found by
files/mtab_sim.py: with a mount A on /a and its directory a covered
by a second mount B after the walk's first look at it, the path
/a/a/c/../a looks at A's a twice, finds it bare the first time and
goes into it, comes back up through "..", finds it covered the
second time and ends in B; the table before B's mount names A's
a/a, an error, and the table after it names the error too (B has no
c): the walk arrived at B's a, which neither names. A walk that asks
no vnode twice arrives where the path names in one world that agrees
with a table that held at each of its crossings. The reference
kernel promises no more: its walk in reference mode takes each mount
as it finds it. A walk during which no mount is made or unmade
arrives where the path names in the table (walk_arrives_tab). And a
walk that has crossed into a mount holds a vnode of it, so the mount
is not unmounted under it (EBUSY).
Guarantees, of files/walk.lean's program beside an environment that
changes the records' two words, and any word the walk's theorem
does not read, at will, at any instant (EnvStep;
files/walk_env.lean, files/walk_inst.lean), one walk a CPU, any
interleaving. The walk's crossings are files/mtabd.lean's mount_up
and mount_down (grain u1b3: the lock through its specification, the
record looked at again, the other word, the reference, the release;
until then one load each). What the walk reads of the table, each a
reading: a reader's NULL; the second look of a crossing, which is
the reader's question again, answered the record if the record is
still dir's (still covers w) and NULL if not; the word the crossing
then loads. A reader's answer that names a record is no reading:
the walk acts on it only through the crossing, which looks again.
walk_arrives_env: for every world (the tree and the links' texts as
memory has them; any answers to the two questions and any records'
words) that satisfies Boot and answers each reading as the walk was
answered, a walk that has ended has walkP's answer in that world.
So a crossing that finds its record no longer the reader's
(unmounted, or unmounted and used again) answers NULL, the walk
goes on with no mount there as vnode.c does, and it is promised the
answer of every world in which there is none. rooted_inst and
covering_inst, each reader's answer is the table's at an instant at
which the CPU was in the reader and stayed in it until the return
(mount_covering's when the covered words through the run are
mtabd_lin's Hist, the table is a list and the argument is not NULL,
which the walk's invariant gives); the second look in mount_up is
the table's answer at the look's instant (the record is dir's mnt,
which nothing writes: prov); the second look in mount_down is the
table's answer at an instant no later than it: the record, the one
that covers w then (Hist's uq), or NULL at an instant since the
reader's at which nothing covered w (Hist's between). Their sum,
walk_arrives_mounts: the walk arrives where the path names
(walk_names) in every world that satisfies Boot and agrees with the
table at each of the walk's readings, at the reading's instants.
Where the readings fit no world (the mixture above: the two answers
for A's a), nothing is promised. walk_arrives_tab_of_env is
walk_arrives_tab again, as the case of a run with no step of the
environment.
Guarantees, of the two programs in one run (files/walk_run.lean,
files/mtabd_free.lean; grain u1b3): some CPUs run files/walk.lean's
program, the others files/mtabd.lean's (mounts, unmounts, crossings
and its test's vnode traffic), over one memory, in any interleaving
(IsRunC), from a state the composed invariant holds of (InvC: the
mount table's invariant less the count's equation, Inv0, of the
mounting CPUs; `current` names each walker's thread; a walker at the
walk's top). run_hide: a mounter's step is the walk's environment's
step (it writes no word the walk's theorem reads but the records'
two: decided of the program). Inv0_step: every step of
files/mtabd.lean's program keeps the table's structure, the lock's
exclusion and the claimed record's owner whatever the counts are;
no clause of them reads a count, and the proof is Inv_step's taken
of the same state with counts that satisfy the equation. So a
walker's own gets and puts, of which that program's equation knows
nothing, do not reach the table's invariant. invc_run: the composed
invariant at every instant; a walker's compare-and-swap takes the
lock only from an owner word of zero, and its exchange gives up a
word that is its own (WL). run_histC: the covered words of a
composed run are Hist. walk_arrives_run and parent_arrives_run:
walk_arrives_mounts and parent_arrives of a composed run, with no
hypothesis on the environment: it is the program. held_still and
cross_still: while a walker is inside its section of the mount lock
no step changes a record's word, so a crossing's second look and
the word it then loads are the record's two words at one instant,
its release (up_sees and down_sees, of the walk's own crossings).
climb_again_needs_mount: a vnode a record covers at one instant is
a record's root at a later one only if mount_add's store of that
root is a step between; so the walk up through the mounts crosses
a second time in one climb only if a mount landed on the vnode it
climbed to (that the next pass's dir is the crossing's answer is
the program's text, pcs 241 and 252: read). Relies on, not proved:
that the walk ends: a crossing waits for the mount lock in the
specification's loop, which the adaptive lock's own theorems bound
and this family does not carry; a put's compare-and-swap is tried
again when another CPU moved the count; the count a walker holds
(files/vnode.lean's vnode_count is of that program). No x86-TSO
form: the walk's family has none (walk_arrives and walk_arrives_tab
are of the model's sequentially consistent runs).
Guarantees, of files/mtabd.lean's program (the four functions under
the lock's specification, and a test that crosses, mounts and
unmounts with any record and any vnode), on any number of CPUs, in
any interleaving, from any state the invariant holds of (the state
boot leaves is one: tab_boot), and of x86-TSO runs (the program has
no plain store, mtabd_tso): mount_mutex, two CPUs inside the lock's
sections are one; the table's structure at every instant, inside
the sections too (table: a free record's words are NULL; a record
that covers has its root, covering_has_root; a root's mnt is its
record, root_mnt; covered_flagged; covered_once, at most one record
covers a vnode; no_mount_on_root); vnode_count, a vnode's count is
the references kept elsewhere, the root words and the covered words
naming it and what the CPUs hold, so root_live and covered_live, no
record names a released vnode: an entry's root and its mount point
are held while it is listed; get_live, the three vnode_gets of the
emitted functions are of a vnode whose count is not zero;
down_sees, up_sees, above; claimed_is_owned and no_leak, a claimed
record that is not published is the record of one CPU inside its
mount or its unmount, so with no mount or unmount in progress every
claimed record is published: a refused mount's record has been
freed. boot_tab, walk_arrives_tab and tab_boot are
files/mtab_boot.lean's; mcov_step, covering_none and scan_some
files/mtabd_lin.lean's; walk_arrives_env files/walk_env.lean's;
rooted_inst, covering_inst, walk_arrives_mounts and
walk_arrives_tab_of_env files/walk_inst.lean's; Inv0_step and
run_hist0 files/mtabd_free.lean's; walk_arrives_run,
parent_arrives_run, cross_still and climb_again_needs_mount
files/walk_run.lean's.
Relies on (files/vfs.c and the filesystems, trusted): the pool and
its linking at boot, before any other CPU reads the list;
mount_alloc's claim a compare-and-swap of the record's state, and
mount_free called only by the claimant of a record whose words are
NULL (after a refusal, or after mount_remove's 0); vfs_mount calls
mount_add with the record it claimed and the root its filesystem
made for that record, holding the vnode to cover; vfs_umount calls
mount_remove holding the root; no other code writes a record's root
or covered word after boot, or a vnode's mounted flag; a
filesystem's vnodes have mnt the record it was mounted with, and its
root is its own ".." (fs_ops); a filesystem's busy is exact against
its own lookups and waits for nothing a user program answers
(fs_ops: the model takes any answer, so what is proved does not
depend on it; that an unmount is not made under a walk does). The
model's `ext` is the references the rest of the kernel keeps
(files/vnode.lean's and files/fscontext.lean's: the two modules'
equations and this one's are each of its own words, joined by the
count they share; the three as one equation is owed, as
files/vcount.lean has the first two).
Not proved: a
bound on the lock's section (MTAB_MAX: read: no loop inside it but
the filesystem's busy); the three counts as one equation.
Simulators: files/mtab_sim.py (the design, with walks, mounters and
unmounters; seven changes to it each fail) and files/mtabd_sim.py
(the emitted program's listing with the invariant's clauses).

The /proc filesystem
--------------------

files/procfs.c supplies the proc mount, vnode and file operations.
Only the mount root has a permanent reference. Each lookup makes a
vnode holding its parent. Thus an open file, cwd or walk below the
root keeps the root busy. Under mount_lock, two root references
(the mount and the unmounting walk) suffice for removal. The last
put releases the parent and the slab object. No node owns a process,
descriptor table or mm. The link text is private to the lookup and
immutable while the walk or readlink uses it.

The proc layer is needed at three unlocked entry points. Lookup
checks the process table and builds a link. file_ops.open captures
the text or numeric directory entries before descriptor install.
The vnode readdir used by vfs_path_of has no positioned file. These
are exceptions to the general vnode rule against higher locks.
Neither a mount lock nor a file lock is held on entry. The mount's
busy operation reads the root count alone.

Under proc_lock a lookup may pin an mm or a descriptor table. It
drops proc_lock before locking either. Exec sets replacing_mm under
proc_lock before swapping mm outside that lock, then clears the mark
in proc_vfork_release. No outside reader takes an mm reference in
that interval. Exit detaches both pointers under proc_lock. An mm
pin keeps exe stable. A file pin keeps its vnode stable. A copy of
the VMA list under the mm lock takes each mapping's references.
All reverse walks and final puts run outside these locks. A tmpfs
file has no parent pointer, so a search under the name lock finds
one current name below the mount's path.

stat, status, comm and cmdline snapshot group fields under proc_lock.
Thread state is sampled atomically while membership is stable.
The mm pin lets stat count mapped bytes and resident pages under
the mm lock. maps resolves each copied VMA's own vnode after
unlocking. The root listing retries with more storage allocated
outside proc_lock. sys_sysinfo counts live threads under that
lock and samples the free frame counter atomically. It initializes
all 112 bytes of the scratch result before dispatch copies it out.
sysinfo and /proc/meminfo report frame_total in bytes and KiB
respectively. This counts RAM reserved at boot and excludes holes.
Every free frame belongs to that RAM. The same total sets tmpfs
defaults and the base for percentage sizes.

The snapshot belongs to the open file. Its last put frees every
piece, including on a failed open or descriptor install. Reads,
preads and getdents take no process, descriptor or mm lock. They
only copy snapshot bytes or pack directory records. A pread uses
the calling thread's offset. Normal reads and seeks share the
open file's position under pos_lock.


Named pipes (fifo.c, trusted). A tmpfs or FUSE vnode holds the
pipe pointer. Each open, even one waiting for a peer, holds the
vnode and contributes one reader or writer or both.
fifo_lock serializes attachment and final detachment. The pipe lock
protects counts and opening generations. An opener waits on the
ordinary pipe sequence until a partner has opened, even if it has
already closed. A failed open is put by file_open_vnode. No peer
can use the ring after both counts reach zero. The adapter frees
the ring there. Anonymous pipes retain their two-closer protocol.
The emitted ring operations are reused. The pipe2 lifetime proof
covers anonymous pipes only.

The tmpfs (files/tmpfs_dir.lean -> tmpfs_dir.c, files/tmpfs_pages.lean
-> tmpfs_pages.c, each with _inv, _step and _thm; files/tmpfs.c the
glue, trusted; PLAN.md, w2b to w2d; doc/tmpfs-survey.md). A filesystem
whose names and bytes are kernel memory, mounted on /tmp at boot
(arch/x86_64/boot/start.c) and by mount(2) with its options (w2g;
files/tmpfs_opts.lean, below): files and nested directories, create,
write, read, O_TRUNC, O_APPEND, holes, unlink, mkdir, rmdir, the
attribute calls, hard and symbolic links (w2f, "Links" below),
rename (w2e) and the unmount.
The design. One name lock per mount (struct tmpfs::lock, class
tmpfs): every search of a directory's list and every change of it is
one section of it, in the eight emitted functions and nowhere else.
A directory is a list of records, newest first, each a name, the
node it names and a cookie from the directory's counter, never
reused. A name is the filesystem's reference to its node: the insert
takes it and the remove drops it, the count moved by vnode_get and
vnode_put (files/vnode.c) as every reference's is, the get inside
the section and the put after its release. So files/vnode.lean's
program is as it was and the tmpfs's names are in its `ext`, the
references kept elsewhere; this module's own equation has them as
the records' node words. A lookup's get is inside the section in
which it found the record, so it is of a node a name still holds:
the warning under vnode_ops below ("one whose lookup can hand out a
vnode whose count has reached zero") is met by the lock, not by a
retry. A node whose last name is removed lives while a reference
does (an open file's): its bytes are read and written through the
descriptor as before, and its frames and record go back at the
count's zero, by release, which vnode_put calls and nothing else
does.
A regular file's bytes are in frames (owner FRAME_OWNER_TMPFS, the
census's 14) found through a two-level index: a root frame of
TMPFS_SLOTS slots, each NULL or a frame of TMPFS_SLOTS slots, each
NULL or a page's frame (the index's own frames: owner
FRAME_OWNER_TMPFS_INDEX, 15). A NULL slot is a hole and reads as
zeros; a write gives a frame to each page it touches that has none,
and to no other, so a write past the end leaves the pages between
as holes. A file is at most TMPFS_FILE_MAX bytes (TMPFS_SLOTS *
TMPFS_SLOTS pages): EFBIG past it. The mount's `used` counts the
frames of bytes in its files' indexes and never passes `limit`
(size= in pages; half of memory's frames by default, as Linux's;
all of them for size=0, which statfs reports as no limit): ENOSPC
when room runs out. A remount may change the limit in either
direction ("A tmpfs's remount", below). Its `nodes` counts the nodes
made and not released, the root among them. Its `charged` counts
these and the extra names of hard links, including reservations.
It never passes a finite `nlimit` (nr_inodes, the same default,
none at 0). At that limit a create or mkdir answers ENOSPC except
for a name already there, answered as the reference kernel's lookup
answers it before its charge (files/tmpfs.c, node_charge); a frame
that cannot be had, or the free frames at m5's reserve
(USER_FRAME_RESERVE, vm/space.h, the same racy read as a program's
write's), is ENOMEM; a write that has taken bytes answers them.
The index and the size are read and written under the node's lock
(struct tmpfs_node::lock, class tmpnode, equal rank with tmpfs and
cross-forbidden in lockorder.c; shared tmpfs until PEB-1118), which
the core takes under
the open file's position lock and holds across one whole read,
write or lseek (vnode_ops.lock; files/calls.c, pos_lock). So a
write is one step against every other read and write of the file,
however many chunks the copy from user memory cuts it into
(files/rw.c), and an O_APPEND write finds the end under the lock
and lands there whole: two appenders through two open files never
interleave. (A writev is a write for each iovec, the dispatcher's
loop: each whole, with room for another writer between two, where
Linux's writev is one write; syscall/ABI.md.) O_TRUNC takes the
index out of the node and zeroes the
size in one section of that lock and frees the frames after its
release; a release does the same. Nothing is masked and no section
grows with a file's size but the one a single write or read call
holds, which is the caller's count of bytes: the frames of a
truncation are freed with no lock held, a page at a time
(INTR_OFF_MAX is as it was). The name lock and a node's lock are
never held together.
copy_file_range pins both open files before reading offset words.
range_end drops each pin once even on a fault. It snapshots and
updates implicit positions under one position lock at a time.
As on Linux, simultaneous users of a position may race between
these operations. Each transfer uses the thread's explicit offset
and chunk buffer. A tmpfs read or write holds its own data lock
for that chunk alone. Neither lock spans a FUSE request or a user
copy. The loop checks group exit between chunks, stops on short
I/O and counts only bytes accepted by the destination.

fadvise64 holds a descriptor pin while checking its type. No hint
changes file state. sync_file_range uses the pinned file's sync
operation for writeback or completion without a position lock.

A read-only tmpfs (PLAN.md, x-tmpfs-rdonly; files/calls.c,
files/vfs.c, files/tmpfs.c, trusted). A mount with MS_RDONLY, or
with ro last of ro and rw in its data, has rdonly set and ST_RDONLY
in its f_flags. Guarantees: no operation of its tmpfs that changes
it is called (create, mkdir, unlink, rmdir, rename, link, symlink, setattr,
an open for writing or truncating, and so write), so no node, name,
attribute or byte of it changes from the mount to the unmount; each
call answers EROFS where the reference kernel's mnt_want_write or
sb_rdonly would, in that kernel's order against EEXIST, EISDIR,
ENOENT, EINVAL and EBUSY (user/t_tmpmount.c): an O_CREAT open, a
mkdir, a link and a symlink after the name's lookup (EEXIST first; a
link's EROFS before its EXDEV and EPERM), an unlink and an rmdir
before it (after the path's dots), rename after both parents,
EXDEV and the dots but before either final lookup, chmod, chown, utimensat and
truncate after the path's walk and truncate's EISDIR, a writing
open after the directory's EISDIR, access's W_OK. Reads, lookups,
readdir, stat and statfs are as on any tmpfs. A fresh mount holds
its root alone; a filled one is made read-only by its remount
("A tmpfs's remount", below). Relies on: every call into a tmpfs's
changing operations is the core's, at the places above, each of
which asks vnode_rdonly first (read: calls.c's open_resolve and
create_through, remove_at, sys_mkdirat, new_name's can_link and
can_symlink, setattr and read_only, opencall's
open_truncates, vfs.c's file_for_vnode); the word is written by
tmpfs_mount before mount_add publishes the root (files/mtabd.c's
exchange: on x86-TSO every earlier store is seen before it), and
after publication only by a remount under the mount lock (below),
and a vnode of the mount is reached only through that root.

A tmpfs's remount (PLAN.md, x-tmpfs-remount; Linear PEB-1109;
files/mountcall.c's remount arm and files/tmpfs.c's
tmpfs_remount, trusted; judged by user/t_tmpmount.c's remount
lines). mount(2) with MS_REMOUNT on a tmpfs: the target walked
first (ENOENT for a missing one), then the mount it names — EINVAL
for no mount's root and for any mount but a tmpfs's (a FUSE
mount's remount is refused, out of scope); the type string is
ignored, as the reference kernel ignores it (measured: NULL, "proc"
and "fuse" all answer 0 over a tmpfs), and MS_BIND or MS_MOVE
beside MS_REMOUNT with it (measured). The data is read by the same
emitted parser and the same arithmetic as a mount's
(tmpfs_args_of's body, tmpfs_args_fill): size= and nr_inodes= taken
— an option the data does not give keeps the mount's limit, as the
reference kernel's remount keeps what the data does not name.
Either limit can shrink to the charge, including equality. Below
that, or adding a finite limit over none, the answer is EINVAL.
Zero removes a limit. These are the measured answers on Linux,
including a hard link, and a failure leaves both limits and the
flags as they were (PEB-1196, user/t_tmpmount.c).
uid=, gid= and mode= are parsed and not applied (measured:
the root keeps its mode and owner). The flags follow the mount
rules, with one exception. A remount giving none of MS_NOATIME,
MS_NODIRATIME, MS_RELATIME and MS_STRICTATIME keeps the three
atime bits. tmpfs_remount takes them from stflags under mount_lock
before publishing the new flags. MS_RELATIME restores the default.
As at mount time, MS_RDONLY or ro makes the mount read-only.
The data's rw does not undo MS_RDONLY. statfs then answers the
new f_flags and limits.

Page capacity (emitted). At publication used is zero and room is
limit. The only subsequent writes to these three words are in
tmpfs_pages.c. A charge takes one from room by CAS, then adds to
used. A return decrements used by CAS, then adds to room. A
shrinking tmpfs_resize must first take the difference from room.
Its CAS and the charger's CAS compete on the same word. If both
saw the last unit only one can take it, even on x86-TSO. A return
between them can let both succeed because it supplies another
unit. All changes are locked operations, including the exchange
and the adds, so none wait in a store buffer. No page charge or
return takes mount_lock.

After TMPFS_RESIZE_TRIES losses, if the last CAS still saw enough,
the resizer exchanges room for zero. It can now fail for lack of
room, or a writer can see zero even if there will be a surplus.
To publish, CAS the old limit to the goal only if the goal plus
the amount taken covers the old limit. Return the excess by locked
addition, including the entire increase on growth. On refusal or
lost publication CAS, add back everything taken. Addition preserves
concurrent returns. The page step takes at most two loads and
TMPFS_RESIZE_TRIES + 3 locked operations. The model allows racing
resizers. With mount_lock no other resize can defeat publication.

Trusted caller (files/tmpfs.c). Serialize remounts with mount_lock.
Check the writer count first for a new read-only seal. For an
nr_inodes request also take the name lock, in that order, through
commit or refusal. The root has the first charge before publication.
After publication every addition to charged (node or extra name)
tests nlimit and adds under this same name lock. A return subtracts
atomically and can only reduce the count. Thus validating a finite
new nlimit against charged is sufficient up to the exchange that
sets it. No allocation or node lock in either new section.

Check both restrictions on adding over none and the name limit
before calling tmpfs_resize, the last fallible step. On EINVAL it
has kept the previous limit and returned its entire reservation.
Undo a provisional read-only seal on failure. On success publish
the requested bnone and nlimit and the new flags. No failed
request commits even one option. Without a size limit bnone is
set and the same accounting uses frame_total, both at creation
and on removal, even from a higher finite limit. The parser and
tmpfs_args_fill keep each goal and initial limit within
TMPFS_OPT_MAX (including percentages under the frame_total bound
in arch/x86_64/INVARIANTS.md). So even take + goal fits a word.
The proof uses natural numbers. These C bounds, the locks, the
answer protocol and the name invariant are trusted.

tmpfs_statfs samples each word once without the locks. For a
finite block count it reports min(room, limit) free and available,
so a reservation already looks used. For finite nlimit it subtracts
charged only when charged fits, otherwise reporting zero free.
Both totals and free counts are zero for a missing limit. Samples
can span changes. statfs_bounds proves the arithmetic for arbitrary
samples, including those from different instants. The C reads and
their use of that arithmetic are trusted.

The guarantee, and the protocol that keeps it. Once a remount to
read-only has returned 0, no file on the mount is open for writing
and none can be opened until a remount back; no changing call that
starts after the return succeeds; a changing call by path that had
already read the word may still complete (Linear PEB-1195: the
reference kernel waits the in-flight changes out, mnt_want_write
and sb_wait_write; here a changing call asks vnode_rdonly with a
plain read and one that read the word before the remount's store
may still change the mount — the seal covers the opens for
writing, and the calls that start after the return).

The count: struct tmpfs's wopen, the files open for writing on the
mount, moved only by locked adds and subtracts. The protocol, both
sides writing their own word and then reading the other's, so at
least one of them sees the other (x86's locked instructions are the
full barriers the argument needs; a plain store would sit in a
store buffer and both sides could miss each other):
  a writing open (tmpfs_open, after file_for_vnode's plain check of
    the word, the cheap refusal): the count is raised with a locked
    add, then the mount's rdonly word is read; on the word the unit
    is given back with a locked subtract and the open is refused
    EROFS. The spurious EROFS of an open racing a remount that then
    answers EBUSY or EINVAL, and of a remount answering EBUSY over opens that
    then end in EROFS, are the honest residue of the protocol;
  a remount read-only (tmpfs_remount, under the mount lock, which
    serialises remounts): the word as it is, read under the lock (a
    remount beside one that has just sealed finds it set and takes
    the other branch, and cannot put the word back as it was on an
    EBUSY of a mount read-only already); for a mount becoming
    read-only the word is stored with an exchange, then the count
    read; on a count not zero the word is stored back and EBUSY,
    before a limit below what is used is refused (the reference
    kernel's order, measured). A remount of a mount read-only
    already has no protocol and no EBUSY.

Where the count lives. Raised only at tmpfs_open, called for every
non-O_PATH open of a regular file (file_for_vnode's `asks`,
files/vfs.c), which file_open_vnode (files/vnode.c) calls and
nothing else does; given back only at the file's release,
tmpfs_file_release — the release of the tmpfs's regular file's table
(tmpfs_vops's reg_fops: the core's three bodies, exported as
vfs_regfile_*, and the release), which files/vnode.c's file_put
calls at the file's last reference (file_release,
files/vnode_prims.h), however many descriptors named it (a dup and
a fork share the file), and before the file's vnode is put. Every
failure after the raise meets the release or an explicit undo: the
protocol's own EROFS undoes it in tmpfs_open; file_open_vnode's
file_ops_open finds no open of the file's own (the table has
none); a full descriptor table is found after the open
(syscall/ABI.md) and the file is put, its release giving the unit
back; every close, exit and exec drops the last reference through
file_put. A leaked unit would make every later remount EBUSY; the
judge tries the paths it can (a writer open with the table full,
then a remount read-only answering 0; a dup'd and a forked
child's writer, EBUSY until the last closes).

files/tmpfs_remount_sim.py runs the protocol on executions under
x86-TSO (a store buffer per CPU, the locked instructions draining
it) and checks the guarantee at every answer: a remount's 0 with no
writer open; no open answered 0 after a remount's 0 and before a
remount back; a remount's read of a count not zero with a writer or
an open in flight behind it. The spurious EROFS the protocol allows
is not hidden: no check counts an EROFS answer. Four mutants must
break it — the open reading the word before it raises the count, the
remount reading the count before it stores the word, the release
that does not give the unit back, and the word read before the lock
(the bug found 2026-12-10 and mended in tmpfs_remount: a remount
that read the word as read-write, waited for a remount that sealed,
and re-sealed or unsealed behind it). The simulator keeps a
successful open counted from its read but makes it available to
close only after its answer (seed 10621).
A separate interleaving test runs page and name charges, returns,
resizes and statfs, checking both bounds and capacity at every
step. Eight mutants cover the stale page charge (6 over 5), either
omitted name lock, partial commit, overwriting a concurrent return,
and three unsafe statfs readers. `make -C files check` runs both
tests and all twelve mutants.

The attributes (PLAN.md, w2c; files/tmpfs.c, trusted). A node has
three times (CLOCK_REALTIME at tick resolution T, proc/proc.h's
clock_ns), an owner, a group and a count of the frames of bytes it
holds (st_blocks, eight a frame, as Linux's; after a truncation to a
size that is not 0 an upper bound, exact but where the pages cut
held holes). Each, and the permission bits of the mode, is written
and read under the node's lock; the type bits are written once,
before the node is reachable. The times move as the reference
kernel's tmpfs moves them (user/t_tmpfs.c's lines): a create sets
the new node's three and its directory's mtime and ctime; an unlink
the directory's mtime and ctime and the node's ctime; a write that
takes a byte, an O_TRUNC open (of an empty file too), a truncation
(to the size it was too) the mtime and the ctime; chmod and chown
the ctime; utimensat what it is given, UTIME_NOW the clock's, and
the ctime.

O_PATH drops O_NOATIME. Otherwise O_NOATIME on the shared open
file skips accessed for regular reads and getdents64. A zero-byte
read or pread64 on a regular file still calls the vnode read under
the data lock. It copies no bytes and leaves the position unchanged.
An empty readv element skips that call. A zero-byte read on a
directory returns EISDIR.

For file reads (including exec), directory reads through an open
file, readlink and link follows, accessed samples stflags with an
acquire load under the node lock. A read-only mount or ST_NOATIME
keeps atime, as does ST_NODIRATIME for directories. ST_RELATIME
updates it when it is no later than mtime or ctime or is a day
old. Strict atime records the clock on every access.
MS_STRICTATIME takes precedence over MS_NOATIME, which takes
precedence over MS_RELATIME (Linux 6.12, user/t_tmpmount.c).
The directory read releases the node lock before looking up any
entry under the name lock. A reverse walk takes no such sample.

setattr (vnode_ops.setattr, files/vfs.h's KATTR_* mask, FUSE's
SETATTR's bits) is one section of the node's lock, its frames
freed after. chown of a
non-directory clears S_ISUID, and S_ISGID where the group may
execute, as measured.
Size changes on tmpfs serialize at the node gate. Intent excludes other
changers and new fork builders. After builders drain, invalidation
advances the epoch. A shrink takes the whole index out of circulation,
retaining all slot charges while proc sweeps without files locks. A
nonzero cut restores the tree under the lock and runs tmpfs_index_cut
before reopening admission. Zero takes the root outright. A detached
tree passes to tmpfs_tree_free. Each removed data slot drops its own
reference and refunds exactly one charge. Index frames remain exclusive.

A shared store may dirty the suffix beyond EOF. The byte bound in the
index model describes ordinary I/O and the cleared tail at publication.
Before exposing those bytes, growth revokes cached tail aliases and
zeros the suffix. An extending write stages a chunk before the walk.
Other position users back out of both locks on intent, keeping append
and position stable until commit. Explicit offsets use only the data
lock. No copy fault waits for a sweep under either lock.

What a racing lookup is promised, in the form of "The mount table
after boot" above. Each of the four operations answers for the
directory as it is at one instant, its release: a lookup's answer is
the node of the listed record of that name, or none with no listed
record of that name (lookup_sees); after a create the name is
listed, naming the new file or the one that was there (insert_sees),
so two creates of one name make one file; after an unlink no listed
record has the name (remove_sees). A walk asks one such question for
each component it looks up in a tmpfs, each at its own instant, as
it asks the mount table at each crossing: where a name changes
between two of them the walk arrives where the path names in the
world its own questions saw, which need not be a directory that
ever held; a walk during which no name of its path changes arrives
where the path names. Each tmpfs lookup is of its directory at one
instant. The join for a walk through several tmpfs directories whose
names change between questions remains owed, in u1b2's form; wiring
the directory syscalls does not prove that composition.
Guarantees, of files/tmpfs_dir.lean's program (seven functions since
w2d, 2026-11-17: lookup, insert, remove and next, and the
directories' own, root, parent and orphan; an insert that can make
its node a live directory whose parent word is the directory it
was made in, a remove that can take an empty directory's name and
make it a dead one in the same section; under the lock's
specification, and a test that does each with any name and any
node). Beside the statements below, of directories:
dead_empty, lookup_dead and create_dead (a removed directory lists
nothing, answers no lookup and takes no name), link_unnamed (PEB-1105:
a non-new insert, nw 0, of a node whose link count is zero makes
nothing and answers the error, unless the name already existed;
link_unnamed_tso under x86-TSO), rmdir_empty (the
directory an rmdir took listed nothing in the section that made it
dead), parent_live (a parent word names a node that is not
released, the word being a reference), parent_tree (the parent
words have no cycle but a root's own), file_alone (a node that is
no directory has no parent word and is no node's parent). The
kernel calls these paths (w2d): mkdir inserts with kd 1, rmdir
removes with wd 1, and release asks orphan for the parent word's
reference, puts it with neither tmpfs lock held, and frees the
node. A removed directory's readdir reports no entries; a live
directory's ".." reports its parent's inode. The emitted remove
calls tmpfs_unlinked after releasing the name lock: that trusted
wrapper sets the exact removed node's ctime while the name's
reference still holds it, then performs vnode_put's modeled body.
Only the ctime words are outside the directory model. The statement
on the actual C bodies, with the lookup/remove replacement race
forced, is test/tmpfs_unlink/run.py (the pre-w2d glue fails it).
The statements, on any number of
CPUs, in any interleaving, from any state the invariant holds of,
and of x86-TSO runs (the program has no plain store,
tmpfs_dir_tso): name_mutex, two CPUs inside the lock's sections are
one; dir_list, at every instant, inside the sections too, the
directory is a list from its head to NULL, no record twice, every
listed record naming a node and not free, no two of one name;
vnode_count, a vnode's count is the references kept elsewhere, the
records naming it and what the CPUs hold, so named_live, a vnode a
record names is not released; get_live, the three vnode_gets of the
emitted functions are of a vnode whose count is not zero;
lookup_sees, insert_sees, link_unnamed, remove_sees, above;
next_listed, the record a listing reports is listed; link_count,
link_names and link_names_at_release, a node's nlink is the records
naming it (and, inside a section, the windows between a record's word
and the count's store; at insert's release no CPU is in a window
unconditionally);
record_once, a record in a CPU's hand is in no other's, not listed
and not free; freed_unnamed, at count zero nothing is kept
elsewhere, no record names the vnode and no CPU holds it.
Guarantees, of files/tmpfs_pages.lean's program (find, make, detach,
zero and cut under each node's lock by its specification, free and
resize outside it, a test over any node, any page and any order, with
the bytes a write copies and the size it stores as files/tmpfs.c
has them, and a truncation to any size), likewise, and of x86-TSO
runs: node_mutex; frame_once and its
cases, a frame is in at most one place, one slot of one index or
one node's root word or one CPU's hand; index_kinds, a root's slots
hold index frames and an index frame's hold frames of bytes;
charge_is and charge_pages, the mount's `used` is the frames of
bytes and charges in flight. capacity and capacity_tso give
`used + room + cpuSum cpu heldRoom = limit` at every step, counting
reservations, pending returns and resizers' private balances.
Hence charge_le and charge_le_tso even during a resize.
resize_reachable exhibits a TSO run from zero through growth to
two, a page made, then a shrink to one. The other guarantees are
find_in_index, the frame a find answers is the one in the page's
slot at that instant; detach_empty, after a detach the node has no
index; free_clean, the freeing of a detached index leaves no frame
of it in a slot; zero_past, at every instant every byte of a file
at or past its size reads zero (a ghost bound per frame of the bytes
that may be set: 0 for a frame tmpfs_frame_new hands out, raised by
a write after the size, cut by tmpfs_frame_zero, forgotten at the
free), so an extension, by a write past the end or a truncation up,
reads zeros; cut_clean, after a truncation's zeroing and cut, still
under the lock, no page wholly past the new size has a frame and
the new size bounds every byte that may be set, and the size's
store keeps zero_past; freed_back, once the cut's tree is freed the
CPU holds no frame, so by frame_once every frame wholly past the
size is back with the allocator unless an index or a hand has it
again. The simulator (files/tmpfs_pages_sim.py) has the bytes
themselves and ten mutants, the zeroing left out among them. With freed_unnamed this is tmpfs_freed of the
survey for one level: a node's frames and record go back exactly
when no directory names it and nothing references it, and until
then every frame of it is owned and in its index. The two halves
are joined in words: release is called at the count's zero
(vnode.c) and frees what the index holds (tmpfs.c, read).
The walk to the parent (PLAN.md's g6: files/parent_inv.lean's
parent_arrives, proved of files/walk.lean's program while this grain
was stated against it as a hypothesis) is what makes a create or an
unlink by path act in the directory the path's parent names, on the
path's last component. files/tmpfs_path.lean joins the two,
create_names and unlink_names: the walk's answer is the reference
kernel's parent and last component, and at the operation's release
the directory lists that component (create) or does not (unlink).
Each is of two runs, the walk's and the directory's: that calls.c
hands the one's answer to the other is read. Nothing else here
rests on the walk: the directory's and the index's theorems are of
the operations whatever directory and name they are handed.
Trusted: the corner cases files/calls.c decides from what the walk
hands out (an empty last name, "." and "..", a slash after the
name); g6's measurements (test/parent) and user/t_tmpfs.c's lines
are their judges.
Relies on (files/tmpfs.c, files/vfs.c, files/calls.c, trusted):
tmpfs_prims.h's contracts (a name compared and copied whole; a new
frame zeros, its owner the tag asked; a frame freed is the
caller's alone); a record is kmalloc'd before the section and freed
after it by the one caller that holds it; no other code writes a
directory's words, a record's, a node's root or a published mount's
`used`, `room` or `limit`;
the arithmetic from a byte range to pages and from a count to runs
of one page (tmpfs_read, tmpfs_write), and that a file's size is
written under its node's lock; that the core holds that lock around
every read and write (pos_lock, and exec's image_read); that
release runs once, at the count's zero; the position protocol of
readdir (0 is ".", 1 is "..", then the names below a bound set when
".." is passed: a name made later is not listed, one removed is not
answered, the rest once, newest first); the model's node is the
C's storage node of a tmpfs_node (tmpfs_node::own, which tmpfs_nd
finds the node from: every vnode tmpfs.c hands these programs is
one, "A tmpfs's busy answer is a count" below); and tmpfs_dir_insert's
`nw` flag (PEB-1105): tmpfs_make passes nw 1 only for a freshly
allocated node of node_new that no other thread can reach until the
insert publishes it. tmpfs_link passes nw 0 (see the trusted C
ledger in arch/x86_64/INVARIANTS.md).
Not proved: the two modules' and files/vnode.lean's counts as one
equation (each is of its own words, joined by the count they share,
as the mount table's is); the order of cookies and that a listing
answers the greatest below its bound (files/tmpfs_dir_sim.py checks
both on executions); that a hole reads as zeros and a read returns
the bytes written (tmpfs.c's copies; user/t_tmpfs.c judges them);
a bound on the name lock's section (a directory's length, at most
the mount's node limit where it has one, with hard links also
charged: one search a section except for rename, described below,
an unmount's busy answer among them since x-tmpfs-busy) or the
node lock's (the call's count); that busy is exact (below: a
count, its invariant run on executions and judged, not proved);
the frames of bytes as a bound on memory beyond `limit` (index
frames are not charged: at most one for each TMPFS_SLOTS pages and
one root a file).
Rename (w2e, PEB-1060). The core (calls.c, trusted) holds both
parent references through the operation. The two names point into
the thread's two path copies. Final symlinks are names like any
file's. The mount comparison and the checks for dots, root and
read-only come before tmpfs sees the names (syscall/ABI.md).
tmpfs_dir_rename.lean emits one section of the same name lock.
Two final searches, the parent walks and all refusals precede any
change. A walk from the destination parent prevents a cycle. The
reverse walk detects replacement of an ancestor (ENOTEMPTY).
NOREPLACE tests for an existing name before the same-node no-op.
The move detaches any victim, searches again for the source (its
predecessor can have been the victim), detaches it and puts the
same record at the new head with a new cookie. No allocation and
no charge for moving a name. The victim loses a link, an empty
directory also its dot and the parent's subdirectory count. The
moved directory exchanges parent references across directories
and transfers the subdirectory count. A removed directory keeps
its parent until its last release, as for rmdir.

The sequential proof (tmpfs_dir_rename_thm.lean, Model.Run.Ev,
under the name lock) uses the directory invariant's TOK with
the same three-record bound. scan_run proves the two searches
and rescan, climb_run the parent loop. rename_atomic proves the
emitted splice changes exactly the two bindings. rename_tree
proves the emitted move from Ready preserves TOK and Forest and
has those same bindings, including after retiring the victim.
Forest ranks every non-root parent edge without a node bound.
tmpfs_dir_rename_check.lean's locked_safe joins them from arbitrary
names, including all refusal branches. Either the store is unchanged
or exactly the requested name is moved over a different node or
an absent name. same_inode and noreplace give the decision at the
two final nodes. file_counts gives a file replacement's link-count
delta. The exact errno order is judged.
These are section results separate from the seven-operation
interleaving proof above. The combined concurrent reference and
link count equations including rename are outside the proof.
After release, tmpfs_renamed (tmpfs.c, trusted) stamps the exact
pinned node's ctime and both parents' mtime and ctime, puts the
temporary pin, and passes the victim to tmpfs_unlinked for its
ctime, charge and put. The detached record alone is freed here.
Judged against Linux by user/t_tmprename.c.

Links (PLAN.md, w2f; PEB-1105; files/tmpfs.c and files/calls.c,
trusted; the proved part files/tmpfs_dir_thm.lean's link_unnamed and
files/tmpfs_path.lean's link_names). A hard link is one more record
naming a node, made by tmpfs_dir_insert handed the node the old path
names with nw 0: files/tmpfs_dir.lean's test chooses nw freely, so
every statement above holds for arbitrary callers, and link_names
joins the new path's walk to insert_sees with nw 0 and
link_names_at_release (no quiescence hypothesis needed at release): a
published link leaves nlink at least two (a node whose last name was
removed is never given a name again), a refusal is either a removed
directory or nlink 0 with the caller's record in no list, and nlink
equals the records naming it. create_names takes nw ≠ 0 (tmpfs_make)
and keeps its dead-directory-only refusal.

A symbolic link (PEB-1106) is a node of its own (S_IFLNK, mode
0777). Before publication link_text sets its immutable size and
NUL-terminated text. Below TMPFS_SHORT_LINK (128 bytes excluding
the NUL) the text lives in a slab allocation. Otherwise the private
node gets page zero by tmpfs_page_make and tmpfs_page_find under
its lock. PATH_MAX_KERNEL fits in one frame including the NUL.
No truncation or write can change a link. A long link holds one
page regardless of the number of names or open references.

The page proofs above apply unchanged. charge_is and capacity
count the data page against size= even across resize. Index frames
have no charge. On failure tmpfs_make drops the private node, so
even a partial index or a lost insertion race goes through release.
At last put or unmount free_contents frees a short text directly
and detaches the index under the node lock. tmpfs_tree_free frees
it outside the lock (detach_empty, free_clean), returning the data
charge. The choice of storage and these calls are trusted C.
user/t_tmplink.c checks the boundary, both free block counts,
ENOSPC, the last close and recovery of data and index frames.

A walk holds a reference while reading the immutable vnode.link.
Only a follow reaches walk_push, which requests a zero-byte
readlink before walking the target. On tmpfs this takes the link's
lock alone to apply the same mount policy as readlink, even if
the target is missing. A read-only mount keeps the old time.
The text itself needs no lock.

The core refuses a directory (EPERM) and a node of another
mount (EXDEV) before the filesystem is asked, which refuses both
again; a node whose nlink has reached 0 is refused ENOENT inside
tmpfs_dir_insert under the name lock (nw 0), so a link racing the
last unlink cannot name the node again (at a full nr_inodes limit,
name_charge runs first and answers ENOSPC for a free name where Linux
answers ENOENT: syscall/ABI.md). nr_inodes is charged a node each and,
as the reference kernel's shmem_link, a name more for each name of a
past its first (struct tmpfs::charged, the node's xnames: charged
before the name is published, given back by an unlink of a name or
at the release, each once, so the count is exact whatever the order
of a link and an unlink; `nodes` stays the nodes made). Busy counts
references from outside, never names, so a node of several names
is one node to it whatever its names (below); the teardown frees a
file at its last record. O_CREAT through a dangling link makes the
link's target (files/calls.c, create_through: the text walked to its
parent from the link's directory, at most SYMLINK_MAX links). Not
proved: what calls.c decides before it asks (the order of the
refusals, judged by user/t_tmplink.c), the charge's arithmetic
(judged by t_tmplink's counts and by t_tmpstress's links phase: the
free nodes back exactly), that busy is exact with links (t_tmplink's
unmount). The simulator (files/tmpfs_dir_sim.py) counts a file's
second name, the removal of one of two, and unnamed-node refusals;
`make -C files check` runs its directed two-CPU link-after-last-unlink
schedule and verifies that main's pre-fix behaviour ("link of an
unnamed node") fails it, and the change of the insert's count to a
first name's fails `mutants`.
A tmpfs's busy answer is a count (PLAN.md, x-tmpfs-busy and
x-tmpfs-held-emit; the owner, 2026-11-25: "make it constant time by
counting references from outside the filesystem"). Until then an
unmount's busy walked every directory of the mount in one section
of the name lock. Now it is two loads, and the three functions
that keep the count are emitted from files/tmpfs_held.lean with
its invariant and step theorem (files/tmpfs_held.c).
The objects, in the owner's words: "There really are two nodes
here just as for an on-disk file system: the "storage" node (which
happens to reside in RAM and be represented with a vnode-like
layout) and in regular, in-memory vnode that represents a file in
active use." A tmpfs node (files/tmpfs.h) is both. The storage node
(tmpfs_node::own, with the node's tmpfs part) is the filesystem's
own record: it is what tmpfs_dir.c's programs are handed and what
a record and a parent word name, and its count is the filesystem's
own references: its names (records and parent words), one unit
for each time the node is in use, and the references in a hand
inside an operation. The vnode (tmpfs_node::v) is the only one the
rest of the kernel is ever handed: every vnode a tmpfs operation
answers is one, so every reference on it is from outside the
filesystem (an open file, a filesystem context's root or cwd, a
walk, a mount's record of its root or of the vnode it covers),
taken and put by the emitted vnode_get and vnode_put, whose
theorems are of it as of any vnode (files/vnode_inv.lean,
vnode_count). The vnode is in use while its count is not zero; a
use is the stretch from the count's leaving zero to the end of the
release its next zero calls. The mount's `held` counts the nodes
in use.
Who changes it, holding what. tmpfs_hand_out (the one way a vnode
leaves the filesystem: a lookup's, a parent's, a maker's storage
reference becomes a reference to the vnode) adds one to a vnode
count that is not zero by compare-and-swap with no lock and puts
the storage reference; where the count is zero it takes the name
lock, reads the count again, adds one to `held`, exchanges the
count for 1 and keeps the storage reference as the use's unit.
tmpfs_held_release (what the vnode's release calls, from the
vnode_put that took its count to zero, no lock held) puts the
unit, which may free the storage node, and then takes one from
`held`, its last touch of the mount. tmpfs_held_busy, under the
name lock (its caller under the mount lock), loads `held` and then
the root vnode's count: 1 and 2 (the record's reference and the
unmounter's) is "not busy". The mount makes the root in use (held
1, the record's reference) before anything can reach it.
Guarantees, of files/tmpfs_held.lean's program (the three
functions, and a test that is their callers: the mount made and
published or refused, a walk's crossing, lookup, create, link,
unlink, duplicate, the puts, an unmount to its answer, the two
puts and the teardown; 279 instructions, any number of CPUs, the
two locks through the adaptive lock's specification, vnode_put by
its body; files/tmpfs_held_thm.lean, from the invariant
files/tmpfs_held_inv.lean states and the step theorem
tmpfs_held_w1.lean to tmpfs_held_w6.lean prove; no sorry, no
axiom beyond the three standard ones):
  held_is_uses   `held` is the nodes in use, plus the releases in
          flight (from the vnode's count down that found one to
          `held`'s count down), plus the hand-outs between their
          add to `held` and their store;
  vnode_count, storage_count   a vnode's count is the references
          in hands, and the record's to the root while the mount
          is published; a storage node's is its names, the
          storage references in hands, and a unit while its vnode
          is in use (unit_beside); so a vnode in use has its
          storage node, counted, allocated, not being freed
          (in_use_live), and a storage node not allocated has no
          count of either kind, no name and no hand (freed_clean);
  leaves_zero    a step that takes a vnode's count from zero is
          tmpfs_hand_out's exchange, by a CPU that holds the name
          lock, or the mount's maker's of the root's; the
          instructions that write a vnode's count are seven,
          checked against the text; under the lock a count read
          as zero stays zero to the store (zero_stays); the two
          gets are of counts that are not zero (get_counts_live);
  handout_from_zero   the classical case, a hand-out that meets a
          count of zero while that node's release has not ended.
          The storage node cannot be freed (the hand-outer holds a
          storage reference, which becomes the new use's unit);
          `held` counts the new use and the release in flight,
          both; the release's put of the old unit is then not the
          last (release_not_last) and its count down of `held`
          ends the old use only. The two uses share neither a unit
          nor a count;
  busy_exact, quiet, no_handout   at the record's unpublishing
          after a not-busy answer `held` is 1, the root's count 2
          and no other vnode has a count; from that answer under
          the two locks to the end of the teardown no other CPU
          has anything of the mount (no reference to a vnode or
          to a storage node, no release in flight, no hand-out
          midway, no window on a record), so none is inside
          tmpfs_hand_out or any operation of the mount: no
          hand-out can happen before the teardown;
  teardown_counts, teardown_leaves_none   the teardown reads
          `held` as zero and, of each node, a storage count that
          is exactly the names it took off, a vnode count of zero
          and no other hand: tmpfs_unmount's two panics cannot
          fire; after it no node is allocated;
  freed_once, release_reads_zero   at each free of a storage
          node both counts are zero, it has no name and is in no
          hand, it is allocated and this CPU's is the one window
          on it; tmpfs_release's read of the vnode's count is of
          zero (its panic cannot fire);
  name_lock_mutex, name_lock_outlives   one holder to the name
          lock; a CPU inside a call of it is at the lock of a
          mount that is there, at the lock's real bodies too
          (files/tmpfs_held_c.lean, name_lock_outlives_c, by
          model/Refine.lean);
  prog_storeFree, inv_tso, quiet_tso   the program has no plain
          store (a count's first 1 is an exchange), so its
          x86-TSO runs are its runs.
One a reference, not one a name: names are references to the
storage node and are in no term of `held`, so a file of five names
open once is one use, and open through two of them still one.
Relies on (files/tmpfs.c, files/vfs.c, the emitted files/vnode.c
and files/mtabd.c, trusted or proved elsewhere; each read against
the test, arch/x86_64/INVARIANTS.md, tmpfs.c, "The count of
uses"): that every vnode a tmpfs operation answers comes from
tmpfs_hand_out, called with one storage reference of the caller's
and no lock, and that nothing else stores a vnode's count but
tmpfs_mount (the root's 1, with `held` 1, before the record is
published); that the vnode's release calls tmpfs_held_release
once for each zero of its count, with the mount read before the
call, and the storage node's release is tmpfs_release, called by
vnode_put at that count's zero; that the rest of the kernel calls
an operation of a tmpfs vnode only across a reference to a vnode
of that mount, and takes a vnode's count from zero nowhere
(vnode_get is of a vnode held: files/vnode_inv.lean, get_live;
mount_root_get under the mount lock, of a published mount's
root); that a storage reference is taken from a name only inside
the name lock's section that found it and a name's own is put
after the section that took the name off (files/tmpfs_dir.lean,
get_live); that busy is asked under the mount lock by a caller
that holds one reference to the root, and on "not busy" the
record is unpublished before that lock's release
(files/mtabd.lean, mount_remove), the two references to the root
put, and then the teardown run by that thread alone (files/vfs.c,
vfs_umount; vfs_mount where the record is refused).
Not proved: that files/tmpfs.c and files/vfs.c are the test (they
are trusted C; the lines above are what was read); the directory
program, the vnode's program and this one as one program (each is
of its own words, joined by what each assumes of the others: a
name is a count here, a lookup's section an instruction there);
the model's sizes beyond three nodes and one mount at a time; a
count's wrap.
The teardown (tmpfs_unmount), after "not busy", the record
unpublished and the two references to the root put (the second
ends the root's use: `held` 0): every record's and parent word's
reference taken off its storage node's count and each node freed
with both counts at zero. Its two panics are teardown_counts'
statement, proved of the model and asserted at every node of
every unmount. Its length is the mount's names; nothing bounds it
by a constant and nothing waits on it (LOCKORDER, tmpfs).
One mount is enough, and why. The model has one mount, made and
torn down again and again; the kernel has several at once. Three
facts of files/tmpfs.c carry a theorem of one to each of many, each
read: every shared word the three functions touch is one mount's
(its `held`, its name lock, its nodes' two counts: they are called
with n->tf and n, or with tf); a node never changes mount (n->tf is
written once, by node_new, before the node has a name or a
reference); and no reference counted in one mount's sums is to a
node of another (tmpfs_link refuses a node of another mount, EXDEV,
twice; a lookup and a parent word answer nodes of the directory's
mount; a walk that crosses into a mount is handed that mount's own
root, counted there under the mount lock). So the runs of two
mounts are pairs of runs of one over disjoint words. Not run: the
simulator with two mounts (the listing is of one; a second is a
second copy of every word).
vnode_put and vnode_get, as the proof used them (the owner's
question of this pair, and input to the calls by contract,
PEB-1115). The model has vnode_put by its body, the emitted text of
files/vnode.c instruction for instruction (a load, the
compare-and-swap loop, the release where the old count was 1); no
theorem joins the two listings, they are read (of the two forms
the calls by contract name, this is neither "the real vnode_put
refines the bare decrement loop", files/vcount_c's, nor "the loop
is one atomic step": the whole body is in the program, each
instruction a step). What a caller's
proof needed of each, which is what a contract would say:
  vnode_put(x)   requires: the caller holds one reference to x, and
          no lock x's release takes. Ensures: that reference is
          gone; x's count is one fewer by a read-modify-write that
          never counts down from zero; the release ran, once,
          exactly where the count went from 1 to 0, in the caller's
          thread before the return, and nothing of x is touched
          after it.
  vnode_get(x)   requires: the caller holds a reference to x (so
          the count is not zero and stays so across the call).
          Ensures: the count is one more, the caller holds two.
          Never called on a zero count: the model's test has no
          such call, and `plain` is the mutant that makes one.
The cost of the two nodes, as landed and kept: the vnode is inside
the storage node for the node's whole life, one address a node for
good, so a node is one struct vnode larger less the walk's mark,
336 bytes where it was 256, in use or not, and not charged to
size=.
The callers' obligations, each with the site in files/tmpfs.c that
keeps it (the lines the Relies on above is read against):
  a vnode answered is handed out   tmpfs_lookup, tmpfs_make (three
          places) are the callers of hand_out, which is
          tmpfs_hand_out(n->tf, n) and `return &n->v`; "." answers
          vnode_get(dir), of a vnode the caller holds;
  a storage reference from a name is taken in the section that
  found it   tmpfs_dir_lookup and tmpfs_dir_parent (emitted,
          files/tmpfs_dir.lean, get_live); `nolook` is its mutant;
  no lock at the hand-out   hand_out's callers hold none (the
          name lock's sections are inside tmpfs_dir.c's functions);
  the count read again under the lock   inside the emitted
          tmpfs_hand_out now (`noreread`);
  the vnode's release   tmpfs_vnode_release reads n->tf and calls
          tmpfs_held_release, nothing after;
  the storage node's release   tmpfs_release: panics on a vnode's
          count not zero (asserted; release_reads_zero);
  the first counts   tmpfs_mount: `held` 1 and the root vnode's 1
          by exchanges, before the record is published;
  busy under both locks   tmpfs_busy, called by mtabd.c's
          mount_remove under the mount lock; tmpfs_held_busy takes
          the name lock;
  the teardown alone   tmpfs_unmount: panics on `held` not zero
          and on a node with a count left (asserted, at every node
          of every unmount; teardown_counts).
What changed in files/tmpfs.c at the emission: hand_out's body,
twenty lines, is the call; tmpfs_pub_release's put and count down
are the call (and the function is tmpfs_vnode_release); held_beyond's
section and two loads are the call; tmpfs_mount's `held = 1` is an
exchange. The behaviour is the same; the emitted hand-out is one
loop where the hand-written text was two, the second under the
lock.
On executions: files/tmpfs_held_sim.py reads the instructions
from files/tmpfs_held.lean's listing and the roles and per-CPU
clauses from files/tmpfs_held_inv.lean's text, and runs them on 2
to 5 CPUs, an instruction a step: 300 runs of 6000 steps hold
every clause, each run then drained to rest, where the unmount
must answer "not busy" and leave every word zero. Beside the
clauses, by the state alone: no touch of a freed node or mount,
no count down from zero and no get at zero, a vnode's count
leaving zero only under the name lock, a free once and at zero,
quiet. Ten mutants of the listing fail, each by the state alone
and, but the two that move instructions (nolock, early), by the
clauses: a hand-out from zero that does not count
(nocount), a release that takes two (twice), a hand-out from zero
with no lock (nolock, also by a schedule made by hand,
`directed`: the hand-out run between busy's two loads), a release
that counts down before it puts its unit (early: met by the random
runs and by a second directed schedule at once), busy without the
root's count (noroot), an add to a zero count with no use counted
(plain), a hand-out that keeps its
storage reference (nounit), busy that always says no (nobusy),
the count not read again under the lock (noreread), a lookup that
takes no reference in its section (nolook).
Judged: user/t_tmpmount.c's 469 lines (22 of them a vnode in
use: a cwd at the root, a file open by a second name with the
first unlinked and with both, a link's target open with both
inside, the link itself held, a link inside to a file outside,
which holds nothing of the mount, a link outside to a file
inside, an O_PATH descriptor, a duplicate, a descriptor a child
inherited, another process's cwd, a descriptor in flight on an
AF_UNIX socket, a mount two down), and user/t_fusehold.c's ten: a
walk that followed a tmpfs link into a FUSE mount and is parked
in its daemon's LOOKUP holds the link, EBUSY, and 0 when the
daemon has answered. Every line the reference kernel's, unchanged
by the emission. One difference, on a "d:" line: a program
running from a file of the mount is EBUSY there and 0 here
(syscall/ABI.md, umount2).
FUSE counts child references under the node table lock at unmount
(fuse_vnops.c, fusefs_held). Three passes of at most FUSE_NODES_MAX
slots clear the counts, count the children and check the references.
A child pins its parent. The lock keeps each parent pointer stable
and excludes insertion and eviction during all three passes.

Simulators: files/tmpfs_dir_sim.py and files/tmpfs_pages_sim.py
(each the emitted program's listing with the invariant's clauses;
four changes to each fail) and files/tmpfs_held_sim.py (above).
Judges: user/t_tmpfs.c in test/diff, a
hundred and twenty lines against the reference kernel's tmpfs; the
shell session's "t: tmp hi 0"; user/t_tmpstress.c in test/boot,
four threads on eight names, ending with no name, no frame a
tmpfs's and the free frames back; user/t_tmpmount.c in test/diff,
mount(2)'s options, statfs's counts, ENOSPC by pages and by nodes,
and the unmount's answers against the reference kernel's.

The tmpfs's mount options (files/tmpfs_opts.lean -> tmpfs_opts.c,
with tmpfs_opts_run.lean; PLAN.md, w2g). tmpfs_opts_parse(s, len,
src0, o) reads mount(2)'s data string for "tmpfs" a byte at a time
as the reference kernel's shmem_parse_options and fs_parse read it:
size=, nr_blocks=, nr_inodes= (memparse), mode= (octal), uid=, gid=
(kstrtouint, base 0), huge=, inode32, inode64, noswap, source=, the
superblock's flag words, of which ro and rw, sync and async, mand
and nomand are kept, the last of each pair (sbro, sbsync, sbmand:
1, 2, or 0 for neither; files/tmpfs.c's tmpfs_args_of turns them
into f_flags over mount(2)'s); the module's comment has every rule.
Guarantees, of one CPU running it alone from its first instruction
(files/path_run.lean's run), in the form of fuse_opts_run's:
opts_inside, every byte read is at s + i with i < len (no NUL
needed, nothing past the string); opts_ends, the run is over within
(len + 2) * optsW + optsC instructions (762 and 77). The answer is
proved by opts_answer (tmpfs_opts_answer.lean). For every list of
len bytes at s, err and all fourteen fields at o equal spec src0 bs
(tmpfs_opts_spec.lean), including the fields kept on the first
refusal. The grammar accepts size=k as zero and nr_blocks=0 as
unlimited, refuses an empty nr_blocks=, and accepts and ignores
the four huge values. Numbers above 2^52 and percentages above
2^20 are refused. Agreement with the reference kernel is judged
by user/t_tmpmount.c's option lines and the host run of the emitted
text on each of them. The proof does not cover that comparison
or whether the C's 64-bit words hold the model's numbers
(the parser keeps every number at most TMPFS_OPT_MAX, 2^52, before
it multiplies by at most 1024, and a percentage at most
TMPFS_PCT_MAX). Relies on: the caller's length is the string's, and
the string is the calling thread's own (mountcall.c) or a constant
(start.c).

The initramfs's lookup (files/ifs.lean -> ifs.c; it was
initramfs.c's, trusted). ifs_find(dir, name, len) is what ifs_lookup
answers before it takes the reference. Guarantees: ifs_run, run
alone on a CPU over a directory whose children are a list through
next (Sib), it ends with memory as it was and answers lkOf: for ".."
the directory's parent, the directory itself where it has none;
otherwise the first child whose name is the len bytes at name, or
NULL; no local but its own is changed. Its body is in the walk's
program (below), so the tree the walk's theorem is about is the
inodes in memory, not an assumed function. Relies on: the tree is
built at mount and not written after (initramfs.c: node_new at
initramfs_mount only; read there); an inode is its vnode's address
and a name is below 256 bytes (ifs_prims.h, static asserts); every
vnode's lookup is this one (the one filesystem; ops->lookup is called
through vnode_prims.h's vnode_lookup, trusted). ifs_child_at(dir, i),
in the same file, is ifs_readdir's entry by index: child_at_tr, over
a directory whose children are a list L (Sib), it ends with memory
as it was and answers L[i - 2], or NULL past the last; ifs_readdir
answers "." and ".." itself and copies the child into the kdirent.

What a path names (files/naming.lean; no program is in it). Names is
the reference kernel's rule, over the path's components, a tree, the
links' texts and a mount table, to be read against Linux's
path_resolution(7): "." stays; ".." stays at the caller's root, and
at a mount's root goes to the mountpoint under the lowest mount
stacked there and then to its parent; a name is looked up; what is
arrived at is followed down through every mount stacked on it;
ENOTDIR under what is no directory, ENAMETOOLONG for a name over
NAME_MAX in a directory; an absolute path starts at the caller's
root; the empty path names where it starts (ENOENT for it is the
system call's). With symbolic links (PLAN.md, F4e): where a
component arrives at a link and components come after it, resolution
goes on over the target's components and then the rest, from the
caller's root for a target that begins with '/' and else from the
directory the link is in (so ".." after a link is the target's
parent); where the link is the last component it is followed only if
the lookup follows, which is the caller's word (stat, not lstat) or a
'/' at the path's end, and otherwise the link is the answer; at most
SYMLINK_MAX (40) links are followed and where a forty-first would be
the answer is ELOOP, so a loop of links is ELOOP; a path that ends in
'/' after a component must arrive at a directory, ENOTDIR otherwise,
and so must a lookup whose last component is a link it follows to a
target that ends in '/' after a component. The module's header names
each rule's constructor and its place in Linux's fs/namei.c, and what
the rules leave out: a link under a mount (none can be made here; the
order is Linux's, mounts first), "." and ".." (never followed on
Linux; here they arrive at directories, which are no links), an empty
target (in neither kernel's image), and the nesting limit (Linux's is
40 too, so the count binds first). The rules themselves are run over
the judge's image by files/walk_judge.py and agree with the reference
kernel on every line of user/t_link.c that says where a path arrives
(68 lines: the 55 names by stat and by lstat, the limit at 40 and 41,
faccessat, chdir, the stats after a chdir). walkP is the walk as
vnode.lean's vfs_walk, vfs_walk_run and vfs_walk_step make it of the
readers' answers and vfs.c's frames: one mount crossed down, one
climbed, no stop at the caller's root on the climb; the texts being
read a stack, the count of links, and wf->dir. It is a recursive
function whose definition Lean accepts because a link followed raises
the count and every other turn shortens what is left to read: that
is the theorem that the walk, as a function of the texts, ends.
Guarantees: walk_names, under Boot, walkP's answer is what the path
Names, error for error, for a lookup that follows a last link and for
one that does not; walkT_le, the loop turns at most the path's length
plus SYMLINK_MAX times (the longest target's length plus one) plus
one times. Boot, the hypothesis, is four facts of the mount table and
one of a filesystem: no mount is on the root of a mount; what covers
a vnode is a mount's root; a mountpoint is covered; the caller's root
is covered by nothing; a filesystem's root that covers nothing is
its own "..". They hold of the table at every instant: boot_tab
(files/mtab_boot.lean) makes Boot of any table with the structure
files/mtabd_inv.lean's invariant keeps (Tab: "The mount table after
boot", below), a mount on a mount's root being refused, and of a
filesystem whose root has no parent (initramfs.c's lookup of "..",
trusted; fs_ops' contract for any other). A chroot would have to
re-establish the fourth, or the walk would have to stop at the root
as Names does.

That the walk computes walkP (files/walk.lean, walk_j.lean,
walk_own.lean, walk_inv.lean), of the walk that follows symbolic
links: the program is vnode.lean's walkLS (with walkRunS and stepS
inside it), with each call of a reader of a text given
path.lean's statement for its body and each call of a reader of the
mount table mtab.lean's, the call of the filesystem's lookup
ifs.lean's with the reference and the answer as ifs_lookup makes
them, the calls of vfs_step and mount_covering loading their
arguments into the callee's locals (and the count of links kept over
vfs_step, whose callee has a local of its name), the walk's errors
their numbers, and the frames their bodies; the printer's text of it
is walkLS's, walkRunS's and stepS's (same_text, files/walk_same.lean).
The printer names the forward step vfs_walk_step and writes its
result through walk_step_out. These changes preserve the compiled
instructions (walk_step_name, files/vnode_gen.lean). The helper's
store through out is read in files/vnode_prims.h.
Trusted, and said so: the frames' bodies in the program (walk_init, walk_push,
walk_pop, walk_drop, walk_link, walk_wants_dir) are a transcription
by reading of vfs.c's hand-written functions, not emitted text; the
frames are locals of the CPU (wf->depth, wf->dir, and the two columns
of wf->fr[] each folded into a number by a pairing, a pop taking the
newest value and the rest from the environment until they pair to
it: the pairing is one-to-one, pair_inj, so the pop has one outcome);
path_component's body reads walk_last(wf, want_last) where its text
reads its parameter (files/walk_last.lean, wlS; componentW_run is
path_run.lean's theorem of it, carried by a check of the body's
instructions and not proved again), which until g6 it did not (it
read want_last, the same on a walk to the last component); and
walk_calls lists every call of the walk with how its arguments reach
the body it is given, so that a call's text cannot change unread
(same_text compares printed text, and a call prints as its text
whatever body it has). The old statement (walkS, the walk before
links) and its family are gone: no theorem is left of a walk that is
not emitted. One walk on each CPU, in any interleaving (a walk
assigns `path` at a push, so the program is not the walk in a loop).
Guarantees: walk_arrives, whenever a CPU's walk ends its r and w are
walkP's answer for the root, the start, the text and the follow flag
it was given (r zero and w the vnode, or r the error: ELOOP 40,
ENOTDIR 20, ENAMETOOLONG 36, the lookup's ENOENT 2);
walk_arrives_names, so they are what the path Names, for both values
of follow. In this model of the frames walk_push's panic on a frame
past SYMLINK_MAX is a loop the walk is proved never to enter (the
frames open are at most the links followed, at most 40: Fs, and the
step at the push), so the bound is a clause; of vfs.c's array it is
still read. It is a theorem of every state the program reaches
(Reach): the lookup's body (ifs.lean) and the mount readers'
(mtab.lean) are in the program. Relies on: Boot, above, of the mount
table with mtab.lean's two readers (boot_tab, for any table the
kernel can have; walk_arrives_tab is the theorem with it in place);
the table a list and each directory's children a list, and the
records' words, which no CPU writes during the walk: the theorem is
of a walk during which the table does not change, and what a walk
that races a mount or an unmount is promised is "The mount table
after boot", below (walk_arrives_mounts, the theorem of a run in
which the records' words change); the path's text a
NUL-terminated string in memory no CPU writes (Str.of_nul,
walk_text.lean: a buffer with a NUL in it holds one, so this is that
the caller's buffer has a NUL, which its copy-in leaves); each
link's text a NUL-terminated string at the address its vnode's link
word holds, and a vnode's being a link and that word not written
during the walk (files/initramfs.c's link_set writes the text once,
NUL-terminated, before the vnode is reachable, files/vfs.h: trusted;
the program writes none of it: calm); NULL no link; each CPU's walk
state its own (the program writes no other's: calm); want_last not
zero. How: one predicate per pc outside the readers (Jp, with the
turn of the loop as its ghost: where it stands, the text at the
cursor, the open frames, the count, wf->dir), and inside a reader
that the CPU runs it alone from an entry where Jp held
(files/alone.lean: a function that reads only memory nobody writes
and words of its caller's own is not disturbed by other CPUs' steps,
and its own steps are path_run.lean's run), so that at the reader's
end its theorem gives Jp again; path_begin is entered at two places,
on the path and in walk_push on a link's text. Not proved: that the
program's walk ends (the theorem is of a walk that has ended; the
function ends, above, and the lookup's and the mount readers' loops
have no bound stated). Owed: the frames emitted from Lean, which
would end their transcription's trust (PLAN.md, F4d's note); the
arrival under x86-TSO (the walk's only stores are to
its own walk state and to counts it does not read back); the
references and the arrival as one theorem (the counts are
vnode_count's, of vnode.lean's program, where the readers and the
frames are any answer; this program has the same instructions around
them); vfs.c's three callers and vfs_path_in, which pass the root,
the start, the buffer and the follow flag.

The walk to the parent (files/naming.lean's last section,
files/parent.lean, files/parent_inv.lean; PLAN.md, g6, the walk's):
vfs_lookup_parent's walk, want_last zero, for a caller that creates,
removes or renames. The rule is ParentOf, the reference kernel's
filename_parentat: the directory is what the components before the
last name by Resolve with every link among them followed and the
arrival a directory; the last component is not looked up and not
followed (it need not exist; a link there stays a link, with or
without slashes after it; "." and ".." there are names handed out
like any other); a last name over NAME_MAX is ENAMETOOLONG in a
directory; a path with no component answers where it starts and a
name of length 0. Measured on the reference kernel (test/parent: 40
paths under mkdir, unlink, rmdir, open with O_CREAT and with O_EXCL,
and rename from and to; PLAN.md has the table): every answer is the
rule's parent with the call's own decision on the name. Guarantees:
parent_names, under Boot, the walk as a function of the texts (walkZ
with par: walkL but that with no frame open a component that is its
text's last is not stepped) answers ParentOf; parent_tail, the text
it hands out is the path's from its last component on (lastTail);
parent_arrives (ParentArrives: walk_arrives_mounts's form), of
files/walk.lean's program beside an environment that mounts and
unmounts, in every world that satisfies Boot and agrees with the
table at each of the walk's readings, whenever a CPU's walk with
want_last zero has ended: r is the error, or r is 0, w is the
directory, the word nmout points at (the C's *name) is an address at
which lastTail's text stands, NUL-terminated, in the memory no CPU
writes, and the word nlout points at (*namelen) is the last
component's length; parent_arrives_tab (ParentArrivesTab), the same
over a table that does not change, in walk_arrives_tab's form. So
the caller reads the name's bytes at *name, and the byte after them
is '/' exactly when the path ended in slashes after its last
component. Relies on: walk_arrives_mounts's hypotheses with want_last
zero; nmout not NULL (vnode.c stores through it unasked where the
path has a component); no other CPU's nmout or nlout is this one's
(locals of the caller: a fact of the stack, as ws is). How: one
invariant for both walks (walk_j.lean's Kc.par; walk_own.lean's 290
steps as they were, generated again and none changed; walk_env.lean's
and walk_inst.lean's layers taking either walk: inv_envZ,
sees_mounts), and beside it the two words (parent_inv.lean's CInv):
in path_component they are its run's (the function's footprint
counts them as written and never read, so the old invariant said
nothing of them), at its return compSpec says what was stored, and
on the only way from there to the walk's success no instruction
writes either (the program's control flow by a decided table).
Trusted: as the walk's, above; and that vfs_lookup_parent passes its
caller's name and namelen and false for want_last and follow (vfs.c,
hand-written: six lines). Not proved: that the directory handed out
is still the name's parent when the caller acts (the walk returns
holding a reference and no lock: the caller's to close, under the
directory's lock, by looking the name up again); the reference the
walk holds on the directory (vnode_count is of vnode.lean's program,
which does not read want_last: its theorem is of both walks' counts,
this theorem of where the walk stands, and they are not joined); that
the walk ends; x86-TSO (the two stores through nmout and nlout are
plain stores to the caller's own words, read by nobody else).

Memory ordering. The descriptor tables:
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
files/fdg_tso.lean (fdg_tso, c_open_file_count, open_file_count_tso,
c_table_count, table_count_tso, storage_pending_tso,
table_pending_tso, count_pending_tso, access_out_tso, and
fdg_thm.lean's size_read_tso and size_unpending_tso), as the end of
"A descriptor table that grows on demand" says.
Relies on, of fd_alloc.c: fdtable_free drains
the caller's store buffer before the table's storage can be handed
out again (its first act is kva_unmap_run, which takes kva_lock
before a page leaves the table), which the model states as the
free being an exchange. The contexts likewise
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
(files/fscontext_tso.lean: fscontext_tso, vnode_count_tso and the
rest), with one difference: fscontext_new's stores of the root, the
current directory and the umask are followed by no draining
instruction inside the function, so they can be pending after it
returns; a pending store is to a context its CPU has a stake in or
shares alone (pending_tso), and no other CPU holds a share of a
context shared alone or can take it from the box (sole_alone_tso).
At fscontext_umask no other CPU has a store buffered to that word.
The exchange drains the caller's buffer and returns the old value
from the drained view (umask_tso).
Relies on the same of fscontext_alloc.c's fscontext_free.
vnode.c has no plain store: the counts move by increments and
compare-and-swaps, a file's vnode word and a mount's two by
exchanges, so every state its program reaches under TSO is one it
reaches under SC with the store buffers empty (files/vnode_inv.lean,
prog_storeFree and vnode_tso) and the theorems above hold as stated
(vnode_count_tso and the rest). Relies on, of vfs.c: file_new's last
store, the count's, is an exchange, so a new file's words are in
memory before its first use.

Descriptors. A slot holds at most one file; fd_install takes the
lowest slot at or above the minimum asked that is empty and not
reserved; fd_reserve marks such a slot and installs nothing,
fd_commit clears the mark and then stores the file, so a marked
slot is empty at every instruction, and fd_unreserve clears the
mark; close empties the
slot before dropping the reference; dup2 takes the new reference
before dropping the old slot's, so the file is never freed between,
and refuses a new slot that is reserved (EBUSY);
exec closes exactly the slots marked close-on-exec, one per section
of the lock with each file put after the release (Linux's
do_close_on_exec drops its lock between closes the same way); every
other operation is one section of the table's lock, under which
nothing blocks and no other lock of this layer is taken. The
reference moves are proved with the counts (files/fdg_thm.lean); the
slot chosen and the flags are the text's.

Positions. A positioned file's read, write, readdir and lseek each
run under its position lock, whole, so two threads sharing a file
see each other's calls as atomic on the position, as on Linux; a
stream file (a device, a pipe) has no position and takes no lock.

Readiness. poll, ppoll, select and pselect6 (calls.c, trusted; the
dispatcher's copies deliver select's and pselect6's arguments and
collect their answers, and poll's scan reads its pollfds from the
caller's memory, files/pollscan.lean) ask each file named for what
is ready now through its poll operation, between a get and a put of
its reference, and with nothing ready sleep on the poll wait queue
under a sequence read before the scan, so an event during the scan
is not lost
(scheduler/pollwait.h). A descriptor named may be any the table
holds, below FD_MAX. select reads and writes the first min(nfds,
size) bits of each set, in whole words, size the table's as fd_size
reads it under the table's lock once a call (FD_SMALL, or FD_MAX
once grown: files/fdg_thm.lean, size_read), as the reference kernel
cuts nfds to its table's max_fds: a bit from there up is neither
examined nor written, and a bit below it for a descriptor not open
is EBADF. (The reference kernel's table grows by powers of two, this
one once to FD_MAX: a bit from 128 up for a descriptor not open, in
a table grown here and not that far there, is EBADF here and ignored
there; PLAN.md, c26c.) poll and ppoll take at most POLL_MAX_FDS
pollfds, which is FD_MAX, the table's size and RLIMIT_NOFILE (1024),
more being EINVAL, as the reference kernel answers (PLAN.md, c24;
until then 64, the scratch area's 512 bytes). The pollfds stay in
the caller's memory for the call: each scan copies each one into the
scratch area, has poll_one examine it and copies its revents back,
so nothing is allocated for them and nothing is freed on any path.
The scan's pass is one pollfd and holds no lock across pollfds:
poll_one takes and puts its descriptor and asks the file's poll
operation, each a section of its own, so no lock section and no
wait grows with nfds; a scan's length does, at most nfds passes
(passes_bounded). Trusted, read: poll_one reads the pollfd the copy
in left in the scratch area, touches only that area, the table (a
get and a put) and the file's poll operation, writes the revents to
the area's first POLLFD_REVENTS_LEN bytes and answers 1 exactly when
they are not zero; sys_poll, sys_ppoll and poll_core hand the
dispatcher's p and nfds to every scan unchanged and return a scan's
EFAULT at once. Beyond the scan none of this is proved; the bodies
are read.

Lock order (concurrency/LOCKORDER): fd (a table), fs (a context) and
file (a position) are adaptive classes in the files layer, never
nested with each other, taken under proc (a signal's sender never
takes them) and above vm (exec maps frames with none of them held;
a positioned read takes the file's lock, then the filesystem's
operation may take frame to allocate). The pager enters files from
proc with space released. VM never calls files under space.

File paging (PEB-1207). The canonical object owns an odd ID, data slots,
epoch, gate and reverse lists. Tmpfs read and write use the same frames
as page_get. A hit takes a transient share under tmpnode. A shared hole
requires a charged slot even on read. A private hole may use a zero
snapshot. Writable exposure updates modification times. Unsynchronized
concurrent stores can give mixed snapshots.

Initramfs hard links share one permanent cache. A clean fill copies
immutable archive bytes under its object lock and pads the last page.
FUSE regular files have one cache per node ID. A buffered read,
private or shared fault and executable fault use the same canonical
slots. The retained file supplies the handle on a miss. The
caller snapshots the epoch under page_lock, drops the lock and
fills a fresh frame. The emitted cache_publish decision requires
the saved epoch and an open gate. A second lookup takes a share of
the winner if two fills raced. A losing frame is dropped. Each slot
owns one share until removal. A fill zeros bytes past EOF.

FUSE shared writeback (PEB-1257). Under page_lock, ff_expose sets
the slot dirty, counts it once and pins a writable file for the
node. Every writable shared PTE implies a dirty slot. A store
through a PTE inherited at fork needs no further accounting.
The pin survives descriptor close and supplies the daemon handle
until the last dirty slot clears or the final unmap fails.

The writing mark serializes WRITE, explicit resize and sync per
node. It leaves reads and faults free to run. Under page_lock
writeback links all dirty slots in range into a private batch.
Reopen and trim skip dirty and sending slots. Size refresh skips
a busy writer. Each slot stays resident through its reply. For
each one, close the gate, revoke matching aliases and wait for
shootdown before clearing dirty and setting sending. Reopen the
gate before IPC. Another store now needs a fresh writable PTE
and sets dirty again. The reply clears sending only. A short or
failed transfer sets dirty and reports an error. A later writable
sync can retry while mappings remain. A hard drain error with
no live or pending mapping clears unwriteable slots and drops
the pin. EINTR, including FUSE_EXIT_WRITEBACK_TICKS expiry,
leaves dirty slots and their writer pinned for fusewb.

Only the writing owner enqueues. The worker takes writing before
clearing wb_queued, so a later handoff takes a fresh reference.
A concurrent unmap sets drain for that owner. Redirty during a
successful worker pass queues another pass at the tail.
Each mount counts queued and active work through file and vnode
release. ff_busy also checks the count after checking references,
covering the gap between vnode_put and the final decrement.

WRITE_CACHE uses the absolute page offset and at most the bytes
before EOF, split at max_write. The connection pins the payload
as for gathered writes. Concurrent stores can give a mixed copy
but remain dirty for another pass. Sync sends FSYNC only after
successful writeback. A retiring mapping hands a drain to an
active writer or reverse walk to avoid waiting on itself. The
last file put runs outside page_lock. The mount's existing busy
check excludes DESTROY while a mapping or writer holds the node.

A buffered read, including an exec header or interpreter name,
holds no fork reservation. The busy mark replaces the position
lock during the read. An explicit offset needs neither. On local
allocation failure the reader releases page_lock before calling
frame_reclaim. The open file pins the node. The scanner takes
only that node and only if its FIFO backlink is present under
frame_lock. This keeps the stream from evicting the daemon's code.
Progress restarts the lookup. Otherwise a direct READ supplies
just the requested bytes up to the page boundary and EOF. The
same epoch check protects the reply, errors included. Only bytes
accepted count toward the position. Daemon errors propagate.

A handle records local cache pressure under page_lock. Its last
close tries to discard the remaining clean slots so a large read
does not leave subsequent programs competing with a closed file.
This uses the invalidation gate and epoch. It skips an empty,
mapped or busy node, including a node with fork builders, without
waiting for the gate. The node table can outlive the last close.

The object gate excludes new fork builders before a change. It
never covers a fill request. Each acknowledged WRITE invalidates
overlapping clean slots, including on direct handles. For a dirty
slot, revoke aliases and merge only the acknowledged bytes.
Default OPEN and size changes discard clean slots. Shrink drops
whole dirty slots beyond EOF and clears the partial page tail.
Growth clears old tail bytes before exposing them to the file.
A mount clock sampled before
LOOKUP or GETATTR excludes size replies older than a local change.
A sweep matches canonical frames by identity, keeping detached
private copies. Shrink also removes whole pages past EOF, including
private copies. A discarded partial page refills with zero padding.
Even an empty cache advances its epoch to reject outstanding fills.

The emitted page_cache decisions and
tmpfs_pages index proofs cover slot selection and accounting. The frame
reference protocol and reverse sweep supply separate lifetime
guarantees.

Clean eviction (PEB-1208). Every resident canonical archive slot is
queued once under frame_lock or owned by a single scanner. Only that
scanner may unlink the slot. Hash backlinks change under page_lock.
The scanner skips fork reservations and busy objects, takes vnode and
frame references, closes both gates and advances the epoch before
releasing page_lock. cache_sweep with shrink false revokes only matching
frames. Under page_lock the scanner checks slot identity, immutable
provenance and the count, loading dropped before shared. An extra pin
leaves the slot resident and requeued. Both outcomes reopen the gates
and wake waiters. The cache reference survives until after unlink.
files/reclaim.lean proves the decisions, scan budget and exclusion of
other references using the share ledger. Reverse visits and waits are
separate from the bound on candidates.

FUSE queues nodes with resident pages. A ticket selects at most
one clean, idle head from a node's 32 buckets. Both isolate and
recheck exclude dirty and sending slots under page_lock.
The scanner owns the dequeued
node storage until requeue or disposal. It takes no reference that
could keep the mount busy. Last vnode release unlinks the node or
marks it retired under frame_lock. A scanner seeing retirement
frees the remaining slots and node without touching the mount or
parent. The same isolate, recheck and drop decisions protect the
slot while the reverse walk runs without page_lock. Global scans
alternate queue priority within one scan budget. The same budget
bounds a buffered reader's scan of its own node.

Before a positioned transfer, tmpfs explicit offset or pipe bracket,
prepare the checked range unlocked. A bad suffix can precede EOF or a
short result. The scoped copy_attempt selects space-only retry and
records the missed range. Ordinary streams have no such scope. A new
attempt requires a copy miss and zero progress including earlier
vectors. Release staging, leave pipe peeks unconsumed, restore the
directory cookie and roll back the unkept read position before
unlocking. FUSE saves the cookie after waiting for its busy mark. Retry
at most UACCESS_PREFAULT_RETRIES times, with the file pinned,
reacquiring the current position. The last pipe write fault takes its
normal path. The emitted file_retry guard checks budget, progress and
miss. The bracket and rollback are trusted.


fs_ops
------

User mounts (PEB-1245). The list of types is fixed after boot.
fs_find_user considers only types with a user_mount hook, so
initramfs remains boot-only. Names match exactly. A type with
subtype set (fuse) also accepts a dot and a nonempty suffix.
A missing or empty type or an empty suffix gives EINVAL. An
unknown type gives ENODEV.

sys_mount resolves the type and saves the data before the walk
can reuse the thread buffers. The walk's error comes first.
MS_REMOUNT uses only the rooted mount's remount hook (EINVAL
without one). Otherwise refused flags precede type errors, then
no_cover on the target directory's filesystem gives EBUSY. Proc
sets it because its generated directories lack stable vnodes.
The selected user_mount hook validates the options and calls
vfs_mount. Both hooks borrow the saved string and the caller
holds the target vnode until the hook returns.

sys_umount2 holds the root across expire and force_unmount.
For types with expire, MNT_EXPIRE excludes force and detach.
An expire error drops the walk's reference and ends the call.
MNT_FORCE calls force_unmount where present (FUSE aborts its
connection even if removal then fails). Otherwise absent hooks
have no effect. vfs_umount consumes the reference and checks
busy under the mount lock as usual.

The contract. `mount(m, source, len, &root)` builds the filesystem
over the source given and returns its root vnode with one reference,
which becomes the mount's, or an error and no reference; it runs at
boot or before publication without the mount lock and may allocate.
For a covering mount the caller holds the target vnode throughout.
The core publishes the mount only after success (mount_make at
boot, mount_add for a covering mount). vnode_prims.h's mount_fs
panics on a success with no root.
`statfs(v, st)` (u1e2) answers statfs(2) and fstatfs(2) of a vnode
of the filesystem that the caller holds, so the mount and its
instance stay for the call: it fills what it knows of a struct
statfs vfs_statfs zeroed, may block, holds no lock of this layer
across a wait, and touches no count; vfs_statfs then sets frsize to
bsize where it is 0 and adds ST_VALID. NULL is ENOSYS.

Implementations:

  initramfs (initramfs.c): the newc cpio archive at `source`, parsed
    once into a tree of nodes; the archive's bytes are read in place
    and never copied, so the tree lives as long as the kernel and
    `release` does nothing. statfs is ramfs's answer (RAMFS_MAGIC,
    a page, NAME_MAX, no counts; fsid the mount's st_dev).
  proc (procfs.c, trusted) takes the translated flags for a
    directory target and ignores the data string. See "The /proc
    filesystem".
  tmpfs (tmpfs.c, trusted; mountcall.c's mount(2) and start.c's
    mount of /tmp its callers; PLAN.md, w2b to w2g): `source` is a
    struct tmpfs_args, made by tmpfs_args_of from a data string
    (tmpfs_opts.c, emitted and proved: "The tmpfs's mount options"
    above): the limit in pages and the node limit (0 none each), the
    root's mode, owner and group, statfs's flags. The root is node
    1, its own parent, charged as a node. busy is two loads under
    the name lock (tmpfs_held_busy, emitted; "A tmpfs's busy answer
    is a count" above): the mount's count of the nodes in use is 1,
    the root's, and the root vnode's count is 2, the record's and
    the unmounter's; a walk inside holds a vnode and is counted, and
    a vnode's count leaves zero only inside that lock. unmount frees
    every record, frame and node by the same walk, and panics where
    a node or a page is left counted. statfs: TMPFS_MAGIC, the
    limits and what is not charged (0s for none), NAME_MAX, the
    flags.
    tmpfs_mksock uses tmpfs_make with exclusive insertion and
    S_IFSOCK. The ordinary directory record owns the name and
    supplies DT_SOCK. The public vnode handed out to bind counts
    against unmount even if rename or unlink removes the entry.
    Its last put releases that hold. file_for_vnode returns ENXIO
    for ordinary opens and still admits O_PATH.
  fuse (fuse_mount.c, trusted; mountcall.c's mount(2) its one
    caller; PLAN.md, u1d, u1e): `source` is a struct
    fuse_mount_args, a /dev/fuse connection (fuse.h) and the options
    mount's data string gave (fuse_opts.c, emitted from
    fuse_opts.lean, its proof fuse_opts_run.lean: it reads no byte
    at or past the length it is given and ends within (len + 2) *
    optsW + optsC instructions). The instance is its root (node 1, a
    directory, rootmode's permission bits), a node table for every
    other vnode (fuse_node.c, below) and one reference to the
    connection, taken at the mount and put at the unmount. Before
    publication, mount sets rdonly from ST_RDONLY. The VFS refuses
    changes on such a mount with EROFS. The mount does not wait
    for the daemon, which is its caller. INIT (7.31,
    max_readahead one page, no flag) is sent by a kernel thread the
    mount starts, and every other request waits for its answer
    (fusefs_ready: killable). An answer that fuse_reply_init refuses
    (not 64 bytes of major 7, minor 23 or more), or an error, ends
    the connection, and every operation is ECONNREFUSED from then;
    a connection that ends before any answer is ENOTCONN. busy is
    exact against the node table, under its lock (fusefs_held): the
    root's count is 3 (the filesystem's, the mount's, the
    unmounter's) plus one per child in the table. Each table vnode
    has one reference from the table plus one per child. These
    counts match exactly when nothing else holds a vnode of the
    mount. A child here is a vnode whose parent pointer names the
    node, including after a directory move. A walk already holds a
    vnode when it takes another. An answer of 0 marks the
    instance for DESTROY (busy is asked only by mount_remove, whose
    0 is final). statfs is STATFS of the vnode's node (fusefs_statfs,
    fuse_vnops.c): the reply read by fuse_reply_statfs (fuse_reply.c,
    emitted: 80 bytes or refused, EIO), f_type FUSE_SUPER_MAGIC, the
    flags mount(2) gave. unmount sends DESTROY when INIT was taken
    and busy marked it (u1e2; the reference kernel sends it for
    fuseblk only) and waits for it as for any request, holding no
    lock with the mount unpublished: until an answer (any, ignored),
    the connection's end or the unmounter's death; then it aborts
    the connection (no FORGET is sent, as the reference kernel sends
    none for a fuse mount), waits for the INIT thread
    to have left the instance, takes every vnode out of the table
    and puts it (fnode_evict: leaves first, a child holding its
    parent), and panics if one is left or the root's count is not
    then 1.


vnode_ops
---------

The contract. The core calls an operation holding a reference to
every vnode it passes and no lock of this layer (proved of lookup,
the one operation the emitted core calls: lookup_holds; the others
are called from vfs.c and calls.c, trusted, on a vnode an open file
or the caller holds); the operation may
block and may take locks below the files layer, never above; it
touches no user memory. `lookup(dir, name, len, &out)` returns the
child with a reference the caller owns, ERR(ENOENT) if none, and
answers ".." itself (the parent, or the root for the root); the core
puts its reference to `dir` after the call returns, whatever the
answer, and owns the child's from then (vnode.c, vfs_walk_step).
`getattr(v, st)` completes a struct stat the core has filled from the
vnode's fields. `read(v, off, buf, n)` fills at most n bytes of the
kernel buffer from offset off and returns the count, 0 at the end
(the core panics on more than n). `readdir(dir, &pos, out)` reports
the entry at position pos ("." and ".." first) and advances pos:
1 for an entry, 0 at the end. `readlink(v, buf, n)` of a symbolic
link copies at most n bytes of its target into the kernel buffer,
no NUL, and returns the count (calls.c's vn_readlink panics on more
than its n).
The operations that change a filesystem are designed once, for the
tmpfs and for FUSE (doc/tmpfs-survey.md, section 3; files/vfs.h has
each one's contract): create, mkdir, unlink, rmdir, rename, link,
symlink, write, setattr, open, fsync, and fs_ops's statfs. A name
handed to one is 1 to NAME_MAX bytes with no slash, neither "." nor
"..", in kernel memory the caller keeps; a directory handed to one
is a directory. `create(dir, name, len, mode, excl, &out)` makes the
regular file where no name is there and finds the node where one is
(ERR(EEXIST) under excl), the search and the making one step against
every other operation on the directory. `unlink(dir, name, len)`
takes a non-directory's name out; the node lives while a reference
does. `write(v, off, buf, n, append, &newoff)` takes at most n bytes
at off, or at the end under append, and answers the count and the
offset after it. `open(v, flags)` is asked at every open of a
regular file once the open file is made, and empties the file for
O_TRUNC. `lock(v)` and `unlock(v)` are a regular file's data lock,
which the core holds across one whole read, write or lseek of an
open file, under its position lock; read and write are called with
it held. A filesystem with none of these operations and no write
through reg_fops is read-only, and the
core answers for it: EROFS for a create, an unlink, a writing open
and a truncating one, a link and a symlink (after the new name's
EEXIST and ENOENT, as Linux's filename_create orders them). So does
a read-only mount whatever its filesystem fills (vfs.h's
vnode_rdonly, the mount's rdonly word), and then the operation is
not called ("A read-only tmpfs", below).
`link(v, dir, name, len)` names v in dir once more (the core has
refused a directory and two mounts); `symlink(dir, name, len, text,
tlen, &out)` makes a link whose text is written before its name.
`release(v)` runs when the last reference is dropped: called by the
vnode_put that took the count from one to zero, when nothing names
the vnode and no CPU holds it (freed_unnamed). What a filesystem
does at zero is its own: one whose lookup can hand out a vnode whose
count has reached zero must itself keep that from racing the
release. A NULL
operation is the core's default: ENOENT for lookup on a vnode with
none (ENOTDIR for a non-directory), EINVAL for read, ENOTDIR for
readdir, EINVAL for readlink.
`reg_fops`, `dir_fops`: the file_ops of an open of a regular file
and of a directory of this filesystem, in place of the core's two
(which forward to `read` and `readdir` above); for a filesystem
whose open and close are operations of its own. NULL: the core's.
`nodev`: a character device node of this filesystem is not opened as
a device (EACCES, as Linux's on a mount with MS_NODEV).

Implementations:

  initramfs: lookup (by name in the node's child list; no lock, the
    tree never changes), read (a memcpy from the archive), readdir
    (by index), readlink (a memcpy of the link's text, at most n
    bytes), release (a no-op); no getattr (the fields suffice).
    A link entry's data is its target: mount copies it into a
    kmalloc'd NUL-terminated text the node keeps for the kernel's
    life (link_set: the link word and the size, written before the
    tree is handed over; EINVAL for an empty target or one over
    PATH_MAX_KERNEL - 1 bytes, which tools/mkinitrd.py refuses).
    The walk follows links (PLAN.md, F4d), the last one as each
    call asks (F4f).
    Every node is made with one reference, the filesystem's own,
    never dropped (node_new), so no count of its reaches zero and
    lookup's vnode_get is of a vnode not released; the root's is the
    one mount hands over. lookup's two returns each hand out one
    reference (the parent's or the root's own for "..", the child's)
    and its error none; mount's failures return before the root is
    handed over. Read, not proved. None of the operations that
    change a filesystem: read-only, EROFS by the core's default.
  fuse (fuse_vnops.c, trusted; PLAN.md, u1e; doc/fuse-survey.md):
    fuse_request sends requests with no lock held. The caller
    sleeps until the answer, the connection's end or its own
    death. fuse_reply.c reads the reply (below). Lookup is
    LOOKUP, getattr GETATTR (the whole struct stat from the reply;
    an answer of another file type than the vnode's is EIO), and the
    daemon's timeouts are not read. setattr sends an 88-byte SETATTR
    with no handle. The mask uses KATTR_* numbers. Each NOW sets the
    corresponding time bit too, both from one CLOCK_REALTIME sample.
    A change of mode includes the vnode's type. For KILL_SUIDGID a
    GETATTR supplies the mode to clear set-id bits from, since INIT
    negotiated no privilege handling. The two requests can interleave
    with other changes. Both use fuse_reply_attr (104 bytes) and
    check the file type before using the answer. Regular file size
    tracks GETATTR and size changes. A link keeps its stored length.
    The regular file's vnode open sends SETATTR size zero for O_TRUNC
    before file_ops.open. MS_RDONLY sets mount.rdonly at mount time
    so the core refuses both changes before any SETATTR.
    Lookup answers "." and ".." locally. The root is its own
    parent. Each other vnode takes a parent reference before
    publication. Lookup of ".." takes its own reference under the
    node table lock. Other names go to the daemon. Node id 0 is
    ENOENT, the root's id EIO; the vnode is the node table's
    (fnode_get: one vnode a node id, its count the entry replies
    taken). A table with FUSE_NODES_MAX vnodes held is ENFILE, after
    one eviction is tried (fnode_evict, then FORGET with the count
    owed and the vnode's put, whose release frees it and puts its
    parent). A lookup the daemon counted and no vnode came of (no
    memory, a full table, a link unread) is given back by FORGET(1).
    create uses MKNOD for a regular file, with OPEN later by the
    file layer. Without O_EXCL it tries lookup first and again once
    if MKNOD answers EEXIST. The daemon arbitrates competing creates.
    mksock and mkfifo send MKNOD with S_IFSOCK and S_IFIFO.
    The binding or open pipe end pins the vnode by node id across
    rename and unlink. This excludes eviction and normal unmount
    until release. Neither kind needs a daemon OPEN or RELEASE.
    MKNOD and MKDIR take modes masked by the VFS. SYMLINK sends the
    name and target with both NULs within FUSE_ARG_MAX. LINK sends
    the old node id and returns the temporary vnode reference by put.
    All four use fuse_reply_entry and require a positive entry of
    the requested type (the old vnode's for LINK). A refused full
    entry with a non-root, nonzero node id owes FORGET(1).
    Failure to take the entry is EIO.
    UNLINK and RMDIR accept only an empty success reply and leave
    the node table and open references intact (user/t_fusedir.c).
    Rename holds the source and any target through the request.
    RENAME and RENAME2 send the destination directory id and two
    NUL-terminated names, with flags and zero padding after the id
    for RENAME2. Even two NAME_MAX names fit FUSE_ARG_MAX. The
    daemon must check replacement and directory emptiness in the
    move itself, since the preceding lookups can race. A successful
    reply is empty. Open handles keep their vnodes.
    For a directory move the destination's chain must exclude the
    source. Check under the table lock before sending and again
    before changing the parent, at most FUSE_NODES_MAX nodes plus
    the root each time. This keeps even a lying daemon from making
    a reference cycle. Take the new reference under the lock and
    put the old one after unlocking. No lock spans a request.
    A symbolic link's target is asked once, by READLINK when its
    vnode is made, since the walk reads vnode.link with no lock: at
    most PATH_MAX_KERNEL - 1 bytes (more is EIO), ended at its first
    NUL, and an empty one is ENOENT for the link itself. For
    vfs_path_of, vnode readdir opens a private directory handle,
    takes the first packed record and closes the handle each step.
    Its cookie must advance. Open files use reg_fops and dir_fops
    (file_ops, below). Vnode read is NULL. nodev is set. Exec keeps
    the file for header reads and demand faults. Release retires
    the vnode and puts its parent. The root never needs release.
  tmpfs (files/tmpfs.c over tmpfs_dir.c and tmpfs_pages.c; "The
    tmpfs", above): lookup (the name lock's section; "." and ".."
    the directory itself, the mount having one), getattr (the size
    under the node's lock), read and write (a file's index, with
    the node's lock held by the core), readdir (by cookie), create
    and unlink (each one section), open (O_TRUNC), lock and unlock
    (the node's lock), release (the index's frames, a link's text
    and the record freed), setattr, fsync, mkdir and rmdir (w2c,
    w2d), link, symlink and readlink (w2f: "Links", above),
    rename (w2e). A node is made with one reference, its
    maker's; a name is one more; the root's is the mount's until
    the unmount, which busy guards (w2g).


file_ops
--------

The contract. The core calls an operation holding a reference to the
file and, for a positioned file, its position lock; the operation
may block (a terminal, a pipe) and holds no lock of this layer while
it does. FUSE clone copies its fd from user memory through
copy_in_scratch. `open(f)` runs after the object
is made with the vnode's reference taken and stored (by position in
file_open_vnode's emitted text; a refusal puts the file, whose
teardown drops that reference) and may refuse, or replace
f->ops by the minor's (a device). `read(f, buf, n)` fills at most n
bytes of the kernel buffer and returns the count, 0 at the end;
`write(f, buf, n)` takes at most n bytes and returns the count
accepted; `readdir(f, buf, n)` packs whole linux_dirent64 records
from the file's position and returns the bytes packed, 0 at the end,
EINVAL if the first does not fit; `lseek(f, off, whence)` moves the
position and returns it; `ioctl` acts on the file; `release(f)` runs
when the last reference is dropped. The core panics when a count
exceeds n. A NULL operation is EBADF for read and write, ENOTDIR for
readdir, ESPIPE for lseek, ENOTTY for ioctl. A file read by pieces of
its own (a pipe's read end) has `peek(f, buf, off, k, want, first,
&end)`, at most k bytes of the current piece, off into it, with want
still wanted, taking nothing and waiting only when `first`, and
`commit(f, m)`, which takes the m bytes just copied out; NULL, every
piece is one read. `call_begin(f)` and `call_end(f)` bracket a whole
read or write call (a pipe's call mutex); `write_fault(f, n)` answers
a write whose copy in faulted with n bytes of the call left; NULL,
nothing and EFAULT.

Implementations:

  regular file (vfs.c, regfile_ops): read through the vnode's read
    at the position, advancing it; write through the vnode's write
    at the position, or at the end for an O_APPEND file, the
    position following the bytes taken (EBADF where the filesystem
    has none: the open refused the mode, EROFS); lseek with
    SEEK_SET, SEEK_CUR and SEEK_END against the size, EINVAL on a
    negative result. Under the position lock the core holds the
    vnode's data lock where its filesystem has one (the tmpfs's).
    The three bodies are exported (vfs_regfile_read,
    vfs_regfile_write, vfs_regfile_lseek, files/vfs.h) for a
    filesystem that fills reg_fops to add a release of its own (the
    tmpfs's, "A tmpfs's remount", above), which is those three and
    the release. All regular file tables, including FUSE's, use
    file_pos_word for read and write. During calls.c's pio it selects
    the calling thread's pio_off. No position lock or busy mark is
    needed for that word. A write open requires a writable mount and
    a write operation on the vnode or its reg_fops.
  directory (vfs.c, dir_ops): read EISDIR; readdir packing the
    vnode's entries; lseek SEEK_SET and SEEK_CUR on the entry index.
    tmpfs_dir_ops has the same contract and checks atime once per
    getdents chunk. Like dir_readdir, tmpfs_getdents starts done at
    zero and adds only the length returned by dirent_pack.
  O_PATH (vfs.c, path_ops): nothing; a handle on the vnode for
    fstat, dup and the at-calls.
  /dev/null and /dev/zero (memdev.c over mem.c, major 1): read 0,
    or n zeros (mem.lean, zero_in_bounds: the store stays inside the
    buffer; the count is n by the text); write n; lseek 0. Opened
    by minor, ENXIO for another: its open reads the minor through
    the file's vnode word, which file_open_vnode has set, replaces
    f->ops, and touches no count (read). /dev/null's ioctl answers
    this kernel's MEM_GETFRAMES (files/mem.h), the frames free and
    held by each owner, and beside it MEM_GETTOUCH's and
    MEM_GETSCHED's counts, each read with no lock and no word written
    (arch/x86_64/INVARIANTS.md, "files/memdev.c"), and ENOTTY to any
    other request; /dev/zero has none.
  /dev/random and /dev/urandom (major 1, minors 8 and 9) share
    that open, write and seek. Each read fills the kernel chunk
    with random_bytes before any user copy. FILE_STREAM skips the
    position lock. No lock is held on entry to the generator.
    Both reject device ioctls with EINVAL. Only /dev/random has a
    poll method, always POLLIN after boot seeding. /dev/urandom
    gets the default POLLIN | POLLOUT and epoll_ctl gives EPERM.
  devpts (devpts.c) builds a root and ephemeral character vnodes.
    Each child pins the root until release. Lookup and readdir
    sample the published generation atomically, including under
    the directory position lock. Slave open checks the generation
    under proc_lock so stale vnodes cannot reopen recycled slots.
    Major 136 selects the slave. Major 5 minor 2 opens a locked
    master. Minor 0 takes a reference to the controlling terminal
    under proc_lock. Each successful PTY open binds one endpoint
    until the last file put, including descriptor install failure.
  console (consdev.c, major 5 minor 1 or minor 0 for a process
    controlled by the console): the console's
    terminal (devices/tty/tty.c): read through the line discipline,
    blocking interruptibly on the sleep queue (the fourth client,
    the pipe's shape); write to the console multiplexer; ioctl on
    the termios, the window size and the foreground group over the
    scratch area, tty_ioctl_len bytes.
  pipe (pipe.c, emitted from pipe2.lean; pipe_alloc.c, trusted, makes
    and frees it and holds two tables, the read end's and the write
    end's, that call the emitted operations): a ring of PIPE_SIZE
    bytes in a frame and at most PIPE_RECS (16) records of them, the
    reference kernel's page buffers (a record's length, the bytes it
    holds, and its fill, all ever written to its page; the oldest
    record's slot and the count), under the pipe's lock (class pipe);
    a second adaptive lock, the call mutex (class file), that a call
    of either end's file holds from its start to its end (files/
    vfs.c's bracket) and gives up while it waits, as the reference
    kernel's pipe mutex; counts of open ends; and two wait channels
    on the sleep queue with a sequence word each, in the shape of
    proc's wait channel (counted up under the sleep queue's lock by
    the waker, read under the pipe lock by the waiter, compared under
    the sleep queue's lock), so no wake between a test and a sleep is
    lost. The read end's file is read by peek and commit (rw.lean's
    loop): pipe_peek copies at most k bytes of the current piece, the
    rest of the oldest record or of the bytes the call still wants,
    into the caller's chunk and takes nothing; with no record it
    answers 0 with no write end open or past the call's first byte,
    EAGAIN non-blocking, else sleeps interruptibly; pipe_commit takes
    the piece just copied out, the ring's bytes and the record's, and
    the record once empty, and wakes the writers. pipe_read, for the
    AF_UNIX streams (unix_glue.c, a kernel buffer, no call mutex),
    takes whole pieces until n bytes or no record. pipe_write takes
    all n bytes, sleeping for room and a slot: a write of fewer than
    PIPE_BUF merges into the newest record when its page has room,
    else takes a record; a write of at most PIPE_BUF waits for room
    for all of it and goes in whole; EPIPE and SIGPIPE to the
    caller's group with no read end open (inside the call mutex the
    signal is owed to the call's end, pipe_prims.h). pipe_write_fault
    answers a write whose copy in faulted as the reference kernel's:
    EPIPE with no read end, EFAULT where the bytes would have merged,
    else, once a slot is free (EAGAIN, or a wait), an empty record
    and EFAULT. A read end polls readable with a record held, an
    empty one too; a write end writable with room and a free slot.
    Every end's release wakes the other side, and the second end's
    frees the pipe. No lock of the layer is held across the sleep or
    the wake. An end is a reference to the pipe: a closer counts its
    end down under the pipe's lock, releases the lock, wakes the
    other side, and only then counts `closed`, the ends gone, up by
    an atomic add outside the lock; the closer that finds it 1
    frees. So no thread is inside a call of either lock, or on its
    way to a word of the pipe, when the memory goes (pipe2_safe.lean,
    `lock_outlives`, `free_alone`; concurrency/INVARIANTS.md, "A lock
    outlives its calls"). Two earlier shapes did not have this:
    before 2026-11-12 two closers on two CPUs could free the pipe
    under the first's wake, and until 2026-11-17 (PLAN.md, p4) the
    free was decided under the pipe's own lock, so the last closer
    could free it while the other was still inside its release of
    that lock. A pipe has two ends, one of each kind, each released
    once (pipe_alloc.c makes them as two open files), which "the
    second" relies on. The pipe is the sleep queue's third client
    (decision 12) and shares its no-lost-wakeup obligation.
    In pipe2_sleepq.lean [pipe.g5], the two orders under the
    channel's sleep queue lock give `no_lost_wakeup`. If the wake
    comes first, the compiled kernel word check returns SLEEPQ_AGAIN
    before enqueue (`wait_code`, `stale_wait`). A wait blocks only
    on the saved word with no mark or signal (`blocks_iff`). If it
    blocks first, pipe_wake increments the word and calls
    sleepq_wake_locked with the largest 64-bit count. The compiled
    scan tests both channel words (`scan_code`). On the bucket list
    the repeated dequeues reach every match in order and leave other
    channels alone (`wake_all`, `every_sleeper`, using sleepq_cap.lean).
    `blocked_due` and `paid_reaches` join the three waits to the debts
    in pipe2_wakeup.lean. This models whole queue sections and
    assumes the sequence word does not wrap during a wait.
    Its proof: pipe2.lean is the program (its first program,
    pipe.lean, and that one's proofs were deleted when it replaced
    them, PLAN.md, p3, step 2c), and of it, over the locks'
    specification, are proved: each lock's mutual exclusion
    (pipe2_lock.lean, `pipe_mutex`, `call_mutex`); that no word of a
    pipe is touched after its free, with the counts exact, the freer
    alone, and both locks outliving every call of them
    (pipe2_safe.lean, `touch_live`, `counts_exact`, `free_alone`,
    `lock_outlives`); that the records' lengths sum to len, each at
    most its fill and each fill at most a page (pipe2_ring.lean's
    `RI`), the bytes a write puts in are the history's from wtot
    (`write_bytes`), a peek's are the piece's and it takes none
    (`peek_bytes`, `peek_takes_nothing`), a commit takes from rtot
    the bytes the caller copied out since its last, in order
    (`commit_bytes`), a read whose copy faulted leaves the bytes it
    copied out since its last commit the pipe's next
    (`efault_keeps`), a socket's read takes the next bytes
    (`read_bytes`), and a write of at most PIPE_BUF goes in whole
    (`write_atomic`) (pipe2_bytes.lean); and that no sleeper's
    wakeup is lost (a reader's, a writer's, a faulted write's), each
    wake owed is paid, end of file and EPIPE come exactly when no end
    of the other kind is open, and the polls answer by records
    (pipe2_wakeup.lean, `no_lost_wakeup_reader`, `_writer`,
    `_fault`, `oweR_paid`, `oweW_paid`, `eof_exact`, `epipe_exact`,
    `read_waits_right`, `poll_read`, `poll_write`); and that a
    holder gives the pipe's lock up within PIPE_MAX = max (39 + 6 *
    PIPE_SIZE) (12 + 5 * PIPE_SIZE + 23 * PIPE_RECS) model steps of
    its own instructions, the write's copy loop and the socket read's
    loop over its records the two longest (pipe2_bound.lean,
    `section_bounded`; the lock's waiting is before the section and
    not counted; the call mutex is held across a call's copies and
    its waits release it, so it has no such bound, as an open file's
    position lock has none).
    pipe2_c.lean carries these guarantees to `progC`, the test
    with acquire and release inlined for both locks. The proof
    takes the bodies, maps and private names as parameters. For
    the kernel lock the argument to `progC` and `sim_ok` is this
    `Lock` (names from concurrency/adaptive_gate2.lean):

        { acq := gate2Acquire, rel := gate2Release,
          ma := gate2AcquireMap, mr := gate2ReleaseMap,
          ws := gate2Words, xs := gate2Locals }

    Lean checks three facts when constructing the argument. The
    bodies pass the contract's check, the map drops the lock's
    private names and the abstract test reads none of them. The
    pipe uses three private local names of the lock, m, t and more.
    `lockLocal` renames them in both bodies before the checks,
    as each C function has its own locals. The module itself
    imports neither lock leaf. pipe2_c_lend.lean makes this
    argument (`kernelLock`), so the three checks run in the
    build, and states `sim_ok` of it (`sim_ok_kernel`).
    By `test_inline`, `sim_ok` and `refines`, the calls are those
    of the test and each reachable state projects to one covered
    by the proofs above. The theorems with suffix `_c` read sites
    through the pc map. `lock_outlives_c` includes the tail after
    a release's exchange. A private step can leave a wake owed
    (`oweR_paid_c`, `oweW_paid_c` preserve it until payment).
    `section_bounded_c` counts changes of the mapped pc while
    holding the lock. PIPE_MAX excludes private steps that keep
    that pc. It gives no time bound on the lock implementation.
    Under x86-TSO, pipe2_c_tso.lean filters each store buffer
    to the kept words in FIFO order. A drain inside the lock
    can flush the abstract CPU's buffer. By `refines_tso` and
    `pipe_tso_c` the drained view projects to an SC state of
    the abstract test. This covers the pipe, with no claim of
    SC reachability for the lock's private storage.
    pipe.c is emitted from the program's eight operations
    (pipe2_gen.lean). What they call beside the locks, the
    wait, the wake, the signal and the free, is pipe_prims.h's
    and pipe_alloc.c's, trusted (arch/x86_64/INVARIANTS.md).
    For the abstract test, pipe2_tso.lean applies model/DRF.lean's
    footprint theorem (PLAN.md, the pipe's row, g3). By `pipe_tso`
    every TSO-reachable state's view is SC-reachable, so the
    theorems above hold of it. By the program's text (`tso_table`,
    its 652 instructions in one evaluation):
    - written only by read-modify-writes, which drain the buffer:
      `rseq` and `wseq`, `closed` (the maker sets its 0 by an
      exchange, pc 18; two closers count it up at once, outside the
      lock, so it cannot be a plainly stored word), the allocator's
      `plive`, the boxes, the `owner` words of both locks (`p`, and
      the call mutex `p + NP`), and the CPU's `current` and `state`.
      These are outside the footprint, so the waits' unlocked loads
      of the sequence words need nothing, and `unprot_tso` says
      memory has them as the view does;
    - stored plainly: `head`, `len`, `rhead`, `rcnt`, `readers`,
      `writers`, the ring, the records' `rlen` and `rfill`, a
      caller's `rbuf`, `ubuf` and `wbuf`, and the proof's `hist`,
      `rtot` and `wtot`.
    What `Pend` must hold, in three windows: in a section of
    a pipe's lock, that pipe's cells; always, the CPU's own three
    buffers (the file reader between its peek and its commit touches
    only its own `rbuf` and `ubuf`, and the write stores `wbuf`
    outside any lock: none needs the call mutex); and the cells of a
    pipe the CPU is alone with (`Sole`: out of every section, the
    pipe allocated and in no box, no other CPU with a stake in it),
    the maker's stores at 10 to 17, pending until its exchange of
    `closed` at 18 drains them, the footprint kept past it to the
    CPU's next read-modify-write, as a fact of the state. A record's
    slot is below PIPE_RECS at each of its fourteen accesses
    (`slot_lt`), and the buffers' indices below CHUNK, so every
    access is to a footprint of its own CPU and apart from every
    other's (`acc_site`, `acc_stake`).
  eventfd (eventfd.c, emitted from eventfd.lean; eventfd_alloc.c,
    trusted, makes it with its open file, frees it at the file's
    release, holds the table that calls the emitted operations, and
    is sys_eventfd2): a count of at most EFD_MAX (2^64 - 2) and one
    wait channel on the sleep queue with a sequence word. No lock:
    every change of the count is one compare-and-exchange of the
    count the caller loaded (a read's for zero, a write's for the
    sum), a failed exchange starts the call again, and every
    exchange that succeeded is followed by a wake, the sequence word
    counted up. A caller sleeps only after it has loaded the
    sequence word and then loaded the count a second time and found
    it still cannot go on. Proved (eventfd_inv.lean, of every state
    the program reaches; eventfd_sim.py checks the clauses on
    executions): `count_le`, a count never passes EFD_MAX;
    `count_step`, a step changes a count only as a read's exchange
    of a count not zero for zero or a write's of the count for the
    count plus its value; `read_ret`, a read returns the count it
    took; `no_lost_wakeup_reader` and `_writer`, a caller in the
    wait whose sequence word is still what it read, with a count to
    read or room for its value, has a wake on its way (some CPU is
    between its exchange and its count of the sequence word), and
    `owe_paid`, that CPU's next steps make it; `eventfd_tso`, the
    program has no plain store, so every state of an x86-TSO run is
    a state of a sequentially consistent one and the theorems hold
    of it. Relied on, not proved here: the record outlives every
    operation on it, since a caller holds a reference to the open
    file (fdg.lean) and the record is freed only by the file's
    release; sleepq_wait and eventfd_wake as the model has them
    (eventfd_prims.h), the pipe's assumption; a sequence word does
    not wrap. Readiness: poll answers from one load of the count;
    eventfd_wake notifies the poll queue after every change.
  sock (sock.c, emitted from sock.lean; sock_glue.c, trusted, has
    /dev/netsock's descriptor, the socket file's table, the
    requests and their checks, socket(2) and connect(2);
    doc/netsock.md is the wire): the kernel's sockets of the
    network daemon, with no protocol in the kernel. What an open of
    /dev/netsock (10:230, one at a time) makes is a connection of
    fuse.c's and a table of NETSOCK_SOCK_MAX (1024) slots; a socket
    is a slot: its id, `ticket * NETSOCK_SOCK_MAX + slot`, and one
    word of readiness, `seq * SOCK_SEQ_STEP + mask`, which only the
    daemon's notifications and the connection's end write and which
    poll, epoll and every blocking call read without asking the
    daemon. No lock and no plain store: a notification's change of
    the word is one compare-and-swap from a word of an older
    sequence, a creator's and the abort's an exchange, each followed
    by a wake (the slot's wait word counted up, poll notified); a
    notification counts the slot's `pin` before it reads the slot's
    id and `pout` when done, and a creator takes a free slot only
    after reading the two equal, so a notification handled late
    never writes the word of the slot's next socket. Proved, of
    every state the program reaches, any number of CPUs, each
    forever making a socket, freeing the one it holds, notifying
    any id with any sequence and mask, waiting on any slot, or
    aborting (sock_sim.py checks the clauses on executions and
    fails on four mutants): sock_wake.lean: `no_lost_wakeup`, a
    waiter in the wait whose wait word is still what it read has
    the readiness word still the value it sleeps on, or a wake on
    its way; `owe_paid`; `word_owed`, a step that changes a
    readiness word leaves its CPU owing that slot's wake;
    `wseq_mono`. sock_inv.lean and sock_step.lean: `notify_exact`,
    a notification at its exchange finds in the slot the id it
    names, or nothing, or a claim whose creator has not yet looked
    at the pins; `one_owner`; `holder_named`; `id_slot`,
    `id_ticket`, `draw_fresh`, an id is published once.
    sock_cover.lean: `abort_covers`, on a table that is down every
    published socket's word is SOCK_DEAD, or the abort's scan has
    not passed it, or its creator is about to look at `down` or to
    kill it; `word_step`, `stale_ignored`, a notification not newer
    than the word changes nothing; `dead_stays`. `sock_tso`: the
    same of x86-TSO runs. Relied on, not proved here: sleepq_wait
    and sock_wake as the model has them (sock_prims.h); one holder
    an id, the socket file's release (vnode.lean); a table outlives
    every call on it (sock_glue.c's references); the connection's
    theorems (fuse_step.lean) for the requests; counts do not wrap.
    Poll reads the slot mask plus POLLIN for retained TCP bytes.
    For epoll, `gen` sums the slot wait word and the socket's
    read_gen. Each source counts up before notifying poll, the
    slot on readiness changes (`word_owed`, `owe_paid`, sock_wake)
    and read_gen when the retained queue becomes empty or nonempty.
    Neither count nor the sum may wrap. The daemon need not notify.
    A TCP read reserves the socket by atomic exchange. Only the
    owner waits for daemon readiness or issues RECV. Contenders
    sleep on the reservation word with the same deadline rule,
    or return EAGAIN for nonblocking calls. Release stores zero
    before waking them. Signals can end either wait. No lock
    spans a wait or a user copy.
    The owner serves retained bytes first or allocates one stage
    frame before RECV. A positive reply pins the file until
    inet_read_done, even across iovecs and a concurrent close.
    Each successful chunk commit advances only the call's offset.
    At call end an incomplete payload gives EFAULT and leaves the
    entire reply for the next reader. A complete read consumes
    only the offered prefix. MSG_PEEK consumes nothing, whether
    served locally or by the daemon. An exhausted stage ends the
    call even if newer bytes are ready. Empty stages are freed
    before release, retained ones on drain or final file release.
    With netsock 1.4, FIONREAD asks netd for the TCP queue size or
    first UDP payload length without consuming data. The kernel adds
    TCP's published unread count without waiting on a sleeping
    reader. The two samples can race a concurrent receive. A reply
    must be four bytes and the total must fit an int, bounded for
    UDP by NETSOCK_DGRAM_MAX. Older daemons see no request.
    Datagram sockets (n2c, the wire's 1.1) are
    slots of the same table and the same word, the word live from
    SOCKET; nothing of the emitted program changed for them. A
    datagram socket is a record file (sock_glue.c's dgram_ops): a
    call's bytes are one datagram, and the source and destination
    pass through the call's state (sockcall.c). With wire 1.2
    the limit is NETSOCK_DGRAM_MAX. A plain write beyond PIPE_BUF
    gathers all pieces before the hand-over, just as writev gathers
    its vectors. A receive validates all parts before the first copy
    out. Frames for a large record belong to the call and are freed
    on success, error or interruption. These are trusted glue
    obligations (arch/x86_64/INVARIANTS.md).
  local socket, AF_UNIX (unix_glue.c, trusted, over pipe.c and
    flight.c, both emitted; sockcall.c, trusted, the calls' bodies
    over sock.h's family operations; PLAN.md, n2f; doc/
    sock-survey.md): a pair made by socketpair(2), two open files
    of one type. Each direction is a pipe of pipe.c's program,
    unchanged, reached through end files pipe_create made: a
    stream's bytes are a pipe's bytes; a datagram, a seqpacket
    record and a stream's control record are eight bytes in a pipe,
    the address of a message its sender made and its reader frees
    (a write of eight goes in whole and every read asks for eight,
    so the ring holds whole records). So the ring's bound, the
    order of bytes and of messages and each being read once, a
    reader's and a writer's sleep and wakeup, and end of file at
    the last write end's release are pipe2.lean's theorems of that
    text (pipe2_bytes, pipe2_wakeup, pipe2_safe, pipe2_bound,
    pipe2_tso), relied on here with the pipe's own contract: the
    caller holds an end. That contract is kept by holding end
    *files* (arch/x86_64/INVARIANTS.md, "files/unix_glue.c", (a)):
    shutdown takes a write end's word away under the socket file's
    position lock and puts the file, so the end is released, and
    the peer's readers see end of file, when the last writer inside
    it has left. A socket keeps a second reference to its peer's
    read ends, so pipe.c's "no reader" is never reached and EPIPE,
    SIGPIPE, MSG_NOSIGNAL, ECONNREFUSED and ENOTCONN are the
    glue's, from two shutdown bits a socket; a datagram socket
    keeps one to its peer's write end too, and never reads end of
    file.
    A descriptor in flight. A message's passed files (SCM_RIGHTS)
    are held by cells, a word each, moved only by flight.c's three
    operations: flight_park, a compare-and-swap of an empty cell
    for the file; flight_take, an exchange for empty; flight_drop,
    a take and a file_put. Proved (flight_inv.lean, of every state
    flight.lean's program reaches, any number of CPUs, each making
    files, taking and giving references kept elsewhere, parking,
    taking, dropping and putting in any order; under x86-TSO as
    under SC, the program having no plain store, `flight_tso`):
    `flight_count`, a file's count is the references kept
    elsewhere, plus the cells naming it, plus the references the
    CPUs hold; `freed_unnamed`, at count zero none of the three is
    left, so vnode.c's free at zero is of a file with nothing in
    flight; `cell_live` and `held_live`, a file a cell names or a
    CPU holds has a count of at least one; `take_empties`,
    `park_fills`, `park_refused`, a take leaves the cell empty and
    hands over what it held, a park into an empty cell fills it and
    answers 0, a park into a taken cell changes nothing. So "in a
    queued message" is one more counted holder beside fdg.lean's
    slots and CPUs, and a reference parked is taken once. Not
    proved: one program with fdg.lean's instructions and these (the
    two meet at file_get and file_put; here the descriptors' share
    is the number `ext`, as vnode.lean has it); that the glue calls
    them as the model's CPUs do (the axiom line's (c)); the model
    of file_put is its decrement, as fdg.lean's.
    No socket travels in a socket: sendmsg refuses a descriptor
    that is a local socket (ETOOMANYREFS). No other kind of open
    file here holds a reference to a file (an epoll keeps
    descriptors and serials), so no message keeps a socket alive,
    a pair is released by its descriptors alone, and its release
    frees its messages: there is no cycle of sockets in flight to
    collect, where the reference kernel has a collector. What is
    sent to a socket and never received is freed, its files put, at
    that socket's release, which reads its pipes dry before it lets
    its ends go; a record a sender queues after that drain is freed
    when its pipe is (pipe_free's walk), at the sender's release at
    the latest.
    A stream's files arrive with the first byte sent with them: a
    control record carries the offset of that byte in its
    direction's stream and how many bytes were sent with it, each
    socket counts the bytes it sent and received by atomic adds,
    and a read is cut at the end of those bytes and takes the
    records whose first byte it read. Exact for callers one at a
    time; a record another reader parked meanwhile is delivered
    early, none is lost.
    Bounds: a stream direction PIPE_SIZE bytes and UNIX_QUEUE_MAX
    (PIPE_SIZE / 8) control records; a datagram or seqpacket
    direction UNIX_QUEUE_MAX messages of at most UNIX_MSG_MAX
    bytes; a message at most SCM_MAX_FD files; a sender at the
    bound sleeps in pipe_write or answers EAGAIN. A record read's
    bytes pass through the reading thread's stage (the exec
    buffer's pack) as the frame device's.
    Readiness: poll is the two pipes' poll answers and the
    shutdown bits (POLLIN, POLLOUT, POLLRDHUP, POLLHUP, POLLERR as
    the reference kernel reports them for a pair); gen is the sum
    of the pipes' two wait words on this socket's side, which
    pipe_wake counts up before it notifies poll, and the socket's
    own count of its shutdowns and closes, counted up before their
    poll_notify: what epoll_wake.lean asks of a file's gen.
    Relied on: fdg.lean's count for the socket's own file and for
    the end files (a file is released when its last reference
    goes); pipe2call.lean's two second halves for socketpair's
    descriptors.
  local socket, names (unixname.c, emitted from unixname.lean;
    unix_glue.c, trusted, its callers, n2f.3). Bind publishes
    socket type and either an abstract byte string or a pinned
    vnode. A filesystem lookup follows links and holds its own
    vnode reference through use of the key. The bound socket owns
    the reference from mksock until release, past unpublication.
    Address queries report the spelling at bind even after rename.
    A standalone datagram socket owns both ends of its receive
    pipe. Under the name lock a sender finds a published record
    and takes references to both ends. The pipe operation runs
    outside that lock. At capacity the writer drops the reader
    before waiting on wseq so a closing receiver can wake it.
    Each message saves its sender's address bytes. A connected
    destination is an endpoint number so neither reusing a name
    nor recycling a record redirects a send. No socket reference
    is held by a peer. The last pipe release drains unread records.
    Both ends of a datagram socketpair start with the other end's
    number as their destination. Under the name lock, connect and
    send check that the receiver has no destination or that its
    destination is the caller. AF_UNSPEC clears only the caller's
    destination. US_CONN still records that the pair owns pipes.
    Leaving a nonzero destination for another or for zero saves
    the old number under unix_name_lock. After unlocking, the
    caller drains its own rx with rec_try until empty or until
    UNIX_QUEUE_MAX messages have been taken. Each pipe_read owns
    one whole record on success and releases the pipe lock before
    msg_free drops any carried files. Neither lock covers file_put.
    The two locks never nest.
    After dropping at least one message, the caller checks under
    the name lock whether the old endpoint still points back.
    Only then does it set ECONNRESET there and pin the read end
    for a wake after unlocking. SO_ERROR or a datagram read takes
    the error once. Until then poll reports POLLERR.
    The destination change and the drain are separate. A sender
    admitted before the change can enqueue after it. Even a send
    admitted by the new destination check can be drained if it
    arrives before the drain finishes. A send that queues later
    survives this drain. The bound prevents continual refills
    from keeping the caller in the loop.
    The pool. UNIX_NAMES_MAX name records and UNIX_BACKLOG_MAX
    cells a record, static, never freed, so a record's address is
    a record's for ever. A record is claimed for one socket by a
    compare-and-swap of its state word and is that socket's until
    its free; it is published under a name, looked up, and its
    queue added to and taken from, under one adaptive lock, the
    name lock (concurrency/LOCKORDER, files 3). No plain store.
    Guarantees, each a theorem of unixname_thm.lean of every state
    the program reaches, any number of CPUs, under SC and x86-TSO:
    two CPUs inside sections of the name lock are one
    (name_mutex); no two published records have one name
    (name_unique); a connection waiting in a cell is a counted
    holder of its pair, so the pair is not freed while it waits,
    whatever its client does, and it is taken once, by one accept
    or by its listener's close (pair_count, queued_live,
    enqueue_fills, accept_empties, drain_empties); a connect's
    enqueue lands in a cell of a record that is claimed and
    published under the name it asked for (connect_lands): the
    lookup and the enqueue are one section, so a connect holds no
    reference to a listener and is wholly before the listener's
    unpublication, whose drain finds what it queued, or after it,
    and refused; a free record has no name, no backlog and no
    connection (free_empty).
    accept_fifo proves the stamp of the cell taken is at most
    every occupied cell's stamp. Enqueue draws the next stamp
    under the same lock. wake_accept, wake_connect and wake_close
    prove that enqueue, taking a connection and unpublication
    reach the same record's wake after finitely many local steps,
    allowing other CPUs to run between any two.
    Trusted by the ledger for unix_glue.c are the key comparison,
    socket states, token discipline, embryo handoff, no counter
    wrap and the sleep channel operations. Progress assumes the
    caller continues running. The program proves the sequence
    increment. The primitive wakes all sleepers under the channel
    lock, and a waiter checks the sampled word before sleeping.
    A listener's poll is POLLIN with a cell not empty; its gen is
    its record's wait word, counted up by unix_name_wake before the
    notify at every connection queued, taken or refused: what
    epoll_wake.lean asks of a file's gen.
    Bounds: UNIX_NAMES_MAX sockets bound at once (bind beyond:
    ENOMEM); UNIX_BACKLOG_MAX connections waiting at a listener; a
    bind, a connect and an accept each scan the pool or a record's
    cells once a section, UNIX_NAMES_MAX or UNIX_BACKLOG_MAX
    passes.
  epoll (epoll.c, emitted from epoll.lean; epoll_alloc.c, trusted,
    makes it with its open file, frees it at the file's release and
    is sys_epoll_create1; calls.c, trusted, has sys_epoll_ctl's and
    sys_epoll_pwait's checks, the probe, the event's packing and the
    wait under a deadline): an interest list of EPOLL_WATCH_MAX (64)
    slots in a frame under an adaptive lock (class epoll) and a
    cursor. A slot in use is a registration of a descriptor: the
    descriptor, the serial of the file it named, the events, the
    data, and for an edge-triggered one whether it is armed and the
    file's generation at its last report. The list holds no pointer
    to a file and no reference: each scan asks the caller's table
    for the descriptor again, so the file examined is live by
    fdg.lean's theorem, and a registration whose descriptor no longer
    names the file of its serial is taken out by the scan that meets
    it. A registration is keyed by its descriptor and serial: an
    epoll_ctl acts on its caller's only and clears no other, so one
    descriptor can have a stale registration beside a new one, and an
    ADD that finds the list full is made again once after a scan
    (calls.c; PLAN.md, e4). A readiness change reaches a waiter by
    the poll wait queue: the waiter reads the sequence, scans every
    slot (the lock taken twice a slot, the probe between with no
    lock held: a slot whose descriptor, events or serial changed
    between the two is passed over), and sleeps comparing the
    sequence; epoll_ctl notifies the queue after a change. An
    edge is the file's
    generation (file_ops' gen) moving past the one recorded; a
    report records its probe's generation only if it is newer than
    the one recorded, and an ADD records 0.
    Proved (epoll_inv.lean, of every state the program reaches):
    `epoll_mutex`; `list_nodup`, a descriptor and serial have at most
    one registration in an epoll; `slot_in_bounds`, every slot access
    is at an index below EPOLL_WATCH_MAX; `report_sound`, what a
    scan reports its probe found ready with the descriptor naming
    the registered file, and an edge-triggered one armed or at
    another generation; `stale_only`, a scan clears only the
    registration its first look saw (its serial read at both
    looks), and only when its probe found the descriptor naming
    another file or none; `copy_in_range`,
    the copy of an event is of entry cnt < max, inside the
    dispatcher's checked range; `epoll_tso`, every slot store is an
    exchange and the program has no plain store, so the theorems
    hold of x86-TSO runs. And (epoll_wake.lean,
    `no_lost_wakeup_all`, `owe_paid`, `no_lost_wakeup_all_tso`): a
    waiter blocked with its sequence still the one it read has no
    slot of its epoll in use, naming its file, ready, and
    level-triggered, armed, or edge-triggered and disarmed at a
    recorded generation other than its file's, unless some CPU
    owes a notify (`no_lost_wakeup`, e1's, the first two kinds, a
    case of it); `sgen_le`, `sgen_mono`, `sgen_le_tso`: a slot in
    use records a generation at most its file's, and no step
    lowers it (PLAN.md, e2). And (epoll_keep.lean, `reg_kept`,
    `clear_only`, `stale_clear`, the _tso forms; PLAN.md, e3): a
    registration stays, its descriptor and serial the ADD's, until
    a DEL whose caller's descriptor and serial are its own, or a
    scan's clear, which takes the slot its first look saw and only
    once its descriptor names its file no more; no other step
    clears a slot (`ctl_clear_own`, `ctl_keeps`, `ctl_keeps_tso`: an
    epoll_ctl leaves every registration not its caller's in use;
    PLAN.md, e4, e3's finding mended). Not proved: one report an
    event on one CPU (`edge`, on executions). Relied
    on: the record outlives every operation (the file's
    reference, fdg.lean); epoll_probe's contract (epoll_prims.h):
    the generation read before the readiness; every file's gen a
    64-bit word only counted up, before its poll_notify.
    Bound: an event on any file wakes every waiter, each scanning
    at most EPOLL_WATCH_MAX slots.
  netdev, /dev/net0 (netdev.c, emitted from netdev.lean with
    netdev_inv.lean and netdev_step.lean; netdev_glue.c, trusted,
    the major's open, the table, the frame's bytes and the ioctls):
    a descriptor that carries whole Ethernet frames over the virtio
    network device (devices/virtio). One owner: the open count,
    `netdev_owner`, goes from 0 to 1 by one compare-and-exchange or
    the open is EBUSY, and back to 0 by an exchange at the file's
    release, after the frames the driver holds are dropped (also at
    the open, so an owner reads nothing from before it). A read
    takes one frame through virtio_net_recv into the reading
    thread's stage at its call's first chunk; the call's later
    chunks continue it and, once it is out, answer 0; a frame
    longer than the call's buffers is cut and the rest discarded
    with the call. A write sends what it is handed, one piece, as
    one frame: below NET_FRAME_MIN EINVAL, above NET_FRAME_MAX
    EMSGSIZE. The file is a record file (FILE_RECORD, set by its
    open): the dispatcher gathers a writev's iovecs into the
    thread's stage and hands them to this write as one piece
    (syscall/dispatch.lean, `gather`), so a writev is one frame, and
    a readv's iovecs take one frame as a read's chunks do. With
    nothing to take (every transmit buffer out) a
    caller loads the driver's sequence word, tries again, and only
    then sleeps on the word, or answers EAGAIN on a non-blocking
    file. Proved (netdev_step.lean, of every state the program
    reaches, the driver as any number of frames queued and buffers
    returned at any time, each followed by its count of the word):
    `open_exclusive`, no two CPUs hold the device and a holder sees
    the count 1; `no_lost_wakeup_reader` and `_writer`, a caller in
    the wait whose word is still what it read, with a frame held (a
    buffer free), has a wake on its way (a driver's CPU between its
    count of the queue and its count of the word), and `owe_paid`,
    that CPU's next step makes it; `send_len`, what reaches the
    driver's send is a frame's length; `netdev_tso`, the program has
    no plain store, so the theorems hold of x86-TSO runs. Relied on,
    not proved here: devices/virtio/virtio_net.h's contracts as
    netdev_prims.h states them (each call atomic as its body in
    netdev.lean, the queue counted before the word); a refused open
    keeps the major's table, so its put runs no release; the
    thread's call count (thread.sys_serial, hal/user.c) and its
    stage (the exec buffer's pack, idle in a read). Readiness: poll
    answers POLLIN from virtio_net_readable and POLLOUT from the
    driver's counts (netdev_tx_room: it may say yes with none free,
    never no with one); the driver notifies the poll queue after
    each frame queued and each buffer returned, its sequence word
    counted up first, which is file_ops' gen for epoll's edges.
  fuse, /dev/fuse (fuse.c, emitted from fuse.lean with fuse_inv.lean
    and fuse_step.lean; fuse_glue.c, trusted: the connection's
    making and free, the table, a request's bytes, a reply's header;
    fuse.h is what the mount and the vnode operations will call;
    doc/fuse-survey.md, PLAN.md, u1c). An open starts unbound.
    Mount and FUSE_DEV_IOC_CLONE each try one compare-and-swap
    from NULL to a connection in file.priv. Mount creates it.
    Clone holds the source file while taking one connection
    reference and counting one more device. On failure it gives
    both back before dropping the source. A file reference thus
    pins the published connection for read, write, poll and ioctl.
    Duplicated descriptors share one device count. Only release
    of the last device aborts on close. Mount references defer
    freeing the connection. Binding adds no lock or wait.
    A connection is FUSE_REQ_MAX (64) slots, a
    slot one word and the request's fields: the word is 0 or `ticket
    * FUSE_UNIQ_STEP + phase + slot`, moved only by a
    compare-and-swap from the value its mover saw or an exchange by
    the one CPU its phase gives the slot to (fuse.lean's table of
    phases), so there is no lock: none is held across a sleep, and a
    daemon that stops, dies or lies holds nothing of the kernel's. A
    request's unique id is its word less the phase; the ticket is
    drawn from a counter that only counts up, so an id is used once
    in a connection (a wrap needs 2^54 requests). A sender
    (fuse_request) claims a free slot, fills it, queues it, wakes
    the readers and sleeps on the slot's wait word until the word is
    its request answered (the reply's error or bytes) or aborted
    (ENOTCONN); if its thread is dying (a fatal signal, its group's
    exit or exec) it takes the request back, queued or with the
    daemon, and leaves with EINTR, and a reply that comes later
    finds no such request: ENOENT to the daemon, nothing delivered.
    A daemon that had read the request still acts on it. The read
    sets fuse_req.taken before the sender can leave, so the caller
    of a request that must reach the daemon once knows whether it
    did.
    A signal the thread catches does not end the wait. With every
    slot taken a sender sleeps a tick and looks again (no wait
    word). A request that expects no reply (fuse_request_noreply)
    is queued with its argument kept in the slot and its sender
    gone; its reader frees the slot. A read of the descriptor takes
    one queued request whole into the reading thread's stage, as
    the frame descriptor's read takes a frame: before the mount
    EPERM. Before taking a slot the reader checks the count or
    iovec sum against both 8192 and INIT's max_write plus 80.
    Less room gives EINVAL. The reader copies the inline argument
    and pins any WRITE pages before releasing the slot. The pins
    outlive the sender if it dies or receives an early reply.
    Syscall return drops them even on a fault between iovecs.
    With none queued, EAGAIN on a non-blocking file,
    else a sleep on the readers' wait word, loaded before the scan
    that found none, ERESTARTSYS for a signal; ENODEV once the
    connection is aborted. Several threads read at once: a request
    goes to the one whose compare-and-swap took it. The order is
    the slots', not the order of queueing (Linux's is first in,
    first out). A write or writev is one whole reply. The record
    gather stages up to FUSE_REPLY_MAX (16 + 32768) bytes, using
    frames above PIPE_BUF for write and RECORD_SCRATCH for writev.
    Larger records fail with EINVAL before claiming a request.
    The sender's cap still bounds the copy. EPERM before
    the mount; shorter than its 16-byte header, a length that is
    not the write's, an error not in (-512, 0], or unique 0 (a
    notification: none is taken) EINVAL; then the request its
    unique names is claimed, by a compare-and-swap of `unique +
    SENT`, after a check that the id has no phase in it, and ENOENT
    if that fails (an unknown id, a second reply, a reply to a
    request that expects none or that its sender took back, any
    reply after the abort); a body with an error, or longer than
    the sender's buffer, is EINVAL to the writer and EIO to the
    sender. The last device release aborts the connection
    (fuse_abort, also the unmount's to call): the abort word goes
    to 1 for good, the readers are woken, and every slot queued or
    with the daemon is moved to "aborted" and its sender woken, the
    sender or reader that queues or delivers a request at that
    moment looking at the abort word afterwards and doing the same
    itself; a request sent later fails at once. Proved
    (fuse_step.lean, of every state the program reaches, every CPU
    sending, reading, replying with any id at all, aborting,
    polling or mounting, in any order): `take_once`, two readers
    that have claimed one slot's request are one CPU;
    `reply_once`, the same of two replies; `reply_exact`, a reply
    that has claimed a slot whose request has a sender waiting
    names that sender's id; `answered_stays`, an answered request's
    word is its sender's until the sender frees it; `own_excl`, the
    CPUs that may touch a slot's fields (the sender filling it or
    collecting, the reader copying out, the writer copying in) are
    one at a time; `sender_owns`, a slot has one sender and holds
    its request in flight; `no_orphan`, a word that is not free
    has the CPU that frees it (the sender filling it, the reader of
    a request with no reply, else its sender) or is queued with no
    reply expected, to be freed by the reader or abort that takes
    it; `ticket_fresh` and `ctr_mono`, a ticket is drawn once; `no_lost_wakeup_sender` and `sender_not_left`, a
    sender in its wait whose wait word is still what it read, the
    slot's word no longer what it loaded (answered or aborted among
    the cases), has a wake of the slot owed;
    `no_lost_wakeup_reader`, the same of a reader with a request
    queued or the connection aborted; `oweR_paid`; `abort_covers`,
    on an aborted connection every slot queued or with the daemon
    has a CPU that will end it; `fuse_tso`, the program has no
    plain store, so each holds of x86-TSO runs. files/fuse_sim.py
    runs the program against an adversary daemon with a ledger of
    every request (one reader, one answer, freed once by the party
    its phase names, the result its sender returns) and the
    invariant's clauses; three mutants fail there. Not proved, and
    said in fuse.lean: the fields are not in the model (that the
    phases' locked instructions order the plain stores to them
    under x86-TSO is argued there, not a theorem); "freed exactly
    once" as a statement about a run (the theorems are of states:
    one owner, no orphan, and each free a move from a word its
    mover knows; the count is the simulator's ledger); the bytes a
    request carries; a bound on a wait in steps (a sender waits on
    the daemon; a reader passes over a queued request only for one
    in a lower slot). Bounds: no lock section; a send, a read and
    an abort scan at most FUSE_REQ_MAX words. Relied on, not proved
    here: fuse_prims.h's contracts (the wakes count a wait word
    under its channel's lock and wake everyone; the waits are
    `waitBody`; the sender's wait returns within FUSE_SIG_TICKS of
    a kick; fuse_slot_* touch one slot's fields and the caller's
    memory); the caller of fuse_request holds a reference to the
    connection and keeps its buffers for the call. Readiness: poll
    answers POLLERR before the mount and after the abort, else
    POLLOUT, with POLLIN while a request is queued; the readers'
    wait word is file_ops' gen and is counted up before the poll
    queue is notified.
  fuse, a file of a FUSE mount (fuse_vnops.c, trusted; PLAN.md,
    u1e): vnode_ops' reg_fops and dir_fops. open is OPEN or OPENDIR
    and keeps the daemon's handle (fuse_reply_open: 16 bytes); a
    refused open leaves priv NULL and its put's release sends
    nothing. At the last put a regular file sends FLUSH, even for a
    read-only open. Regardless of its result, release sends RELEASE
    or RELEASEDIR, waited for unless the thread is dying. A dying
    thread's request comes back EINTR: one the daemon had not read
    is queued again with no reply expected, and one it had read is
    not, so an open gets one RELEASE. A daemon frees its handle at
    RELEASE and a second would free it again (fuse2fs faulted in
    free: `[PEB-1265]`).
    FOPEN_DIRECT_IO bypasses slots for read and write. A direct
    read sends one READ per chunk at the position. Buffered reads
    and file faults ask for one frame on a miss. FOPEN_KEEP_CACHE
    suppresses invalidation on open. The mount clamps max_read to
    FRAME_SIZE through FUSE_IO_MAX, defaulting to the latter.
    For either READ the reply's bytes are copied by
    the connection into the destination, never more than asked
    (fuse_req.cap; fuse_reply_read says so again). readdir is one
    READDIR of FUSE_DIR_BUF bytes at the position, into a buffer the
    open file keeps, walked by fuse_reply_dirents, which packs each
    record by pack.c's dirent_pack until one does not fit; the
    position becomes the last packed record's `off`; records packed
    before a malformed one are answered, as the reference kernel
    answers them, and the malformed one is EIO to the next call. A
    name is passed through as the daemon gave it ("." and ".." too:
    the core adds none). lseek: SEEK_END asks GETATTR for the size.
    WRITE carries the handle and offset in a 40-byte header.
    Each write, pwrite64 or writev element sends batches of up to
    FUSE_IO_MAX bytes. INIT's max_write further limits each request
    (zero means 4096). Up to SYS_WRITE_MAX bytes travel inline.
    Larger payloads use slices of immutable frames. A short count
    including zero stops the batch and call. Only bytes accepted
    by fuse_reply_write advance the position. After progress an
    error returns that count. O_APPEND gets the starting offset
    by GETATTR per batch, including on pwrite64. This pair
    is not atomic against another open or positioned I/O.
    file_ops.fsync sends FSYNC or FSYNCDIR with the open handle and
    the fdatasync bit. These and FLUSH have reply cap zero. ENOSYS
    succeeds and sets an atomic bit per mount and opcode, suppressing
    later calls. No other state depends on these bits.
    The file layer calls ordinary read, write, readdir and lseek
    holding the file's pos_lock; each marks the file busy under it,
    releases it for the request and takes it again to move the
    position and clear the mark, so the lock is never held across a
    daemon's answer (FILE_MAX stays its bound, concurrency/
    LOCKORDER), and a second caller on the same open file sleeps on
    the mark with the lock released, killable. Concurrent reads and
    writes on a shared open file may interleave by chunk or batch.

A FUSE daemon's replies (files/fuse_reply.lean -> fuse_reply.c, with
fuse_reply_run.lean; fuse_reply.h and fuse_reply_prims.h trusted;
PLAN.md, u1e). The daemon is not trusted: the connection hands the
filesystem a reply's bytes in the caller's own buffer and their
count, never more than the buffer (fuse.h), and every byte of a
reply the kernel interprets is read by one of eight emitted functions,
each given that buffer and that count. A READ's bytes and a link's
text are copied, not interpreted. Proved, of one CPU running each
function alone from its first instruction (the buffer and the result
are the calling thread's own; no sorry; propext, Classical.choice,
Quot.sound): `entry_inside`, `attr_inside`, `open_inside`,
`init_inside`, `statfs_inside`, `write_inside`, `dir_inside`: every read is of w bytes at an address
a with p <= a and a + w <= p + len (the trace has each read's
address and width; the three widths are fuse_reply_prims.h's
fuse_rd8, fuse_rd32, fuse_rd64); `*_ends`: each fixed shape is over
within its listing's length, and `dir_ends`: the directory walk
within len * dirW + dirC instructions (128 a byte and 3303),
whatever the bytes are, since a record takes the walk at least 32
bytes on and a name is at most NAME_MAX; `entry_whole`,
`attr_whole`, `open_whole`, `init_whole`: an answer of 0 is of a
reply whose length is the shape's (128, 104, 16, 64 bytes), so a
reply of another length is refused whole, none of it read;
`dir_whole`: an answer of 0 with no record refused by the packer has
walked exactly len bytes, so no record is cut short and no byte left
over; `read_ok`: fuse_reply_read answers 0 exactly when len <= n.
`write_ok` proves that an 8-byte reply with size <= n stores that
size and succeeds, and every other reply returns 1.
What a reply is checked for beyond its length (fuse_reply.lean's
text, judged by user/t_fusebad.c, not proved against a
specification): an entry's node id not the root's; a mode whose file
type is one of the seven and a size at most INT64_MAX (the reference
kernel's fuse_invalid_attr); INIT's major 7 and minor at least 23; a
directory record's name of 1 to NAME_MAX bytes with no '/' and no
NUL, padded to a multiple of 8. Relied on: dirent_pack's contract
(pack.lean: it writes inside the n bytes it is given and answers at
most what is left); fuse_reply_prims.h's three reads; that
fuse_vnops.c passes the reply's own buffer and the connection's
count. Bound: no lock; a walk is at most FUSE_DIR_BUF * dirW + dirC
instructions.

A FUSE mount's node table (files/fuse_node.lean -> fuse_node.c, with
fuse_node_inv.lean, fuse_node_step.lean, fuse_node_thm.lean;
PLAN.md, u1e). FUSE_NODES_MAX (1024) slots besides the root. The
emitter checks the header against Lean's NT. The trusted fnode_slot
maps i to block i / FUSE_NODE_BLK and offset i % FUSE_NODE_BLK.
Each block holds 64 slots and fits KMALLOC_MAX. Mount allocates
and clears all blocks before publication. A failed allocation or
thread start frees every block acquired. Unmount drains the table
before freeing the blocks. Each slot holds a node id, a vnode and
a count, every word read and written under the table's lock
(concurrency/LOCKORDER, class fuse, one lock a mount). The table
holds a reference to each vnode in it, counted in the vnode's count
like any other. fnode_get(t, nodeid, nv), nodeid not 0: nodeid's
vnode with a reference taken under the lock and its count one more;
or nv, a vnode the caller made and alone holds, put in with count 1
and a second reference; or NULL, the table full. fnode_evict(t, o):
a vnode whose count is one (the table's own, read under the lock),
taken out, the table's reference the caller's and the node id and
count in *o; or NULL. Proved (fuse_node_thm.lean; of every state
reached from the state of all zeros, any number of CPUs, each
forever making a vnode, keeping a reference elsewhere or taking one
back, dropping one, calling fnode_get with any node id and
fnode_evict; no sorry; propext, Classical.choice, Quot.sound; under
SC and, the program having no plain store, x86-TSO: `Inv_tso`):
`Inv_step`, `Inv_reach`; `node_mutex`; `nodeid_once` and
`vnode_once`, a node id and a vnode are each in at most one slot, at
every instant, inside the sections too; `vnode_count`, a vnode's
count is the references kept elsewhere, the slots naming it and what
the CPUs hold; `table_live` and `held_live`, a vnode a slot names,
and one a CPU holds, has a count that is not zero, so (a vnode being
released when its count reaches zero and not before: vnode.lean)
none is freed while the table or a walk holds it; `get_live`,
fnode_get's two vnode_gets are of a vnode whose count is not zero;
`count_owed`, while no CPU owns the lock every slot's count is what
is owed for its node id (a ghost word: the answers fnode_get has
taken for the node id since it came into the table), and a slot
with a vnode has a node id; `evict_count`, the count an eviction
hands on is that number, for a node id that is not 0;
`evict_idle`, the vnode an eviction takes out has, at its first
write, no reference kept elsewhere and no CPU holding one. An
eviction forgets only a vnode nothing holds, and since a
reference is taken only from one held or under this lock, nothing
comes to; `insert_new`, the vnode fnode_get puts in is in no slot
before. Not proved: that fnode_get's caller's nv is its own
(fuse_vnops.c's node_for: kmalloc'd, one reference, known to
nobody). A hit that changes the file type has already incremented
the table count. node_for increments the vnode's atomic forgotten
word once and sends FORGET(1) before putting its reference. Only
hits can be rejected this way, so forgotten is strictly below the
table count. An eviction takes a vnode with no such reference left.
Its FORGET carries the table count less forgotten. This subtraction
and the sending are trusted (fuse_request_noreply can lose the
request when the connection ends, ending the daemon's count too).
Also unproved are a bound on a section in
steps beyond the scan's FUSE_NODES_MAX rounds; the link of this
program's `vcnt` and `ext` to vnode.lean's own count (the two are
the same word, struct vnode's refs, and each module's theorem is
of its own program: files/vcount.lean's kind of join is not made).


sock_ops
--------

The contract is files/sock.h's: what a socket's family gives the
family-neutral calls (sockcall.c). A socket is an open file whose
file_ops names its family's sock_ops; the bytes of a call go through
file_ops' read and write by the dispatcher's own read and write
statements, and the family sees the call's flags, control message
and options through these operations, each called with a reference
to the file held and no lock of the layer, none blocking but
send_empty (as the family's write does) and UDP's recv_check
with zero room (as the family's read does).

Implementations:

  local sockets (unix_glue.c, unix_sock_ops): shutdown, the options
    as measured, SCM_RIGHTS in send_ctl and recv_ctl, the empty
    datagram, and call_end freeing a message the call still holds;
    bind, getname, connect, listen and accept on abstract and
    filesystem names ("local socket, names", above).
  the daemon's sockets (sock_glue.c, inet_sock_ops; n2c): shutdown,
    getsockopt and setsockopt (SO_TYPE the kernel's; SO_ERROR,
    the SOL_SOCKET settings and TCP options the daemon's),
    send_check and recv_check (MSG_OOB refused, MSG_PEEK on UDP
    and with daemon 1.3 on TCP), the empty datagram, bind and
    getname. Every fixed option has a checked wire size of 4, 8
    or 16 bytes. A short reply gives EIO before copyout.
    A timed readiness wait in trusted glue samples wseq before
    the word and sleeps only if the sequence still matches under
    the channel lock. It holds the file reference and no lock.
    Each stream write keeps its deadline across chunks under
    stage_serial. Expiry preserves any partial count.
    UDP with zero receive room stages the reply in recv_check
    before name copyout. Input MSG_TRUNC changes only a successful
    syscall's result, never chunk counts or copy sizes.

From n2c the call's state carries an address both ways (`name`,
`namelen`): bind's and a send's destination as the dispatcher copied
it, at most SOCK_NAME_MAX bytes, read by the family before its
request; a receive's source as the family's read leaves it, which
sockcall.c cuts to the program's room and the dispatcher copies out.


Devices
-------

A character device node's major number indexes the cdev table
(cdev_register), filled at boot by the devices' init functions
(vfs_init); opening the node makes a stream file with the major's
file_ops and runs its open, which picks the minor's table. The
numbers are Linux's, so the same initramfs serves both kernels.

A block node retains its mode and rdev from newc. The initramfs
reports DT_BLK. file_for_vnode checks nodev before selecting
blkdev_ops, whose open accepts only the attached disk at 254:0.
The disk's read-only bit does not restrict open. blk_write checks
it before testing capacity or issuing I/O. EPERM leaves both the
disk and the file position unchanged.
The file keeps a position. Ordinary I/O and seek hold pos_lock.
Explicit I/O uses file_pos_word on the thread's private offset.
The emitted chunk loops handle copies, short counts and rollback
after a partial copy out. The disk lock covers the sector update
across all opens and is dropped before any user copy. A block
ioctl bounds its output range and uses copy_out_scratch for exactly
four or eight bytes. No request retains a user address.


Owed
----

Proofs: the joined vnode count under x86-TSO (files/vcount_c.lean
is under SC; each half has its own TSO form); where the walk arrives (the
readers of a path's text are emitted and proved alone, path_run.lean;
what a path names and that the walk's function arrives there under
Boot, naming.lean; that vnode.c's walk computes that function,
walk_inv.lean; owed: the walk to the parent, and the callers); the references of vfs.c's three lookups and of
vfs_path_of around the walk, and of calls.c (but read, write,
getdents64, lseek, fstat, ioctl, close, dup, fcntl and pipe2's link
to fdg.lean's invariant, calls_fdg_sim.lean, and read, write,
getdents64, lseek, fstat and ioctl's balance on their own runs,
fdcall.lean, close, dup, dup2 and dup3's, fdtab.lean, fcntl's,
fcntl.lean, stat, faccessat and readlinkat's, vncall.lean,
getcwd's and chdir's, cwdcall.lean, openat's, opencall.lean,
pipe2's, pipe2call.lean, and start_dir and resolve's, resolve.lean;
the other links to fdg.lean's, and those to vnode.lean's,
fscontext.lean's and pipe2.lean's invariants are owed);
the core's path walk and
descriptor calls against the three contracts as abstract bodies,
with the initramfs's operations shown to refine them. Function:
symbolic links (readlink's copy-out, F4c, the walk's following
them, F4d, and each call's follow flag, F4f), a writable
root (the initramfs is writable on Linux: creation, writing,
truncation and the EROFS answers there are the one deliberate
divergence of the file calls, syscall/ABI.md; /tmp is writable, a
tmpfs, since w2b), mounting after boot
with its lock, shared file mappings and a
timed raw read (VTIME), process groups for the terminal's signals.

A descriptor table that grows on demand (PLAN.md, c26):
files/fdg.lean has the program, the table's slots in a storage the
table names and one growth from FD_SMALL to FD_MAX slots inside a
section of the table's lock, and its invariant with the table's size
and storage as state; files/fdg_sim.py runs both on executions.
Proved of the logical program (the slots as the table's own words,
the specification's lock): the invariant in every state it reaches
(files/fdg_inv.lean, `inv_reach`), and off it the counts, the
reserved slots, a slot from the size up empty, a storage in one
hand alone and no table's, a table's storage out, and that a growth
writes no slot, flag or mark and publishes a storage that holds the
table's below the old size (`growth_keeps`, `growth_copied`).
And the program whose slots are its storages' words, as the C is to
have them, is that one seen through each table's storage and size,
step for step (files/fdg_vinv.lean, `sim`: the same CPUs at the same
pcs, every other word the same, a table's slot the word of its
storage below its size), with the specification's lock; and the
program with the lock's real bodies inlined, the text fd.c is to be
emitted from, reaches only states that program reaches, through the
lock's pc map (files/fdg_cinv.lean, `refines`, `c_view`).
Under x86-TSO (PLAN.md, c26b; files/fdg_foot.lean, the argument, of
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
any program with the table's text in it; files/fdg_tso.lean, of the
program with the lock's bodies): every state it reaches under TSO
has, with its store buffers drained, a state it reaches under SC
(`fdg_tso`), so the theorems above hold of it. The words stored
plainly are a storage's slots, flags and marks, a table's storage
and size, and a new table's count. A CPU's footprint is the tables
it has (the one whose lock it holds, the one its last put is
freeing, the one its allocator has claimed, one whose only share is
its own) with their storage and size, and the storages it has
(those tables', read through the table's word, and one in its hand:
from the allocator before it is a table's, replaced by its growth
and not yet freed, taken from the table it frees). The table's
storage is an address that changes under that footprint, at three
stores, and the footprint only grows across each: at a growth's
publication the new storage goes from the hand to the table and
the old one from the table to the hand, until its free, which
drains. What the lock gives: every load of a table's storage or
size and every access to a storage's word is by a CPU with that
table or storage in its footprint, and no two CPUs have one
(`table_pending_tso`, `storage_pending_tso`); so a reader between
its load of the address and its load of an entry sees neither an
old address with new contents nor the reverse, the publisher having
drained before the lock could be taken. What the publication's
order gives (the copy, then the storage, then the size, then the
free): the SC invariant at every instruction of the growth, and
nothing to another CPU, none reading without the lock. And no
instruction of the program loads or stores a word of a storage that
is not out (`access_out`; in memory under TSO, `access_out_tso`).
Relied on: the allocators' claims and frees drain the caller's
buffer (each takes a lock first); one thread a CPU and no
preemption inside a window, as model/DRF.lean.
The descriptor calls over this text (PLAN.md, c26b;
files/calls_fdg*.lean): the joined program, the calls' statements
with the table's calls given this program's operations, is a
simulation onto the program above (files/calls_fdg_sim.lean,
`joined`), with the lock's real bodies a refinement of that
(files/calls_fdg_inv.lean, `refines`, `beside`), and under x86-TSO
by the argument above with nothing argued again
[SINCE THE LENDING SWITCH, PEB-1099, 2026-12-04: the x86-TSO theorem
cited next is of the program with the PREVIOUS lock's bodies, a
model; of the kernel's lock there is sequential consistency only.
concurrency/INVARIANTS.md, WHAT THE SWITCH WEAKENS, (1).]
(files/calls_fdg_tso.lean, `setup`, `calls_tso`). Of a CPU inside a
call, in memory under TSO: a file's count is the slots naming it
plus the references held, a call's among them
(`open_file_count_tso`); the file a call holds is one and its count
at least one, for the six calls, sys_dup, sys_fcntl and sys_pipe2's
three (`call_live_tso`, `call_holds_hf_tso`, `call_holds_ab_tso`);
fd_commit's and fd_unreserve's stores are to a slot marked in the
table's storage and reserved by this CPU alone (`resv_own_at_tso`);
no instruction of a call reads a storage that is not out
(`access_out_tso`). The slots in these are the logical state's,
this memory's storages' words through each table's storage and
size. The poll scan and epoll's registration have no joined
program to redo: files/pollscan.lean and files/epoll*.lean import
no table's text, and reach the table through trusted primitives
(`poll_one` and epoll's part of calls.c by `fd_file`,
epoll_alloc.c by `fd_install`), so what they have of the table is
those two functions' theorems and their contracts. fd.c is this
text since c26b (files/fd_gen.lean prints fdg.lean's operations
with the storages' words; `fd.c matches fdg.lean`), and what
Guarantees.lean cites of a table is files/fdg_thm.lean's and
files/calls_fdg_inv.lean's. The theorems of the table of one size
it replaced are all restated over this text (files/fdg_thm.lean,
c26c: `named_live`, `teardown_alone`,
`get_live`, `handout_unreserved`, `reserved_unseen` and
`c_reserved_count` beside c26b's `freed_unnamed` and
`reserved_alone`), and select cuts its descriptors to the table's
size by fd_size, an operation of this text (`size_read`).
