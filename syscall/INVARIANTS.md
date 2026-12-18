System call invariants.

This directory owns the dispatch table, argument fetching, and the
Linux ABI contract. It is the only place that knows syscall numbers.
The architecture provides the entry trap; everything after the
registers are saved is here.

The dispatcher is emitted from dispatch.lean (dispatch.c, through
dispatch_gen.lean; syscall.h is the numbers, the bounds and the
error convention; dispatch_prims.h the trusted primitives; ABI.md
the Linux version and what of each call is implemented). The bodies
that call the HAL's user copies are emitted from ucopy.lean (ucopy.c,
through ucopy_gen.lean; ucopy_prims.h the kernel buffers), and
ucopy_sites.lean, proof-only, joins them to the dispatcher's sites.
The surface grows at PLAN.md's item 12.


Definitions
-----------

Syscall: a kernel entry initiated by the user-mode trap instruction,
carrying a number and up to six word-sized arguments in registers.

ABI target: the Linux syscall numbers, argument layouts, struct
layouts, and errno values for the architecture, as of the Linux
version named in this directory's ABI file. Behaviour not documented
there and not observable by a conforming static binary is
unconstrained.

User pointer: an argument that is to be interpreted as an address in
the calling thread's user half. It is data until checked; see the root
privilege guarantee.


Relies
------

The architecture saves the full user register context on entry, calls
one dispatch function with it, and restores it on return.
(arch/INVARIANTS.md)

The architecture provides copy-in and copy-out primitives that fail
cleanly on an unmapped or non-user address rather than faulting the
kernel. (arch/INVARIANTS.md; for x86_64 the two raw copies and the
fix-up table are proved as a machine to do so for a range inside the
user half, arch/x86_64/hal/uaccess.lean, and to read a kernel byte
or panic for one that is not, which is why the check is this
directory's to make.)


Guarantees
----------

Every syscall number maps to exactly one handler, or to ENOSYS. The
table is total; there is no undefined entry.

Arguments are checked before use. Every user pointer is bounds-checked
against the user half before any dereference, and every dereference
goes through copy-in or copy-out. Kernel code never dereferences a
user pointer directly. Proved for the dispatcher (dispatch.lean,
`sites_checked`): in every reachable state of any number of CPUs
running the dispatcher on any numbers and arguments, a CPU at a
listed copy site holds the pointer's range bounded and inside the
user half. FIONBIO passes arg as a word to sys_ioctl. Its range
check is in trusted C after descriptor lookup (files/calls.c,
file_ioctl, four bytes to copy_in_scratch).
For copy_file_range the dispatcher checks each optional eight-byte
offset before reading it and again before writing it. The file
primitive receives only the values and presence bits. The two pins
from range_begin live until range_end, including on copy faults.
For clone3 the dispatcher bounds the full argument range and each
scratch copy (at most 512 bytes). After decoding it checks the two
four-byte tid ranges exactly as for clone. The invariant carries
the parent range from preparation to publication in both arms.

For prctl only the option is narrowed to 32 bits. The dispatcher
checks a 15-byte range for SET_NAME and a 16-byte range for
GET_NAME. The former runs the emitted string reader on cleared
scratch. Filling all 15 bytes without a NUL counts as success.
A fault skips publication. The latter copies out all 16 bytes.
No other supported option interprets a word as a pointer.

The sites: read's, write's and getdents64's ranges `[p, p + n)`
checked whole
(`n <= USER_TOP` first, so the subtraction cannot wrap) and handed to
the file layer, whose emitted copies stay inside them
(files/rw.lean, copy_within: the chunks `[p + i, p + i + k)` with
`k <= SYS_WRITE_MAX` and `i + k <= n`); getrandom's chunks, the same
shape inside the dispatcher; writev's and readv's iovec reads
(`v + 16 * j` with `j < cnt <= WRITEV_IOV_MAX` from the vector's
check) and each range so read, checked and handed on the same way;
on a record file (files/vfs.h, FILE_RECORD) writev's iovecs read
the same way and each range checked and copied in chunks by the
file layer's chunk copy, `[p + i, p + i + k)` with `k <=
SYS_WRITE_MAX` and `i + k <= n`, the chunk's append to the record
stage inside its room `rec`, which sys_fd_record answered and the
arm checked at most RECORD_MSG_MAX (65507, the IPv4 UDP payload
limit, `record_put_inside`), the stage given back once on every
path out of the gather
(`record_done_once`, of the program's text), and the one hand-over
of the stage reached only when every iovec was copied whole
(`record_write_whole`), so a fault part-way hands nothing on;
the paths of open, openat, creat, stat, lstat, newfstatat, statx,
access, faccessat, chdir, chroot, pivot_root (put_old), mknod, mknodat,
readlinkat, mkdir, mkdirat, rmdir,
mount (its target and its source), umount2 and the new names of
link, linkat, symlink and symlinkat (EXEC_STR_MAX bytes each, into
the thread's path buffer); mount's type, pivot_root's new_root,
link's and linkat's old
path and symlink's and symlinkat's target (PLAN.md, w2f), each
EXEC_STR_MAX bytes into the thread's chunk buffer; mount's data
string (SCRATCH_LEN bytes, into the scratch area), each
NULL or checked straight before its copy; the struct stat copies
of fstat, stat, lstat and newfstatat (STAT_LEN), the 256-byte
statx result checked after lookup, time's optional eight bytes
and gettimeofday's optional 16 and eight bytes checked in order,
each copied from scratch. For getcwd's copy out of `len` bytes,
`len` is the primitive's answer drawn at most `n`, the checked size;
sched_getaffinity's mask, `n` bytes, the primitive's answer cut to
CPUMASK_LEN, the pointer checked after the primitive so the errors
come in Linux's order; readlinkat's and readlink's copy out of
`len` bytes, the link's length cut to `n`, the size cut to
SCRATCH_LEN, and `[q, q + len)` checked straight before it
(`readlink_out_checked`); execve's path with EXEC_STR_MAX, each
argv and envp pointer read with eight bytes (`v + 8 * i` with
`i < EXEC_ARGV_MAX`) and each string with EXEC_ARG_STR_MAX;
wait4's status word, four bytes and not NULL, in both of wait4's
cases (no rusage; a rusage, the case at the end); the struct rusage
of wait4 and getrusage (RUSAGE_LEN), its range checked straight
before its copy and after the primitive, so the errors, and the
reap before a fault, come in Linux's order; the structure copies
of rt_sigaction, rt_sigprocmask, prlimit64, clock_gettime,
nanosleep, clock_nanosleep (whose site had its check in the program
and no clause in the invariant until 2026-11-11), uname and
arch_prctl's ARCH_GET_FS, each a fixed size
(SIGACTION_LEN, SIGSET_LEN, RLIMIT_LEN, TIMESPEC_LEN, UTS_LEN, eight
bytes) and sigaltstack (STACK_T_LEN) through the thread's scratch
area, an optional pointer being NULL or checked; rt_sigreturn's
ucontext (SIGFRAME_UC_LEN bytes at the address a primitive reports
as the user's stack pointer, checked like any pointer) and the
floating-point image that ucontext names (FPSTATE_LEN bytes at a
pointer read out of the copied ucontext and checked before the
copy); select's, pselect6's and ppoll's arguments (2026-11-12): a
timeout's two words and a signal set's one, each read by
copy_in_word at an address checked for sixteen or eight bytes;
pselect6's pair of a set's address and size, read the same way, and
then the set at the address so read, which is checked like any
pointer before its word is read: the pointer read from user memory
and then followed; the descriptor sets, `n <= SEL_SET_BYTES` bytes
each from the primitive's answer (128: FD_MAX bits, the table's
size; 16 until 2026-11-15); poll's and ppoll's pollfds, `n = 8 *
nfds` with `nfds <= POLL_MAX_FDS` (1024: FD_MAX and RLIMIT_NOFILE;
64 through the scratch area until c24), the range checked whole and
handed to the scan, whose emitted copies stay inside it
(files/pollscan.lean, copy_in_within and copy_out_within: the
pollfd `[q, q + 8)` and its revents `[q + 6, q + 8)`, `q = p + 8 *
i` with `i < nfds`); and the time left written back where the
timeout was read, its address checked again at the write; and
set_tid_address, whose pointer is not followed now but kept for the
write at exit, so the primitive receives NULL or a
checked word; and the socket calls' (files/sockcall.c, 2026-11-16):
socketpair's two descriptors out (eight bytes, pipe2's shape);
sendto's and recvfrom's ranges, checked whole and handed to the file
layer as write's and read's; sendmsg's and recvmsg's msghdr
(MSGHDR_LEN) through the scratch area, the iovecs the msghdr names
read and checked as writev's and readv's at sites of their own (the
vector's address and count are a primitive's answers, checked here
like any pointer: read from user memory and then followed), a record
socket's gathered as a record file's; the control bytes, `n` at `p`,
both a primitive's answers, the range checked whole and moved in
chunks of at most SYS_WRITE_MAX at `p + i`, in for sendmsg and out
for recvmsg, with the chunk loop's bookkeeping as getrandom's;
recvmsg's msghdr back out, its address checked again; getsockopt's
length in and out (four bytes) and its value out, `n <=
SOCK_OPT_MAX` from the primitive's answer, the range checked
straight before the copy; setsockopt's value in (four bytes); and
from n2c the addresses: bind's, sendto's and sendmsg's in, at most
SOCK_NAME_MAX (128) bytes by the primitive's answer, which is
checked against that bound here before the range is; recvfrom's,
recvmsg's, getsockname's and getpeername's out, `n <= SOCK_NAME_MAX`
from the primitive's answer, the range checked straight before the
copy, with the program's length word in and the whole length out
(four bytes each, the word's address checked once and carried
across the block); SO_BINDTODEVICE's name in, at most
SOCK_DEVNAME_MAX (15) bytes; and from n2f.2 accept's and accept4's
peer address out, by the same three sites as getpeername's, between
the call's first half and its commit or abort, and connect's
address in for every length but SOCKADDR_IN_LEN, as bind's. The
invariant carries a checked
pointer across the block that uses it by pc range, since the
pointers are not written there, and inside a chunk loop carries
`i <= n` and, once
the chunk is cut, `i + k <= n` and `k <= SYS_WRITE_MAX`. `calls_eq`
lists every call of the dispatcher and `prims_eq` every primitive,
so a reader sees that the sites are the only calls given a pointer
and the rest take numbers (brk, mmap, munmap and madvise take
addresses as values and never dereference them: proc/sys.c maps and
unmaps through the vm calls; close, lseek, dup, dup2, dup3, fcntl
and the primitives over the path buffer take descriptors and
counts). The primitives are trusted to touch
user memory only at the user-access sites in the architecture's
table (arch/x86_64/INVARIANTS.md, "hal/uaccess_site.S"); whether a
range is mapped is their answer, which the dispatcher returns as
EFAULT. What a site's copy then does is proved through the sites
themselves (dispatch_copy.lean, `copies_stay`, and under x86-TSO
`copies_stay_tso`): `sites` has a row for each of the dispatcher's
sites with the way its primitive copies and its range from the
locals at the call, and a CPU at a site holds, for that range, that
any copy in or out of a range inside it, run on the machine of the
HAL's two raw copies with a page fault possible at every byte
(arch/x86_64/hal/uaccess.lean; the fix-up table complete,
uaccess_table.lean), never panics, touches user memory only inside
the range and below USER_TOP, touches the kernel only inside the
caller's buffer, ends within `len + COPY_STEPS` steps, and returns
the count not copied: 0 with the bytes moved, or not 0 after one
landed fault at an address of the range. For read, readv and
getdents64 and for write and writev the chunk the file layer's
emitted loop copies is inside the site's range
(`read_chunks_stay`, `write_chunks_stay`, on files/rw.lean's
`copy_out_within` and `copy_in_within`), and for poll and ppoll the
pollfd and the revents the scan copies are (`poll_in_stays`,
`poll_out_stays`, on files/pollscan.lean's), so from the check to
the REP MOVSB those calls are proved but for the calls' text. Each
check is written `p < USER_TOP - bound + 1` with the
bound a constant, or `n < USER_TOP + 1 && p < USER_TOP - n + 1` with
the subtraction reached only when the first conjunct holds, so none
wraps in C. The bodies between a primitive's call and the HAL's
copy are emitted and proved too (ucopy.lean -> ucopy.c,
`copies_within`): the structure copies through the scratch area, the
word copies, the file layer's chunk copies, getrandom's chunk, the
string copies (a byte a copy, stopping at the NUL within the bound,
so no byte past it is asked for) and rt_sigreturn's image each ask
for a copy only inside the range their arguments name, no longer
than the kernel buffer the call names, in one shape: `u` and `len`
assigned, then the call with them. ucopy_sites.lean joins the three
proofs (`prim_copy_in`, `prim_copy_out`, `chunk_copy_in`,
`chunk_copy_out`, `scan_copy_in`, `scan_copy_out`): a site of the
dispatcher, its body at its copy call with the site's arguments, and
the copy run on the machine of arch/x86_64/hal/uaccess.lean;
190 of the 194 sites
(`rows_cover`), leaving the futex word and the pointers kept by
set_tid_address, clone and clone3. A copy out goes on through
the HAL's wrapper
(`wrap_copy_out`): between one and UACCESS_COW_TRIES + 1 raw copies,
each of the site's range and safe on the machine, the result the
last one's. The emitted file variants use the same program
(same_file_program). A scoped attempt records the final residue
and confines retry to space. Preparation and any outer retry
enter proc unlocked. No trusted C calls uaccess_copy_in or
uaccess_copy_out but the boot exercise's probes
(arch/x86_64/boot/start.c). What the proofs do not cover, each a
line or two of trusted C that hands a checked pointer on unchanged
(inspection, as it was, of much less): the dispatcher's call text
to the body's arguments, directly for 117 sites and through
prctl_name_in (proc/sys.c, to copy_in_str with a bound of 15),
vfs_path_in (files/calls.c, to exec_path, 40 sites),
sock_ctl_in and sock_ctl_out (files/sockcall.c, to
vfs_copy_in_chunk and vfs_copy_out_chunk with the chunk the
dispatcher cut: two sites),
mount_type_in and mount_data_in (files/mountcall.c, to copy_in_str
with EXEC_STR_MAX and the chunk buffer, SCRATCH_LEN and the scratch
area: two sites), vfs_path2_in (files/calls.c, to copy_in_str with
EXEC_STR_MAX and the chunk buffer: eight sites), pack_str
(proc/exec.c, exec_arg and exec_env to copy_in_str with
EXEC_ARG_STR_MAX and a private page), clone_settid (proc/proc.c, to
copy_out_word, its answer ignored, before it makes the thread
sys_clone prepared: proc/INVARIANTS.md, "The tid word before the
child") and copy_in_fpu (arch/x86_64/hal/fpu_image.c, to
fpu_image_in with a buffer of FPSTATE_LEN bytes); the file layer's
loop to its chunk copies (files/rw.lean's call texts); poll's scan
to the scratch copies (files/pollscan.lean's call texts), and
sys_poll, sys_ppoll and poll_core (files/calls.c), which hand the
dispatcher's `p` and `a1` to every scan unchanged; and the file
layer's
staged write to vfs_copy_in_stage, whose body is proved
(syscall/ucopy.lean, stage_within) but not yet joined to the
dispatcher's write in ucopy_sites.lean (PLAN.md, the pipe's row);
the stage's frame being the caller's own and FRAME_SIZE bytes
(files/vfs.h); sys_futex's
word through proc/sys.c to the sleep queue's emitted wait
(scheduler/sleepq.c reads four bytes at the address it is given)
and, when the queue could not read it, to the HAL's read fault-in
for the same four bytes (uaccess_fault_in_read: no copy, a page
fault's answer; PLAN.md, m5b);
the kept pointers, stored in the thread (clear_child_tid) and
written at its exit by copy_out_word with the stored value; that a
kernel buffer is the calling thread's own, mapped and as large as
the proof's `cap` (syscall/ucopy_prims.h, static asserts for the
sizes);
that the raw copies' model is the assembly's text
(arch/x86_64/INVARIANTS.md, "hal/uaccess_site.S"); and pointers the
primitives read from user memory and follow on their own, of which
there are none: every
pointer execve, writev or rt_sigreturn follows is read by a site
and checked by the dispatcher before the next site, and the
exit-time write of set_tid_address's word goes to the pointer the
dispatcher checked. One user address is outside the dispatcher
altogether: a signal's frame is written when a thread returns to
ring 3, not in a system call, at an address the kernel computes
from the interrupted stack pointer or the alternate stack. Its
placement and copy are emitted and proved
(arch/x86_64/hal/sigframe.lean -> sigframe.c: for any stack pointer
no subtraction wraps and the range copied is below that pointer,
at or below USER_TOP and inside the kernel buffer, `frame_within`;
ucopy_sites.lean, `frame_copy_out`, carries it through the copy);
the stack pointer handed to it is hal/signal.c's.

Every syscall terminates, in steps bounded by a constant plus the
sizes of its arguments, excluding named waits. This is the root
"kernel entries terminate" guarantee, restated for the entry type that
accepts user-chosen arguments.

Errors are Linux's. A syscall that fails returns a negative errno from
the set Linux would return for the same situation, as documented in
the ABI file. A syscall that succeeds returns what Linux would return.

Interruption is honest. A syscall that blocks in a named wait and is
interrupted by a signal either completes, or returns EINTR (or
restarts, per the Linux rules for that call), with the kernel state
consistent in each case. Today wait4 and nanosleep are the
interruptible waits: each returns EINTR when the thread has a signal
to take, having changed nothing, and nothing restarts (SA_RESTART is
accepted and not acted on: syscall/ABI.md).
