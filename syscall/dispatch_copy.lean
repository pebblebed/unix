-- Copyright 2026 Pebblebed Management Company, LLC.
import syscall.dispatch_step
import files.rw
import files.pollscan
import arch.x86_64.hal.uaccess_table

/-!
# syscall/dispatch_copy.lean

The dispatcher's site theorems carried through the copy. Proof-only;
nothing here emits C. syscall/dispatch.lean proves that every call
that touches user memory is reached with a range that is bounded and
inside the user half (`sites_checked`), and stops at the call: the
primitive is opaque. arch/x86_64/hal/uaccess.lean proves what the
primitive's two raw copies do with a range that is inside the user
half, and uaccess_table.lean that their faults are landed. This file
joins them: "the call is reached with a checked range" becomes "the
copy stays in the range".

## The sites

`sites` lists dispatch.lean's 199 sites, each with
the way its primitive copies (`fromUser`: through `uaccess_copy_in`;
`toUser`: through `uaccess_copy_out`) and the user range the
dispatcher's invariant gives it, `[base, base + len)`, as functions
of the CPU's locals at the call. A pointer that is kept for a later
write (set_tid_address's, clone's child tid) has four bytes when it
is not NULL and none when it is. `range_checked`: at a site, in any
state the invariant admits, the range ends at or below USER_TOP.

## The copy

`CopyIn base lim` says of the range `[base, lim)`: any copy in
`uaccess_copy_in(kbuf, u, len)` with `[u, u + len)` inside it and a
mapped kernel buffer, run on the machine of hal/uaccess.lean under
every choice of faults, in every state of the run

* has not panicked, and has taken at most `len + COPY_STEPS` steps;
* has read through its source pointer only inside `[base, lim)`,
  below USER_TOP: no kernel byte is taken as user data;
* has written only inside the kernel buffer, and changed no byte
  outside it;
* and, returned, has AC clear and `rax` the count not copied, the
  first `len - rax` bytes moved, with `rax = 0` or one landed fault
  at an address of the range.

`CopyOut base lim` is the same the other way: writes only inside
`[base, lim)`, below USER_TOP, reads only from the kernel buffer, no
byte changed outside `[u, u + len)`.

## What is proved

* `copies_stay`: in every reachable state of any number of CPUs
  running the dispatcher, a CPU at a site has `CopyIn` or `CopyOut`
  of that site's range, by its direction. `copies_stay_tso`: the
  same under x86-TSO.
* `read_chunks_stay`, `write_chunks_stay`: for the ranges handed to
  the file layer (read, readv, getdents64; write, writev), the
  chunk the emitted loop passes at its copy (files/rw.lean,
  `copy_out_within`, `copy_in_within`: `[p + i, p + i + got)` and
  `[p + i, p + i + k)`) is inside the site's range, so the chunk's
  copy has the same guarantee with nothing left to read between
  the dispatcher's check and the REP MOVSB but the two calls' text.
* `poll_in_stays`, `poll_out_stays`: for the pollfds handed to the
  scan (poll, ppoll), the pollfd the emitted scan copies in,
  `[q, q + 8)`, and the revents it copies out, `[q + 6, q + 8)`
  (files/pollscan.lean, `copy_in_within`, `copy_out_within`: `q =
  p + 8 i` with `i < nfds`), are inside the site's range when the
  scan's `nfds` is the dispatcher's `a1`.

## What is read, not proved

That each primitive's body asks the HAL only for copies inside the
range `sites` gives its site, in the direction it gives, into or out
of a kernel buffer of its own (the thread's scratch area, exec
buffer or chunk buffer, a local word; proc/sys.c, proc/exec.c,
files/vfs.c, hal/fpu.c, scheduler/sleepq.c): the string copies move
one byte at a time and stop at the NUL or at the site's bound, the word
copies move eight or four bytes, the scratch copies exactly the
length named; that is inspection of trusted C, as it was. That
`rw.lean`'s `p` and `n` are the dispatcher's at the call (the text
of `sys_read(a0, p, n, false)` and files/calls.c between them), and that
`pollscan.lean`'s `p` and `nfds` are the dispatcher's `p` and `a1`
(the text of `sys_poll(p, a1, a2)` and `sys_ppoll(p, a1, ...)`,
and files/calls.c's sys_poll, sys_ppoll and poll_core, which pass
both on unchanged to every scan). The machine
is one CPU's copy (uaccess.lean, "What is read"); the kept pointers'
writes happen at exit, not at the site, with the range the site
checked. The signal frame's copy out is outside the dispatcher
(arch/x86_64/hal/signal.c; syscall/INVARIANTS.md): `CopyOut` applies
to it once its range check is a theorem.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Syscall.DispatchCopy
open Model Syscall.Dispatch Arch.Uaccess

/-! ## The sites -/

/-- The way a site's primitive copies. -/
inductive Dir where
  | fromUser
  | toUser
  deriving DecidableEq, Repr

/-- A site: its pc, the way it copies, and its user range from the
CPU's locals at the call. -/
structure Site where
  pc : Nat
  dir : Dir
  base : Cpu → Nat
  len : Cpu → Nat

/-- dispatch.lean's sites, by pc, each with its primitive. -/
def sites : List Site := [
  ⟨siteWrite, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_write: the file layer's chunks (files/rw.lean)
  ⟨siteIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: writev's iov_base
  ⟨siteIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word: writev's iov_len
  ⟨siteWritevBuf, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_write: one iovec's range
  ⟨sitePath, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- exec_path: bytes to the NUL
  ⟨siteArgWord, .fromUser, fun c => c.l "v" + 8 * c.l "i", fun _ => 8⟩,  -- copy_in_word: an argv pointer
  ⟨siteArg, .fromUser, fun c => c.l "w", fun _ => 4096⟩,  -- exec_arg: bytes to the NUL
  ⟨siteEnvWord, .fromUser, fun c => c.l "e" + 8 * c.l "j", fun _ => 8⟩,  -- copy_in_word: an envp pointer
  ⟨siteEnv, .fromUser, fun c => c.l "w", fun _ => 4096⟩,  -- exec_env: bytes to the NUL
  ⟨siteWaitStatus, .toUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_out_word: wait4's status
  ⟨siteCloneCtid, .toUser, fun c => c.l "q", fun c => (if c.l "q" = 0 then 0 else 4)⟩,  -- sys_clone: the child's exit clears *ctid
  ⟨siteCloneTid, .toUser, fun c => c.l "p", fun _ => 4⟩,  -- clone_settid: the parent's tid word
  ⟨siteSigactionIn, .fromUser, fun c => c.l "p", fun _ => 32⟩,  -- copy_in_scratch
  ⟨siteSigactionOut, .toUser, fun c => c.l "q", fun _ => 32⟩,  -- copy_out_scratch
  ⟨siteSigmaskIn, .fromUser, fun c => c.l "p", fun _ => 8⟩,  -- copy_in_scratch
  ⟨siteSigmaskOut, .toUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_out_scratch
  ⟨siteRlimitIn, .fromUser, fun c => c.l "p", fun _ => 16⟩,  -- copy_in_scratch
  ⟨siteRlimitOut, .toUser, fun c => c.l "q", fun _ => 16⟩,  -- copy_out_scratch
  ⟨siteClock, .toUser, fun c => c.l "q", fun _ => 16⟩,  -- copy_out_scratch
  ⟨siteSleep, .fromUser, fun c => c.l "p", fun _ => 16⟩,  -- copy_in_scratch
  ⟨siteUname, .toUser, fun c => c.l "q", fun _ => 390⟩,  -- copy_out_scratch
  ⟨siteRandom, .toUser, fun c => c.l "p" + c.l "i", fun c => c.l "k"⟩,  -- copy_out_random: one chunk
  ⟨siteGetFs, .toUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_out_scratch
  ⟨siteTidAddress, .toUser, fun c => c.l "p", fun c => (if c.l "p" = 0 then 0 else 4)⟩,  -- sys_set_tid_address: exit clears *tidptr
  ⟨siteIoctlIn, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch
  ⟨siteIoctlOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch
  ⟨siteAltstackIn, .fromUser, fun c => c.l "p", fun _ => 24⟩,  -- copy_in_scratch
  ⟨siteAltstackOut, .toUser, fun c => c.l "q", fun _ => 24⟩,  -- copy_out_scratch
  ⟨siteSigreturnUc, .fromUser, fun c => c.l "p", fun _ => 304⟩,  -- copy_in_scratch
  ⟨siteSigreturnFp, .fromUser, fun c => c.l "w", fun _ => 512⟩,  -- copy_in_fpu
  ⟨siteFutexIn, .fromUser, fun c => c.l "p", fun _ => 16⟩,  -- copy_in_scratch: the timeout
  ⟨siteFutex, .fromUser, fun c => c.l "w", fun _ => 4⟩,  -- sys_futex: the word, read under the lock
  ⟨siteClockSleep, .fromUser, fun c => c.l "p", fun _ => 16⟩,  -- copy_in_scratch
  ⟨siteRead, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_read: the file layer's chunks
  ⟨siteRIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: readv's iov_base
  ⟨siteRIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word: readv's iov_len
  ⟨siteReadvBuf, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_read: one iovec's range
  ⟨sitePathOpen, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨sitePathOpenat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteFstatOut, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch
  ⟨sitePathStat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteStatOut, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch
  ⟨sitePathLstat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteLstatOut, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch
  ⟨sitePathFstatat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteFstatatOut, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch
  ⟨siteGetdents, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_getdents64: the file layer's chunks
  ⟨sitePathAccess, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨sitePathFaccessat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteGetcwdOut, .toUser, fun c => c.l "q", fun c => c.l "len"⟩,  -- copy_out_scratch
  ⟨sitePathChdir, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨sitePathReadlinkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteReadlinkatOut, .toUser, fun c => c.l "q", fun c => c.l "len"⟩,  -- copy_out_scratch
  ⟨sitePathReadlink, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in
  ⟨siteReadlinkOut, .toUser, fun c => c.l "q", fun c => c.l "len"⟩,  -- copy_out_scratch
  ⟨sitePipe2Out, .toUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_out_scratch
  ⟨sitePipeOut, .toUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_out_scratch
  ⟨sitePoll, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_poll: the scan's pollfds (files/pollscan.lean)
  ⟨siteSigsuspendIn, .fromUser, fun c => c.l "p", fun _ => 8⟩,  -- copy_in_scratch
  ⟨siteSelPairA, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: pselect6's set address
  ⟨siteSelPairB, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: its size
  ⟨siteSelTimeA, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: select's timeout
  ⟨siteSelTimeB, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word
  ⟨siteSelMask, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: pselect6's set, at the address read
  ⟨siteSelIn0, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch: a descriptor set
  ⟨siteSelIn1, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch
  ⟨siteSelIn2, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch
  ⟨siteSelOut0, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: a descriptor set back
  ⟨siteSelOut1, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch
  ⟨siteSelOut2, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch
  ⟨siteSelTimeOut, .toUser, fun c => c.l "q", fun _ => 16⟩,  -- copy_out_scratch: the time left
  ⟨sitePpTimeA, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: ppoll's timeout
  ⟨sitePpTimeB, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word
  ⟨sitePpMask, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: ppoll's set
  ⟨sitePpoll, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_ppoll: the scan's pollfds
  ⟨sitePpTimeOut, .toUser, fun c => c.l "q", fun _ => 16⟩,  -- copy_out_scratch: the time left
  ⟨siteAffinity, .toUser, fun c => c.l "q", fun c => c.l "n"⟩,  -- copy_out_scratch: the CPU mask
  ⟨siteEpCtlIn, .fromUser, fun c => c.l "p", fun _ => 12⟩,  -- copy_in_scratch: epoll_ctl's event
  ⟨siteEpMask, .fromUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_in_word: epoll_pwait's set
  ⟨siteGIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: a gathered writev's iov_base
  ⟨siteGIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word: its iov_len
  ⟨siteGatherIn, .fromUser, fun c => c.l "p" + c.l "i", fun c => c.l "k"⟩,  -- vfs_copy_in_chunk: one chunk gathered
  ⟨siteWaitRuStatus, .toUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_out_word: wait4's status, with a rusage
  ⟨siteWaitRu, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch: wait4's rusage
  ⟨siteGetrusage, .toUser, fun c => c.l "q", fun _ => 144⟩,  -- copy_out_scratch: getrusage's
  ⟨siteMountType, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- mount_type_in: copy_in_str, mount's type
  ⟨siteMountSrc, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: mount's source
  ⟨siteMountData, .fromUser, fun c => c.l "p", fun _ => 512⟩,  -- mount_data_in: copy_in_str, its data
  ⟨sitePathMount, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: mount's target
  ⟨sitePathUmount, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: umount2's target
  ⟨siteConnectIn, .fromUser, fun c => c.l "p", fun _ => 16⟩,  -- copy_in_scratch: connect's address
  ⟨sitePathUnlink, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: unlink's
  ⟨sitePathUnlinkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: unlinkat's
  ⟨siteSockpairOut, .toUser, fun c => c.l "q", fun _ => 8⟩,  -- copy_out_scratch: socketpair's two descriptors
  ⟨siteSendtoBuf, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_write: sendto's range
  ⟨siteRecvfromBuf, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_read: recvfrom's range
  ⟨siteSendmsgIn, .fromUser, fun c => c.l "p", fun _ => 56⟩,  -- copy_in_scratch: sendmsg's msghdr
  ⟨siteSendmsgName, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch: sendmsg's msg_name
  ⟨siteSendmsgCtl, .fromUser, fun c => c.l "p" + c.l "i", fun c => c.l "k"⟩,  -- sock_ctl_in: vfs_copy_in_chunk, one chunk
  ⟨siteSIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: sendmsg's iov_base
  ⟨siteSIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word: its iov_len
  ⟨siteSendmsgBuf, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_write: one iovec of sendmsg's
  ⟨siteSGIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: a gathered sendmsg's
  ⟨siteSGIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word
  ⟨siteSGatherIn, .fromUser, fun c => c.l "p" + c.l "i", fun c => c.l "k"⟩,  -- vfs_copy_in_chunk: one chunk gathered
  ⟨siteRecvmsgIn, .fromUser, fun c => c.l "p", fun _ => 56⟩,  -- copy_in_scratch: recvmsg's msghdr
  ⟨siteMIovBase, .fromUser, fun c => c.l "v" + 16 * c.l "j", fun _ => 8⟩,  -- copy_in_word: recvmsg's iov_base
  ⟨siteMIovLen, .fromUser, fun c => c.l "v" + 16 * c.l "j" + 8, fun _ => 8⟩,  -- copy_in_word: its iov_len
  ⟨siteRecvmsgBuf, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_read: one iovec of recvmsg's
  ⟨siteRecvmsgName, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: recvmsg's msg_name
  ⟨siteRecvmsgCtl, .toUser, fun c => c.l "p" + c.l "i", fun c => c.l "k"⟩,  -- sock_ctl_out: vfs_copy_out_chunk, one chunk
  ⟨siteRecvmsgOut, .toUser, fun c => c.l "q", fun _ => 56⟩,  -- copy_out_scratch: recvmsg's msghdr
  ⟨siteSockoptLenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: getsockopt's length
  ⟨siteSockoptOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: getsockopt's value
  ⟨siteSockoptLenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: getsockopt's length
  ⟨siteSetsockoptIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: setsockopt's value
  ⟨sitePathStatfs, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: statfs's path
  ⟨siteStatfsOut, .toUser, fun c => c.l "q", fun _ => 120⟩,  -- copy_out_scratch: statfs's
  ⟨siteFstatfsOut, .toUser, fun c => c.l "q", fun _ => 120⟩,  -- copy_out_scratch: fstatfs's
  ⟨sitePathChmod, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: chmod's
  ⟨sitePathFchmodat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: fchmodat's
  ⟨sitePathChown, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: chown's
  ⟨sitePathLchown, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: lchown's
  ⟨sitePathFchownat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: fchownat's
  ⟨siteUtimensIn, .fromUser, fun c => c.l "q", fun _ => 32⟩,  -- copy_in_scratch: utimensat's times
  ⟨sitePathUtimensat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: utimensat's
  ⟨sitePathTruncate, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path_in: truncate's
  ⟨sitePread, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_pread64: the file layer's chunks
  ⟨sitePwrite, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,   -- sys_pwrite64: the file layer's chunks
  ⟨sitePathMkdir, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathRmdir, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathMkdirat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Link, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path2_in: copy_in_str, the chunk buffer
  ⟨sitePathLink, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Symlink, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path2_in: copy_in_str, the chunk buffer
  ⟨sitePathSymlink, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Linkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path2_in: copy_in_str, the chunk buffer
  ⟨sitePathLinkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Symlinkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,  -- vfs_path2_in: copy_in_str, the chunk buffer
  ⟨sitePathSymlinkat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨siteBindIn, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch: bind's address
  ⟨siteSnameLenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: getsockname's length
  ⟨siteSnameOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: getsockname's address
  ⟨siteSnameLenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: getsockname's length
  ⟨sitePnameLenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: getpeername's length
  ⟨sitePnameOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: getpeername's address
  ⟨sitePnameLenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: getpeername's length
  ⟨siteSendtoName, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch: sendto's address
  ⟨siteSendtoNBuf, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_write: sendto's with an address
  ⟨siteRecvfromNBuf, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- sys_read: recvfrom's with an address
  ⟨siteRfromLenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: recvfrom's address length
  ⟨siteRfromName, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: recvfrom's source
  ⟨siteRfromLenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: recvfrom's address length
  ⟨siteDevnameIn, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_in_scratch: SO_BINDTODEVICE's name
  ⟨siteAcceptLenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: accept's address length
  ⟨siteAcceptOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: accept's address
  ⟨siteAcceptLenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: accept's address length
  ⟨siteAccept4LenIn, .fromUser, fun c => c.l "p", fun _ => 4⟩,  -- copy_in_scratch: accept4's address length
  ⟨siteAccept4Out, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,  -- copy_out_scratch: accept4's address
  ⟨siteAccept4LenOut, .toUser, fun c => c.l "q", fun _ => 4⟩,  -- copy_out_scratch: accept4's address length
  ⟨siteConnNameIn, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,
  ⟨sitePath2Rename, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathRename, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Renameat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathRenameat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Renameat2, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathRenameat2, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathChroot, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePath2Pivot, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathPivot, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathMknod, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨sitePathMknodat, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨siteLockIn, .fromUser, fun c => c.l "p", fun _ => 32⟩,
  ⟨siteLockOut, .toUser, fun c => c.l "q", fun _ => 32⟩,
  ⟨siteSysinfo, .toUser, fun c => c.l "q", fun _ => 112⟩,
  ⟨sitePathFaccessat2, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨siteTimerIn, .fromUser, fun c => c.l "p", fun _ => 32⟩,
  ⟨siteTimerOld, .toUser, fun c => c.l "q", fun _ => 32⟩,
  ⟨siteTimerGet, .toUser, fun c => c.l "q", fun _ => 32⟩,
  ⟨siteTime, .toUser, fun c => c.l "q", fun _ => 8⟩,
  ⟨siteTimeval, .toUser, fun c => c.l "q", fun _ => 16⟩,
  ⟨siteTimezone, .toUser, fun c => c.l "q", fun _ => 8⟩,
  ⟨sitePathStatx, .fromUser, fun c => c.l "p", fun _ => 256⟩,
  ⟨siteStatxOut, .toUser, fun c => c.l "q", fun _ => 256⟩,
  ⟨siteRangeSrcIn, .fromUser, fun c => c.l "p", fun _ => 8⟩,
  ⟨siteRangeDstIn, .fromUser, fun c => c.l "p", fun _ => 8⟩,
  ⟨siteRangeSrcOut, .toUser, fun c => c.l "q", fun _ => 8⟩,
  ⟨siteRangeDstOut, .toUser, fun c => c.l "q", fun _ => 8⟩,
  ⟨siteCloneArgs, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,
  ⟨siteClone3Ctid, .toUser, fun c => c.l "q", fun c => (if c.l "q" = 0 then 0 else 4)⟩,
  ⟨siteClone3Tid, .toUser, fun c => c.l "p", fun _ => 4⟩,
  ⟨siteNameIn, .fromUser, fun c => c.l "p", fun _ => 15⟩,
  ⟨siteNameOut, .toUser, fun c => c.l "q", fun _ => 16⟩,
  ⟨siteRealId, .toUser, fun c => c.l "p", fun _ => 4⟩,
  ⟨siteEffectiveId, .toUser, fun c => c.l "p", fun _ => 4⟩,
  ⟨siteSavedId, .toUser, fun c => c.l "p", fun _ => 4⟩,
  ⟨siteGroupsOut, .toUser, fun c => c.l "p", fun c => c.l "n"⟩,
  ⟨siteGroupsIn, .fromUser, fun c => c.l "p", fun c => c.l "n"⟩,
  ⟨sitePathCreat, .fromUser, fun c => c.l "p", fun _ => 256⟩
]

/-- Every site dispatch.lean names is in the table. -/
theorem sites_pcs : sites.map (·.pc) =
    [12, 27, 34, 42, 125, 131, 141, 156, 166, 191, 220, 222, 245, 252, 266, 273, 287, 294, 307, 318, 331, 350,
    371, 386, 410, 416, 445, 452, 463, 471, 496, 501, 514, 526, 539, 546, 554, 579, 590, 609, 620, 628, 641,
    649, 662, 670, 684, 703, 714, 734, 745, 764, 774, 797, 807, 824, 837, 849, 874, 894, 902, 919, 927, 948,
    966, 980, 994, 1009, 1016, 1023, 1031, 1047, 1055, 1076, 1092, 1095, 1110, 1132, 1158, 70, 77, 93, 1189,
    1196, 1211, 1226, 1238, 1250, 1260, 1274, 1291, 1303, 1314, 1327, 1344, 1356, 1365, 1375, 1395, 1426,
    1433, 1441, 1469, 1476, 1492, 1526, 1540, 1547, 1555, 1582, 1600, 1620, 1637, 1648, 1654, 1670, 1681,
    1689, 1704, 1715, 1729, 1740, 1754, 1765, 1778, 1788, 1804, 1819, 1827, 1837, 1848, 1859, 1870, 1876,
    1889, 1895, 1910, 1916, 1930, 1936, 1956, 1973, 1984, 1990, 2008, 2019, 2025, 2047, 2060, 2073, 2081,
    2092, 2098, 2121, 2141, 2152, 2158, 2182, 2193, 2199, 2226, 2240, 2246, 2259, 2265, 2280, 2286, 2327, 2338, 2344, 2357, 2368, 2303, 2313, 2384, 2399, 2414, 2425, 2438, 2462, 2475, 2487, 2501, 2514, 2534, 2545, 2559, 2571, 2602, 2623, 2625, 2642, 2655, 2709, 2719, 2729, 2747, 2765, 2449] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- At a site the invariant gives its range: it ends inside the user
half. A case a site, so its heartbeats grow with the table (past 120
sites the default ran out). -/
theorem range_checked {cpu : Cpu} (hc : InvCpu cpu) {σ : Site} (hσ : σ ∈ sites)
    (hpc : cpu.pc = σ.pc) : σ.base cpu + σ.len cpu ≤ USER_TOP := by
  simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteRealId, siteEffectiveId, siteSavedId, siteGroupsOut, siteGroupsIn, siteStatxOut] at hc
  simp only [sites, List.mem_cons, List.mem_nil_iff, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteRealId, siteEffectiveId, siteSavedId, siteGroupsOut, siteGroupsIn, siteStatxOut] at hpc
     simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self] at hc
     simp only [USER_TOP]
     first | omega | (split <;> omega))

/-! ## The copy -/

/-- A caller's kernel buffer: in the kernel half and mapped. -/
def KBuf (E : Env) (kbuf len : Nat) : Prop :=
  KERNEL_BASE ≤ kbuf ∧ ∀ a, kbuf ≤ a → a < kbuf + len → E.kmap a = true

/-- Every copy in of a range inside `[base, lim)` stays in it. -/
def CopyIn (base lim : Nat) : Prop :=
  ∀ (E : Env) (u len kbuf k : Nat) (m0 : Nat → Nat) (m m' : Machine),
    base ≤ u → u + len ≤ lim → KBuf E kbuf len →
    Entry copyIn len u kbuf m0 m → Run E image k m m' →
    m'.st ≠ .panicked ∧ k ≤ len + COPY_STEPS ∧
    (∀ a ∈ m'.rd, base ≤ a ∧ a < lim ∧ a < USER_TOP) ∧
    (∀ a ∈ m'.wr, kbuf ≤ a ∧ a < kbuf + len) ∧
    (∀ a, ¬ (kbuf ≤ a ∧ a < kbuf + len) → m'.mem a = m0 a) ∧
    (m'.st = .returned →
      m'.ac = false ∧ m'.rax ≤ len ∧ m'.mem = copied m0 u kbuf (len - m'.rax) ∧
      (m'.rax = 0 ∨ ∃ a, m'.faults = [a] ∧ base ≤ a ∧ a < lim))

/-- Every copy out to a range inside `[base, lim)` stays in it. -/
def CopyOut (base lim : Nat) : Prop :=
  ∀ (E : Env) (u len kbuf k : Nat) (m0 : Nat → Nat) (m m' : Machine),
    base ≤ u → u + len ≤ lim → KBuf E kbuf len →
    Entry copyOut len kbuf u m0 m → Run E image k m m' →
    m'.st ≠ .panicked ∧ k ≤ len + COPY_STEPS ∧
    (∀ a ∈ m'.wr, base ≤ a ∧ a < lim ∧ a < USER_TOP) ∧
    (∀ a ∈ m'.rd, kbuf ≤ a ∧ a < kbuf + len) ∧
    (∀ a, ¬ (u ≤ a ∧ a < u + len) → m'.mem a = m0 a) ∧
    (m'.st = .returned →
      m'.ac = false ∧ m'.rax ≤ len ∧ m'.mem = copied m0 kbuf u (len - m'.rax) ∧
      (m'.rax = 0 ∨ ∃ a, m'.faults = [a] ∧ base ≤ a ∧ a < lim))

theorem halves : USER_TOP ≤ KERNEL_BASE := by decide

/-- A range that ends inside the user half is one every copy in
stays in: uaccess.lean's theorems with the image's first routine. -/
theorem copyIn_of_checked {base lim : Nat} (h : lim ≤ USER_TOP) : CopyIn base lim := by
  intro E u len kbuf k m0 m m' hb hl hk he hr
  have hh := halves
  have P : Pre E u kbuf len := ⟨Or.inl (by omega), Or.inr hk, Or.inl (by have := hk.1; omega)⟩
  obtain ⟨h1, h2, h3, h4⟩ := copy_safe routine_in P he hr
  refine ⟨h1, copy_bounded routine_in P he hr, ?_, h3, h4, ?_⟩
  · intro a ha
    have := h2 a ha
    omega
  · intro hret
    obtain ⟨g1, g2, g3, g4⟩ := copy_returns routine_in P he hr hret
    refine ⟨g3, g1, g2, ?_⟩
    rcases g4 with ⟨g, _⟩ | ⟨g, a, gf, glt, ga⟩
    · exact Or.inl g
    · refine Or.inr ⟨a, gf, ?_⟩
      have := hk.1
      omega

/-- The same of a copy out, with the second routine. -/
theorem copyOut_of_checked {base lim : Nat} (h : lim ≤ USER_TOP) : CopyOut base lim := by
  intro E u len kbuf k m0 m m' hb hl hk he hr
  have hh := halves
  have P : Pre E kbuf u len := ⟨Or.inr hk, Or.inl (by omega), Or.inr (by have := hk.1; omega)⟩
  obtain ⟨h1, h2, h3, h4⟩ := copy_safe routine_out P he hr
  refine ⟨h1, copy_bounded routine_out P he hr, ?_, h2, h4, ?_⟩
  · intro a ha
    have := h3 a ha
    omega
  · intro hret
    obtain ⟨g1, g2, g3, g4⟩ := copy_returns routine_out P he hr hret
    refine ⟨g3, g1, g2, ?_⟩
    rcases g4 with ⟨g, _⟩ | ⟨g, a, gf, glt, ga⟩
    · exact Or.inl g
    · refine Or.inr ⟨a, gf, ?_⟩
      have := hk.1
      omega

/-- What a site's copy keeps, by the way it copies. -/
def Stays (σ : Site) (cpu : Cpu) : Prop :=
  match σ.dir with
  | .fromUser => CopyIn (σ.base cpu) (σ.base cpu + σ.len cpu)
  | .toUser => CopyOut (σ.base cpu) (σ.base cpu + σ.len cpu)

theorem stays_of_inv {cpu : Cpu} (hc : InvCpu cpu) {σ : Site} (hσ : σ ∈ sites)
    (hpc : cpu.pc = σ.pc) : Stays σ cpu := by
  have h := range_checked hc hσ hpc
  unfold Stays
  split
  · exact copyIn_of_checked h
  · exact copyOut_of_checked h

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, a CPU at a site
is about to make copies that stay in the site's range: every access
through the user pointer inside it and below USER_TOP, no panic,
the residue returned, whatever faults. -/
theorem copies_stay (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    {σ : Site} (hσ : σ ∈ sites) (hpc : (s.cpu c).pc = σ.pc) : Stays σ (s.cpu c) :=
  stays_of_inv (sites_checked n h c) hσ hpc

/-- The same under x86 total store order. -/
theorem copies_stay_tso (n : Nat) {S : SysT n} (h : ReachT prog (initT n) S) (c : Fin n)
    {σ : Site} (hσ : σ ∈ sites) (hpc : (S.cpu c).pc = σ.pc) : Stays σ (S.cpu c) :=
  stays_of_inv (sites_checked_tso n h c) hσ hpc

set_option maxRecDepth 100000 in
/-- The range a site hands to the file layer, from the invariant. -/
theorem file_range {cpu : Cpu} (hc : InvCpu cpu)
    (hpc : cpu.pc = siteRead ∨ cpu.pc = siteReadvBuf ∨ cpu.pc = siteGetdents ∨
           cpu.pc = siteWrite ∨ cpu.pc = siteWritevBuf ∨ cpu.pc = siteSendtoBuf ∨
           cpu.pc = siteSendmsgBuf ∨ cpu.pc = siteRecvfromBuf ∨ cpu.pc = siteRecvmsgBuf ∨
           cpu.pc = sitePread ∨ cpu.pc = sitePwrite ∨ cpu.pc = siteSendtoNBuf ∨ cpu.pc = siteRecvfromNBuf) :
    cpu.l "p" + cpu.l "n" ≤ USER_TOP := by
  simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteRealId, siteEffectiveId, siteSavedId, siteGroupsOut, siteGroupsIn, siteStatxOut] at hc hpc
  simp only [USER_TOP]
  rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc <;>
    (simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self] at hc
     omega)

/-- read, readv and getdents64 through the file layer: the chunk the
emitted loop copies out, `[p + i, p + i + got)` at files/rw.lean's
copy, is inside the range the dispatcher checked, for any state of
the loop run on the dispatcher's `n`; so its copy out stays in the
range. -/
theorem read_chunks_stay (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = siteRead ∨ (s.cpu c).pc = siteReadvBuf ∨ (s.cpu c).pc = siteGetdents ∨
           (s.cpu c).pc = siteRecvfromBuf ∨ (s.cpu c).pc = siteRecvmsgBuf ∨ (s.cpu c).pc = sitePread ∨
           (s.cpu c).pc = siteRecvfromNBuf)
    (n' : Nat) {r : Sys n'} (hr : Reach Files.RW.prog (init n') r) (c' : Fin n')
    (hs : (r.cpu c').pc = Files.RW.siteCopyOut)
    (hn : (r.cpu c').l "n" = (s.cpu c).l "n") :
    (s.cpu c).l "p" ≤ (s.cpu c).l "p" + (r.cpu c').l "i" ∧
    (s.cpu c).l "p" + (r.cpu c').l "i" + (r.cpu c').l "got" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
    CopyOut ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n") := by
  have h1 := Files.RW.copy_out_within n' hr c' hs
  have h2 := file_range (sites_checked n h c) (by rcases hpc with h | h | h | h | h | h | h <;> simp [h])
  exact ⟨by omega, by omega, copyOut_of_checked h2⟩

/-- write and writev through the file layer: the chunk copied in,
`[p + i, p + i + k)`, likewise. -/
theorem write_chunks_stay (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = siteWrite ∨ (s.cpu c).pc = siteWritevBuf ∨ (s.cpu c).pc = siteSendtoBuf ∨
           (s.cpu c).pc = siteSendmsgBuf ∨ (s.cpu c).pc = sitePwrite ∨ (s.cpu c).pc = siteSendtoNBuf)
    (n' : Nat) {r : Sys n'} (hr : Reach Files.RW.prog (init n') r) (c' : Fin n')
    (hs : (r.cpu c').pc = Files.RW.siteCopyIn)
    (hn : (r.cpu c').l "n" = (s.cpu c).l "n") :
    (s.cpu c).l "p" ≤ (s.cpu c).l "p" + (r.cpu c').l "i" ∧
    (s.cpu c).l "p" + (r.cpu c').l "i" + (r.cpu c').l "k" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
    CopyIn ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n") := by
  have h1 := Files.RW.copy_in_within n' hr c' hs
  have h2 := file_range (sites_checked n h c) (by rcases hpc with h | h | h | h | h | h <;> simp [h])
  exact ⟨by omega, by omega, copyIn_of_checked h2⟩

set_option maxRecDepth 100000 in
/-- The range a site hands to poll's scan, from the invariant: the
count is at most POLL_MAX_FDS, the range is the count's pollfds, and
it ends inside the user half. -/
theorem poll_range {cpu : Cpu} (hc : InvCpu cpu)
    (hpc : cpu.pc = sitePoll ∨ cpu.pc = sitePpoll) :
    cpu.l "a1" ≤ 1024 ∧ cpu.l "n" = cpu.l "a1" * 8 ∧ cpu.l "p" + cpu.l "n" ≤ USER_TOP := by
  simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteGIovBase, siteGIovLen, siteGatherIn, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteSendmsgName, siteRecvmsgName, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteRealId, siteEffectiveId, siteSavedId, siteGroupsOut, siteGroupsIn, siteStatxOut] at hc hpc
  simp only [USER_TOP]
  rcases hpc with hpc | hpc <;>
    (simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self] at hc
     omega)

/-- poll and ppoll through the scan: the pollfd the emitted scan
copies in, `[q, q + 8)` at files/pollscan.lean's copy, is inside the
range the dispatcher checked, for any state of the scan run on the
dispatcher's `p` and `a1`; so its copy in stays in the range. -/
theorem poll_in_stays (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = sitePoll ∨ (s.cpu c).pc = sitePpoll)
    (n' : Nat) {r : Sys n'} (hr : Reach Files.PollScan.prog (init n') r) (c' : Fin n')
    (hs : (r.cpu c').pc = Files.PollScan.siteCopyIn)
    (hp : (r.cpu c').l "p" = (s.cpu c).l "p") (hn : (r.cpu c').l "nfds" = (s.cpu c).l "a1") :
    (s.cpu c).l "p" ≤ (r.cpu c').l "q" ∧
    (r.cpu c').l "q" + 8 ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
    CopyIn ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n") := by
  have h1 := Files.PollScan.copy_in_within n' hr c' hs
  have h2 := poll_range (sites_checked n h c) hpc
  exact ⟨by omega, by omega, copyIn_of_checked h2.2.2⟩

/-- The revents the scan copies out, `[q + 6, q + 8)`, likewise. -/
theorem poll_out_stays (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = sitePoll ∨ (s.cpu c).pc = sitePpoll)
    (n' : Nat) {r : Sys n'} (hr : Reach Files.PollScan.prog (init n') r) (c' : Fin n')
    (hs : (r.cpu c').pc = Files.PollScan.siteCopyOut)
    (hp : (r.cpu c').l "p" = (s.cpu c).l "p") (hn : (r.cpu c').l "nfds" = (s.cpu c).l "a1") :
    (s.cpu c).l "p" ≤ (r.cpu c').l "q" + 6 ∧
    (r.cpu c').l "q" + 6 + 2 ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
    CopyOut ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n") := by
  have h1 := Files.PollScan.copy_out_within n' hr c' hs
  have h2 := poll_range (sites_checked n h c) hpc
  exact ⟨by omega, by omega, copyOut_of_checked h2.2.2⟩

/-- info: 'Syscall.DispatchCopy.copies_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copies_stay
/-- info: 'Syscall.DispatchCopy.copies_stay_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copies_stay_tso
/-- info: 'Syscall.DispatchCopy.read_chunks_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_chunks_stay
/-- info: 'Syscall.DispatchCopy.poll_in_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll_in_stays
/-- info: 'Syscall.DispatchCopy.poll_out_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll_out_stays

end Syscall.DispatchCopy
