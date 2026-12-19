-- Copyright 2026 Pebblebed Management Company, LLC.
import syscall.dispatch_copy
import syscall.ucopy
import arch.x86_64.hal.sigframe
import arch.x86_64.hal.uaccess_wrap

/-!
# syscall/ucopy_sites.lean

From a system call's arguments to the REP MOVSB. Proof-only; nothing
here emits C. Three theorems stood end to end with a gap between the
first two: syscall/dispatch.lean (a call that takes a user pointer is
reached with a checked range, `sites_checked`), then a primitive's
body, trusted, then arch/x86_64/hal/uaccess.lean (a copy of a range
inside the user half stays in it; syscall/dispatch_copy.lean's
`CopyIn` and `CopyOut`). syscall/ucopy.lean emits the bodies and
proves each asks only for copies inside the range its arguments name
(`copies_within`). This file joins the three.

## The table

`rows` pairs a site of the dispatcher with the copy call of the body
its primitive runs (a pc of ucopy.lean's program). This covers 180
of 199 sites. Of these, 122 call a body directly and 58 forward
through helpers, including sock_ctl_in and sock_ctl_out in
files/sockcall.c. `chunkRows` has 13 more, the ranges
handed to the file layer, whose chunk loop (files/rw.lean) calls a
chunk copy of ucopy.lean for each chunk, and `scanRows` two, the
pollfds handed to poll's scan (files/pollscan.lean), which calls
the scratch copies for each pollfd. `rows_cover`: every site of
the dispatcher is in one of the three or is one of four named in
`outside`; `rows_dir`: a site and its body copy the same way;
`site_calls` and `body_calls`: the text of the call at each site of
the dispatcher and of the bodies, computed from the statements.

## What is proved

* `prim_copy_in`, `prim_copy_out`: the dispatcher at a site of
  `rows`, in any reachable state; its primitive's body at its copy
  call, in any reachable state of ucopy.lean's program whose
  arguments are the site's (`Bound`: the body's base is the site's
  and its span at most the site's length). Then the copy the body
  asks for, `[u, u + len)`, is inside the site's range and below
  USER_TOP, `len` is at most the kernel buffer the call names, and
  the copy, run on the machine of hal/uaccess.lean from the HAL's
  entry with those `u` and `len` under every choice of faults, never
  panics, touches user memory only inside the site's range and the
  kernel only inside the buffer, ends within `len + COPY_STEPS` steps
  and returns the residue.
* `wrap_copy_out`: the same through the HAL's wrapper
  (arch/x86_64/hal/uaccess_wrap.lean), in any reachable state of
  its program: every raw copy it makes is given the three arguments
  it was (`args_kept`, `calls_eq`), so `SafeOut` covers each try
  whatever memory it starts from; a CPU at the raw call is making
  try `calls + 1`, at most UACCESS_COW_TRIES + 1, and one at the
  return has made between one and UACCESS_COW_TRIES + 1
  (`raw_calls_between`, from `WrapInv`, the wrapper's invariant with
  the loop's exit added); the result is the last try's residue
  (`result_is_last`). What the tries leave in memory together is
  PLAN.md's next grain. `wrap_copy_in`: the same of a copy in, a
  loop too since PLAN.md's m5b (`raw_in_calls_between`).
* `chunk_copy_out`, `chunk_copy_in`: the same through the file
  layer: the dispatcher at read's, readv's or getdents64's site (or
  write's, writev's), files/rw.lean's loop at its copy on the
  dispatcher's `n`, the chunk body at its call on the loop's
  `p + i` and count.
* `scan_copy_in`, `scan_copy_out`: the same through poll's scan:
  the dispatcher at poll's or ppoll's site, files/pollscan.lean's
  scan at its copy in (out) on the dispatcher's `p` and `a1`, the
  scratch body at its call on the scan's `q` and POLLFD_LEN (`q +
  POLLFD_REVENTS` and POLLFD_REVENTS_LEN).
* `frame_copy_out`: the signal frame, which no site of the
  dispatcher names: the emitted placement
  (arch/x86_64/hal/sigframe.lean) at its copy out, under any stack
  pointer, asks for a range below that pointer and inside the user
  half, and the copy is safe on the machine.

## What is read, not proved

* `Bound`: that a primitive's body runs with the arguments the
  dispatcher's call text passes. For most rows the text is the call
  of the emitted body itself (`copy_in_scratch(p, SIGACTION_LEN)`).
  For the rest a line or two of trusted C stands between and passes
  the pointer on unchanged with a constant bound: `vfs_path_in`
  (files/calls.c) to `exec_path`, `vfs_path2_in` to `copy_in_str`
  with EXEC_STR_MAX and the chunk buffer, `exec_arg` and `exec_env`
  (proc/exec.c, `pack_str`) to `copy_in_str` with EXEC_ARG_STR_MAX and a
  buffer of that many bytes; `mount_type_in` and `mount_data_in`
  (files/mountcall.c) to `copy_in_str` with EXEC_STR_MAX and the
  chunk buffer, and with SCRATCH_LEN and the scratch area;
  `prctl_name_in` (proc/sys.c) to `copy_in_str` with a bound of 15;
  `clone_settid` (proc/proc.c) to
  `copy_out_word`; `copy_in_fpu` (hal/fpu_image.c) to `fpu_image_in` with
  a buffer of FPSTATE_LEN bytes. syscall/INVARIANTS.md lists them.
* The four sites in `outside`: the futex word (`sys_futex` passes
  the pointer through proc/sys.c to scheduler/sleepq.c's emitted
  sleepq_sample for WAIT and CMP_REQUEUE. Both paths read four
  bytes at the original address, never at the destination);
  and the kept pointers (set_tid_address and both forms of clone, a tid
  word, stored in the thread and written at its exit by
  `copy_out_word`, an emitted body, with the stored value).
  `dispatch_copy.lean`'s `copies_stay` covers any copy inside their
  ranges; that the pointer arrives unchanged is inspection of the
  trusted C between.
* The kernel buffer being the thread's own and mapped (`KBuf`, a
  hypothesis here; syscall/ucopy_prims.h), and that the HAL's wrapper
  enters the raw routine with the three arguments it was given
  (`Entry`; arch/x86_64/INVARIANTS.md, hal/user.c), and that a
  body's `uaccess_copy_out((void *)u, buf, len)` is the wrapper
  entered with `dst = u`, `src = buf`, `n = len` (C's argument
  passing: the wrapper's program never writes the three).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Syscall.UcopySites
open Model Arch.Uaccess
open Syscall.Dispatch (sites_checked InvCpu)
open Syscall.DispatchCopy (CopyIn CopyOut KBuf Stays range_checked copies_stay)


/-! ## The table -/

/-- A dispatcher site's pc and the pc of its body's copy call. -/
def rows : List (Nat × Nat) := [
  (Dispatch.siteIovBase, Ucopy.siteWordIn),        -- copy_in_word
  (Dispatch.siteIovLen, Ucopy.siteWordIn),
  (Dispatch.sitePath, Ucopy.sitePath),             -- exec_path
  (Dispatch.siteArgWord, Ucopy.siteWordIn),
  (Dispatch.siteArg, Ucopy.siteStr),               -- exec_arg: pack_str, copy_in_str
  (Dispatch.siteEnvWord, Ucopy.siteWordIn),
  (Dispatch.siteEnv, Ucopy.siteStr),               -- exec_env: pack_str, copy_in_str
  (Dispatch.siteWaitStatus, Ucopy.siteWordOut),    -- copy_out_word
  (Dispatch.siteCloneTid, Ucopy.siteWordOut),      -- clone_settid: copy_out_word
  (Dispatch.siteSigactionIn, Ucopy.siteScratchIn),
  (Dispatch.siteSigactionOut, Ucopy.siteScratchOut),
  (Dispatch.siteSigmaskIn, Ucopy.siteScratchIn),
  (Dispatch.siteSigmaskOut, Ucopy.siteScratchOut),
  (Dispatch.siteRlimitIn, Ucopy.siteScratchIn),
  (Dispatch.siteRlimitOut, Ucopy.siteScratchOut),
  (Dispatch.siteClock, Ucopy.siteScratchOut),
  (Dispatch.siteSleep, Ucopy.siteScratchIn),
  (Dispatch.siteUname, Ucopy.siteScratchOut),
  (Dispatch.siteRandom, Ucopy.siteRandom),         -- copy_out_random
  (Dispatch.siteGetFs, Ucopy.siteScratchOut),
  (Dispatch.siteIoctlIn, Ucopy.siteScratchIn),
  (Dispatch.siteIoctlOut, Ucopy.siteScratchOut),
  (Dispatch.siteAltstackIn, Ucopy.siteScratchIn),
  (Dispatch.siteAltstackOut, Ucopy.siteScratchOut),
  (Dispatch.siteSigreturnUc, Ucopy.siteScratchIn),
  (Dispatch.siteSigreturnFp, Ucopy.siteImage),     -- copy_in_fpu: fpu_image_in
  (Dispatch.siteFutexIn, Ucopy.siteScratchIn),
  (Dispatch.siteClockSleep, Ucopy.siteScratchIn),
  (Dispatch.siteRIovBase, Ucopy.siteWordIn),
  (Dispatch.siteRIovLen, Ucopy.siteWordIn),
  (Dispatch.sitePathOpen, Ucopy.sitePath),         -- vfs_path_in: exec_path
  (Dispatch.sitePathOpenat, Ucopy.sitePath),
  (Dispatch.siteFstatOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathStat, Ucopy.sitePath),
  (Dispatch.siteStatOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathLstat, Ucopy.sitePath),
  (Dispatch.siteLstatOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathFstatat, Ucopy.sitePath),
  (Dispatch.siteFstatatOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathAccess, Ucopy.sitePath),
  (Dispatch.sitePathFaccessat, Ucopy.sitePath),
  (Dispatch.siteGetcwdOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathChdir, Ucopy.sitePath),
  (Dispatch.sitePathReadlinkat, Ucopy.sitePath),
  (Dispatch.siteReadlinkatOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathReadlink, Ucopy.sitePath),
  (Dispatch.siteReadlinkOut, Ucopy.siteScratchOut),
  (Dispatch.sitePipe2Out, Ucopy.siteScratchOut),
  (Dispatch.sitePipeOut, Ucopy.siteScratchOut),
  (Dispatch.siteSigsuspendIn, Ucopy.siteScratchIn),
  (Dispatch.siteSelPairA, Ucopy.siteWordIn),
  (Dispatch.siteSelPairB, Ucopy.siteWordIn),
  (Dispatch.siteSelTimeA, Ucopy.siteWordIn),
  (Dispatch.siteSelTimeB, Ucopy.siteWordIn),
  (Dispatch.siteSelMask, Ucopy.siteWordIn),
  (Dispatch.siteSelIn0, Ucopy.siteScratchIn),
  (Dispatch.siteSelIn1, Ucopy.siteScratchIn),
  (Dispatch.siteSelIn2, Ucopy.siteScratchIn),
  (Dispatch.siteSelOut0, Ucopy.siteScratchOut),
  (Dispatch.siteSelOut1, Ucopy.siteScratchOut),
  (Dispatch.siteSelOut2, Ucopy.siteScratchOut),
  (Dispatch.siteSelTimeOut, Ucopy.siteScratchOut),
  (Dispatch.sitePpTimeA, Ucopy.siteWordIn),
  (Dispatch.sitePpTimeB, Ucopy.siteWordIn),
  (Dispatch.sitePpMask, Ucopy.siteWordIn),
  (Dispatch.sitePpTimeOut, Ucopy.siteScratchOut),
  (Dispatch.siteAffinity, Ucopy.siteScratchOut),
  (Dispatch.siteEpCtlIn, Ucopy.siteScratchIn),
  (Dispatch.siteEpMask, Ucopy.siteWordIn),
  (Dispatch.siteGIovBase, Ucopy.siteWordIn),       -- copy_in_word: a gathered writev's iovec
  (Dispatch.siteGIovLen, Ucopy.siteWordIn),
  (Dispatch.siteGatherIn, Ucopy.siteChunkIn),      -- vfs_copy_in_chunk: one chunk gathered
  (Dispatch.siteWaitRuStatus, Ucopy.siteWordOut),  -- copy_out_word
  (Dispatch.siteWaitRu, Ucopy.siteScratchOut),
  (Dispatch.siteGetrusage, Ucopy.siteScratchOut),
  (Dispatch.siteMountType, Ucopy.siteStr),         -- mount_type_in: copy_in_str, the chunk buffer
  (Dispatch.siteMountSrc, Ucopy.sitePath),         -- vfs_path_in: exec_path
  (Dispatch.siteMountData, Ucopy.siteStr),         -- mount_data_in: copy_in_str, the scratch area
  (Dispatch.sitePathMount, Ucopy.sitePath),
  (Dispatch.sitePathUmount, Ucopy.sitePath),
  (Dispatch.siteConnectIn, Ucopy.siteScratchIn),
  (Dispatch.sitePathUnlink, Ucopy.sitePath),
  (Dispatch.sitePathUnlinkat, Ucopy.sitePath),
  (Dispatch.siteSockpairOut, Ucopy.siteScratchOut),
  (Dispatch.siteSendmsgIn, Ucopy.siteScratchIn),
  (Dispatch.siteSendmsgName, Ucopy.siteScratchIn),
  (Dispatch.siteSendmsgCtl, Ucopy.siteChunkIn),    -- sock_ctl_in: vfs_copy_in_chunk
  (Dispatch.siteSIovBase, Ucopy.siteWordIn),
  (Dispatch.siteSIovLen, Ucopy.siteWordIn),
  (Dispatch.siteSGIovBase, Ucopy.siteWordIn),
  (Dispatch.siteSGIovLen, Ucopy.siteWordIn),
  (Dispatch.siteSGatherIn, Ucopy.siteChunkIn),
  (Dispatch.siteRecvmsgIn, Ucopy.siteScratchIn),
  (Dispatch.siteRecvmsgName, Ucopy.siteScratchOut),
  (Dispatch.siteMIovBase, Ucopy.siteWordIn),
  (Dispatch.siteMIovLen, Ucopy.siteWordIn),
  (Dispatch.siteRecvmsgCtl, Ucopy.siteChunkOut),   -- sock_ctl_out: vfs_copy_out_chunk
  (Dispatch.siteRecvmsgOut, Ucopy.siteScratchOut),
  (Dispatch.siteSockoptLenIn, Ucopy.siteScratchIn),
  (Dispatch.siteSockoptOut, Ucopy.siteScratchOut),
  (Dispatch.siteSockoptLenOut, Ucopy.siteScratchOut),
  (Dispatch.siteSetsockoptIn, Ucopy.siteScratchIn),
  (Dispatch.sitePathStatfs, Ucopy.sitePath),
  (Dispatch.siteStatfsOut, Ucopy.siteScratchOut),
  (Dispatch.siteFstatfsOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathChmod, Ucopy.sitePath),
  (Dispatch.sitePathFchmodat, Ucopy.sitePath),
  (Dispatch.sitePathChown, Ucopy.sitePath),
  (Dispatch.sitePathLchown, Ucopy.sitePath),
  (Dispatch.sitePathFchownat, Ucopy.sitePath),
  (Dispatch.siteUtimensIn, Ucopy.siteScratchIn),
  (Dispatch.sitePathUtimensat, Ucopy.sitePath),
  (Dispatch.sitePathTruncate, Ucopy.sitePath),
  (Dispatch.sitePathMkdir, Ucopy.sitePath),
  (Dispatch.sitePathRmdir, Ucopy.sitePath),
  (Dispatch.sitePathMkdirat, Ucopy.sitePath),
  (Dispatch.sitePath2Link, Ucopy.siteStr),  -- vfs_path2_in: copy_in_str, the chunk buffer
  (Dispatch.sitePathLink, Ucopy.sitePath),
  (Dispatch.sitePath2Symlink, Ucopy.siteStr),  -- vfs_path2_in: copy_in_str, the chunk buffer
  (Dispatch.sitePathSymlink, Ucopy.sitePath),
  (Dispatch.sitePath2Linkat, Ucopy.siteStr),  -- vfs_path2_in: copy_in_str, the chunk buffer
  (Dispatch.sitePathLinkat, Ucopy.sitePath),
  (Dispatch.sitePath2Symlinkat, Ucopy.siteStr),  -- vfs_path2_in: copy_in_str, the chunk buffer
  (Dispatch.sitePathSymlinkat, Ucopy.sitePath),
  (Dispatch.siteBindIn, Ucopy.siteScratchIn),
  (Dispatch.siteSnameLenIn, Ucopy.siteScratchIn),
  (Dispatch.siteSnameOut, Ucopy.siteScratchOut),
  (Dispatch.siteSnameLenOut, Ucopy.siteScratchOut),
  (Dispatch.sitePnameLenIn, Ucopy.siteScratchIn),
  (Dispatch.sitePnameOut, Ucopy.siteScratchOut),
  (Dispatch.sitePnameLenOut, Ucopy.siteScratchOut),
  (Dispatch.siteSendtoName, Ucopy.siteScratchIn),
  (Dispatch.siteRfromLenIn, Ucopy.siteScratchIn),
  (Dispatch.siteRfromName, Ucopy.siteScratchOut),
  (Dispatch.siteRfromLenOut, Ucopy.siteScratchOut),
  (Dispatch.siteDevnameIn, Ucopy.siteScratchIn),
  (Dispatch.siteAcceptLenIn, Ucopy.siteScratchIn),
  (Dispatch.siteAcceptOut, Ucopy.siteScratchOut),
  (Dispatch.siteAcceptLenOut, Ucopy.siteScratchOut),
  (Dispatch.siteAccept4LenIn, Ucopy.siteScratchIn),
  (Dispatch.siteAccept4Out, Ucopy.siteScratchOut),
  (Dispatch.siteAccept4LenOut, Ucopy.siteScratchOut),
  (Dispatch.siteConnNameIn, Ucopy.siteScratchIn),
  (Dispatch.sitePath2Rename, Ucopy.siteStr),
  (Dispatch.sitePathRename, Ucopy.sitePath),
  (Dispatch.sitePath2Renameat, Ucopy.siteStr),
  (Dispatch.sitePathRenameat, Ucopy.sitePath),
  (Dispatch.sitePath2Renameat2, Ucopy.siteStr),
  (Dispatch.sitePathRenameat2, Ucopy.sitePath),
  (Dispatch.sitePathChroot, Ucopy.sitePath),
  (Dispatch.sitePath2Pivot, Ucopy.siteStr),
  (Dispatch.sitePathPivot, Ucopy.sitePath),
  (Dispatch.sitePathMknod, Ucopy.sitePath),
  (Dispatch.sitePathMknodat, Ucopy.sitePath),
  (Dispatch.siteLockIn, Ucopy.siteScratchIn),
  (Dispatch.siteLockOut, Ucopy.siteScratchOut),
  (Dispatch.siteSysinfo, Ucopy.siteScratchOut),
  (Dispatch.sitePathFaccessat2, Ucopy.sitePath),
  (Dispatch.siteTimerIn, Ucopy.siteScratchIn),
  (Dispatch.siteTimerOld, Ucopy.siteScratchOut),
  (Dispatch.siteTimerGet, Ucopy.siteScratchOut),
  (Dispatch.siteTime, Ucopy.siteScratchOut),
  (Dispatch.siteTimeval, Ucopy.siteScratchOut),
  (Dispatch.siteTimezone, Ucopy.siteScratchOut),
  (Dispatch.sitePathStatx, Ucopy.sitePath),
  (Dispatch.siteStatxOut, Ucopy.siteScratchOut),
  (Dispatch.siteRangeSrcIn, Ucopy.siteWordIn),
  (Dispatch.siteRangeDstIn, Ucopy.siteWordIn),
  (Dispatch.siteRangeSrcOut, Ucopy.siteScratchOut),
  (Dispatch.siteRangeDstOut, Ucopy.siteScratchOut),
  (Dispatch.siteCloneArgs, Ucopy.siteScratchIn),
  (Dispatch.siteClone3Tid, Ucopy.siteWordOut),
  (Dispatch.siteNameIn, Ucopy.siteStr),
  (Dispatch.siteRealId, Ucopy.siteWordOut),
  (Dispatch.siteEffectiveId, Ucopy.siteWordOut),
  (Dispatch.siteSavedId, Ucopy.siteWordOut),
  (Dispatch.siteGroupsOut, Ucopy.siteScratchOut),
  (Dispatch.siteGroupsIn, Ucopy.siteScratchIn),
  (Dispatch.siteNameOut, Ucopy.siteScratchOut),
  (Dispatch.sitePathCreat, Ucopy.sitePath)
]

/-- The sites whose range goes to the file layer, with the chunk
copy files/rw.lean's loop calls. -/
def chunkRows : List (Nat × Nat) := [
  (Dispatch.siteWrite, Ucopy.siteChunkIn),
  (Dispatch.siteWritevBuf, Ucopy.siteChunkIn),
  (Dispatch.siteRead, Ucopy.siteChunkOut),
  (Dispatch.siteReadvBuf, Ucopy.siteChunkOut),
  (Dispatch.siteGetdents, Ucopy.siteChunkOut),
  (Dispatch.siteSendtoBuf, Ucopy.siteChunkIn),
  (Dispatch.siteSendmsgBuf, Ucopy.siteChunkIn),
  (Dispatch.siteRecvfromBuf, Ucopy.siteChunkOut),
  (Dispatch.siteRecvmsgBuf, Ucopy.siteChunkOut),
  (Dispatch.sitePread, Ucopy.siteChunkOut),
  (Dispatch.sitePwrite, Ucopy.siteChunkIn),
  (Dispatch.siteSendtoNBuf, Ucopy.siteChunkIn),
  (Dispatch.siteRecvfromNBuf, Ucopy.siteChunkOut)
]

/-- The sites whose range goes to poll's scan, with the scratch copy
files/pollscan.lean's scan calls first for each pollfd (and then the
copy out, `scan_copy_out`). -/
def scanRows : List (Nat × Nat) := [
  (Dispatch.sitePoll, Ucopy.siteScratchIn),
  (Dispatch.sitePpoll, Ucopy.siteScratchIn)
]

/-- The sites whose copy is not made by a body of ucopy.lean called
from the site: the futex word (scheduler/sleepq.c) and the three kept
pointers. -/
def outside : List Nat :=
  [Dispatch.siteClone3Ctid, Dispatch.siteCloneCtid, Dispatch.siteTidAddress, Dispatch.siteFutex]

set_option maxRecDepth 100000 in
/-- Every site of the dispatcher is accounted for, once: the three
lists hold each of its pcs, hold nothing else, and are as long as
its list, which has no pc twice. -/
theorem rows_cover :
    let all := (rows ++ chunkRows ++ scanRows).map (·.1) ++ outside
    let pcs := DispatchCopy.sites.map (·.pc)
    (pcs.all fun pc => all.contains pc) = true ∧ (all.all fun pc => pcs.contains pc) = true ∧
    all.length = pcs.length := by
  decide

set_option maxRecDepth 100000 in
theorem rows_count : rows.length = 180 ∧ chunkRows.length = 13 ∧ scanRows.length = 2 ∧
    outside.length = 4 := by decide

def dirOf (d : DispatchCopy.Dir) : Ucopy.Dir :=
  match d with
  | .fromUser => .fromUser
  | .toUser => .toUser

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- A site and the body it is paired with copy the same way, and the
body's copy call is one of ucopy.lean's sites. -/
theorem rows_dir :
    ∀ r ∈ rows ++ chunkRows ++ scanRows,
      ∃ σ ∈ DispatchCopy.sites, ∃ τ ∈ Ucopy.sites,
        σ.pc = r.1 ∧ τ.pc = r.2 ∧ dirOf σ.dir = τ.dir := by
  decide

/-! ## The call at each site

A site's pc is where its call's body compiles to, so the text of the
call at a pc is computed from the statement, not read off a comment:
`callAt` walks a statement as `compileAt` does (model/Lang.lean:
`Stmt.size` is the length of what a statement compiles to) and lists
each call's text with its pc. -/

def callAt : Stmt → Nat → List (Nat × String)
  | .call t b, base => (base, t) :: callAt b base
  | .seq a b, base => callAt a base ++ callAt b (base + a.size)
  | .ite _ t e, base => callAt t (base + 1) ++ callAt e (base + 1 + t.size + 1)
  | .«while» _ b, base => callAt b (base + 1)
  | .ghost b, base | .block b, base => callAt b base
  | _, _ => []

/-- The dispatcher's call at each of its sites: what `rows` pairs
with a body is the callee named here (or, for `vfs_path_in`,
`exec_arg`, `exec_env`, `clone_settid` and `copy_in_fpu`, the line
of trusted C that hands on to it), and the arguments are the locals
`DispatchCopy.sites` builds the range from. A call that compiles to
no instruction shares the pc of the site after it: select's
`sys_select_get` and the `sys_time_left` before a copy out, which
fill the scratch area and are given no address. -/
theorem site_calls :
    ((callAt Syscall.Dispatch.test 0).filter fun x =>
      (DispatchCopy.sites.map (·.pc)).contains x.1) = [
  (12, "ret = sys_write(a0, p, n)"),
  (27, "left = copy_in_word(v + 16 * j, &w)"),
  (34, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (42, "ret = sys_write(a0, p, n)"),
  (70, "left = copy_in_word(v + 16 * j, &w)"),
  (77, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (93, "left = vfs_copy_in_chunk(p + i, k)"),
  (125, "left = exec_path(p)"),
  (131, "left = copy_in_word(v + 8 * i, &w)"),
  (141, "left = exec_arg(i, w)"),
  (156, "left = copy_in_word(e + 8 * j, &w)"),
  (166, "left = exec_env(j, w)"),
  (191, "left = copy_out_word(p, st)"),
  (220, "ret = sys_clone(a0, a1, a2, a3, a4)"),
  (222, "left = clone_settid(p, ret)"),
  (245, "left = copy_in_scratch(p, SIGACTION_LEN)"),
  (252, "left = copy_out_scratch(q, SIGACTION_LEN)"),
  (266, "left = copy_in_scratch(p, SIGSET_LEN)"),
  (273, "left = copy_out_scratch(q, SIGSET_LEN)"),
  (287, "left = copy_in_scratch(p, RLIMIT_LEN)"),
  (294, "left = copy_out_scratch(q, RLIMIT_LEN)"),
  (307, "left = copy_out_scratch(q, TIMESPEC_LEN)"),
  (318, "left = copy_in_scratch(p, TIMESPEC_LEN)"),
  (331, "left = copy_out_scratch(q, UTS_LEN)"),
  (350, "left = copy_out_random(p + i, k)"),
  (371, "left = copy_out_scratch(q, 8)"),
  (386, "ret = sys_set_tid_address(p)"),
  (410, "left = copy_in_scratch(p, n)"),
  (416, "left = copy_out_scratch(p, n)"),
  (445, "left = copy_in_scratch(p, STACK_T_LEN)"),
  (452, "left = copy_out_scratch(q, STACK_T_LEN)"),
  (463, "left = copy_in_scratch(p, SIGFRAME_UC_LEN)"),
  (471, "left = copy_in_fpu(w)"),
  (496, "left = copy_in_scratch(p, TIMESPEC_LEN)"),
  (501, "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5, w != a0)"),
  (514, "left = copy_in_scratch(p, TIMESPEC_LEN)"),
  (526, "ret = sys_read(a0, p, n, false)"),
  (539, "left = copy_in_word(v + 16 * j, &w)"),
  (546, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (554, "ret = sys_read(a0, p, n, true)"),
  (579, "left = vfs_path_in(p)"),
  (590, "left = vfs_path_in(p)"),
  (609, "left = copy_out_scratch(q, STAT_LEN)"),
  (620, "left = vfs_path_in(p)"),
  (628, "left = copy_out_scratch(q, STAT_LEN)"),
  (641, "left = vfs_path_in(p)"),
  (649, "left = copy_out_scratch(q, STAT_LEN)"),
  (662, "left = vfs_path_in(p)"),
  (670, "left = copy_out_scratch(q, STAT_LEN)"),
  (684, "ret = sys_getdents64(a0, p, n)"),
  (703, "left = vfs_path_in(p)"),
  (714, "left = vfs_path_in(p)"),
  (734, "left = copy_out_scratch(q, len)"),
  (745, "left = vfs_path_in(p)"),
  (764, "left = vfs_path_in(p)"),
  (774, "left = copy_out_scratch(q, len)"),
  (797, "left = vfs_path_in(p)"),
  (807, "left = copy_out_scratch(q, len)"),
  (824, "left = copy_out_scratch(q, 8)"),
  (837, "left = copy_out_scratch(q, 8)"),
  (849, "ret = sys_poll(p, a1, a2)"),
  (874, "left = copy_in_scratch(p, SIGSET_LEN)"),
  (894, "left = copy_in_word(q, &w)"),
  (902, "left = copy_in_word(q, &w)"),
  (919, "left = copy_in_word(q, &w)"),
  (927, "left = copy_in_word(q, &w)"),
  (948, "left = copy_in_word(q, &w)"),
  (966, "left = copy_in_scratch(p, n)"),
  (980, "left = copy_in_scratch(p, n)"),
  (994, "left = copy_in_scratch(p, n)"),
  (1009, "sys_select_get(0)"),
  (1009, "left = copy_out_scratch(p, n)"),
  (1016, "sys_select_get(1)"),
  (1016, "left = copy_out_scratch(p, n)"),
  (1023, "sys_select_get(2)"),
  (1023, "left = copy_out_scratch(p, n)"),
  (1031, "sys_time_left()"),
  (1031, "left = copy_out_scratch(q, TIMESPEC_LEN)"),
  (1047, "left = copy_in_word(q, &w)"),
  (1055, "left = copy_in_word(q, &w)"),
  (1076, "left = copy_in_word(q, &w)"),
  (1092, "ret = sys_ppoll(p, a1, a2 != 0, t0, t1, v != 0, m)"),
  (1095, "sys_time_left()"),
  (1095, "left = copy_out_scratch(q, TIMESPEC_LEN)"),
  (1110, "left = copy_out_scratch(q, n)"),
  (1132, "left = copy_in_scratch(p, EPOLL_EVENT_LEN)"),
  (1158, "left = copy_in_word(q, &w)"),
  (1189, "left = copy_out_word(p, st)"),
  (1196, "left = copy_out_scratch(q, RUSAGE_LEN)"),
  (1211, "left = copy_out_scratch(q, RUSAGE_LEN)"),
  (1226, "left = mount_type_in(p)"),
  (1238, "left = vfs_path_in(p)"),
  (1250, "left = mount_data_in(p)"),
  (1260, "left = vfs_path_in(p)"),
  (1274, "left = vfs_path_in(p)"),
  (1291, "left = copy_in_scratch(p, SOCKADDR_IN_LEN)"),
  (1303, "left = vfs_path_in(p)"),
  (1314, "left = vfs_path_in(p)"),
  (1327, "left = copy_out_scratch(q, 8)"),
  (1344, "ret = sys_write(a0, p, n)"),
  (1356, "ret = sys_read(a0, p, n, false)"),
  (1365, "left = copy_in_scratch(p, MSGHDR_LEN)"),
  (1375, "left = copy_in_scratch(p, n)"),
  (1395, "left = sock_ctl_in(p + i, k)"),
  (1426, "left = copy_in_word(v + 16 * j, &w)"),
  (1433, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (1441, "ret = sys_write(a0, p, n)"),
  (1469, "left = copy_in_word(v + 16 * j, &w)"),
  (1476, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (1492, "left = vfs_copy_in_chunk(p + i, k)"),
  (1526, "left = copy_in_scratch(p, MSGHDR_LEN)"),
  (1540, "left = copy_in_word(v + 16 * j, &w)"),
  (1547, "left = copy_in_word(v + 16 * j + 8, &w)"),
  (1555, "ret = sys_read(a0, p, n, false)"),
  (1582, "left = copy_out_scratch(p, n)"),
  (1600, "left = sock_ctl_out(p + i, k)"),
  (1620, "left = copy_out_scratch(q, MSGHDR_LEN)"),
  (1637, "left = copy_in_scratch(p, 4)"),
  (1648, "left = copy_out_scratch(p, n)"),
  (1654, "left = copy_out_scratch(q, 4)"),
  (1670, "left = copy_in_scratch(p, 4)"),
  (1681, "left = vfs_path_in(p)"),
  (1689, "left = copy_out_scratch(q, STATFS_LEN)"),
  (1704, "left = copy_out_scratch(q, STATFS_LEN)"),
  (1715, "left = vfs_path_in(p)"),
  (1729, "left = vfs_path_in(p)"),
  (1740, "left = vfs_path_in(p)"),
  (1754, "left = vfs_path_in(p)"),
  (1765, "left = vfs_path_in(p)"),
  (1778, "left = copy_in_scratch(q, UTIMENS_LEN)"),
  (1788, "left = vfs_path_in(p)"),
  (1804, "left = vfs_path_in(p)"),
  (1819, "ret = sys_pread64(a0, p, n, a3)"),
  (1827, "ret = sys_pwrite64(a0, p, n, a3)"),
  (1837, "left = vfs_path_in(p)"),
  (1848, "left = vfs_path_in(p)"),
  (1859, "left = vfs_path_in(p)"),
  (1870, "left = vfs_path2_in(p)"),
  (1876, "left = vfs_path_in(p)"),
  (1889, "left = vfs_path2_in(p)"),
  (1895, "left = vfs_path_in(p)"),
  (1910, "left = vfs_path2_in(p)"),
  (1916, "left = vfs_path_in(p)"),
  (1930, "left = vfs_path2_in(p)"),
  (1936, "left = vfs_path_in(p)"),
  (1956, "left = copy_in_scratch(p, n)"),
  (1973, "left = copy_in_scratch(p, 4)"),
  (1984, "left = copy_out_scratch(p, n)"),
  (1990, "left = copy_out_scratch(q, 4)"),
  (2008, "left = copy_in_scratch(p, 4)"),
  (2019, "left = copy_out_scratch(p, n)"),
  (2025, "left = copy_out_scratch(q, 4)"),
  (2047, "left = copy_in_scratch(p, n)"),
  (2060, "ret = sys_write(a0, p, n)"),
  (2073, "ret = sys_read(a0, p, n, false)"),
  (2081, "left = copy_in_scratch(p, 4)"),
  (2092, "left = copy_out_scratch(p, n)"),
  (2098, "left = copy_out_scratch(q, 4)"),
  (2121, "left = copy_in_scratch(p, n)"),
  (2141, "left = copy_in_scratch(p, 4)"),
  (2152, "left = copy_out_scratch(p, n)"),
  (2158, "left = copy_out_scratch(q, 4)"),
  (2182, "left = copy_in_scratch(p, 4)"),
  (2193, "left = copy_out_scratch(p, n)"),
  (2199, "left = copy_out_scratch(q, 4)"),
  (2226, "left = copy_in_scratch(p, n)"),
  (2240, "left = vfs_path2_in(p)"),
  (2246, "left = vfs_path_in(p)"),
  (2259, "left = vfs_path2_in(p)"),
  (2265, "left = vfs_path_in(p)"),
  (2280, "left = vfs_path2_in(p)"),
  (2286, "left = vfs_path_in(p)"),
  (2303, "left = copy_in_scratch(p, FLOCK_LEN)"),
  (2313, "left = copy_out_scratch(q, FLOCK_LEN)"),
  (2327, "left = vfs_path_in(p)"),
  (2338, "left = vfs_path2_in(p)"),
  (2344, "left = vfs_path_in(p)"),
  (2357, "left = vfs_path_in(p)"),
  (2368, "left = vfs_path_in(p)"),
  (2384, "left = copy_out_scratch(q, SYSINFO_LEN)"),
  (2399, "left = vfs_path_in(p)"),
  (2414, "left = copy_in_scratch(p, ITIMER_LEN)"),
  (2425, "left = copy_out_scratch(q, ITIMER_LEN)"),
  (2438, "left = copy_out_scratch(q, ITIMER_LEN)"),
  (2449, "left = vfs_path_in(p)"),
  (2462, "left = copy_out_scratch(q, 8)"),
  (2475, "left = copy_out_scratch(q, 16)"),
  (2487, "left = copy_out_scratch(q, 8)"),
  (2501, "left = vfs_path_in(p)"),
  (2514, "left = copy_out_scratch(q, 256)"),
  (2534, "left = copy_in_word(p, &w)"),
  (2545, "left = copy_in_word(p, &st)"),
  (2559, "left = copy_out_scratch(q, 8)"),
  (2571, "left = copy_out_scratch(q, 8)"),
  (2602, "left = copy_in_scratch(p, n)"),
  (2623, "ret = sys_clone(a0, a1, a2, a3, a4)"),
  (2625, "left = clone_settid(p, ret)"),
  (2642, "left = prctl_name_in(p)"),
  (2655, "left = copy_out_scratch(q, 16)"),
  (2709, "left = copy_out_word(p, st)"),
  (2719, "left = copy_out_word(p, st)"),
  (2729, "left = copy_out_word(p, st)"),
  (2747, "left = copy_out_scratch(p, n)"),
  (2765, "left = copy_in_scratch(p, n)")] := by
  decide +kernel

/-- The bodies' call at each of their sites: a copy routine, given
`u` and `len`, with the kernel buffer the site's `cap` is of. -/
theorem body_calls :
    ((callAt Syscall.Ucopy.test 0).filter fun x =>
      (Ucopy.sites.map (·.pc)).contains x.1) = [
  (11, "left = uaccess_copy_in(ucopy_scratch(), (const void *)u, len)"),
  (18, "left = uaccess_copy_out((void *)u, ucopy_scratch(), len)"),
  (25, "left = uaccess_file_in(ucopy_chunk(), (const void *)u, len)"),
  (32, "left = uaccess_file_out((void *)u, ucopy_chunk(), len)"),
  (39, "left = uaccess_copy_out((void *)u, ucopy_chunk(), len)"),
  (42, "left = uaccess_copy_in(w, (const void *)u, len)"),
  (49, "left = uaccess_copy_out((void *)u, &word, len)"),
  (56, "left = uaccess_copy_in(&dst[i], (const void *)u, len)"),
  (77, "left = uaccess_copy_in(&ucopy_path()[i], (const void *)u, len)"),
  (91, "left = uaccess_copy_in(img, (const void *)u, len)")] := by
  decide +kernel

/-! ## The join -/

/-- The body runs with the site's arguments: its base is the site's
and it was asked for no more than the site's length. -/
def Bound (σ : DispatchCopy.Site) (τ : Ucopy.Site) (d u : Cpu) : Prop :=
  τ.base u = σ.base d ∧ τ.span u ≤ σ.len d

/-- The copy a body asks for is inside the dispatcher's range. -/
theorem inside {σ : DispatchCopy.Site} {τ : Ucopy.Site} {d u : Cpu}
    (hd : InvCpu d) (hσ : σ ∈ DispatchCopy.sites) (hpc : d.pc = σ.pc)
    (hw : Ucopy.Within τ u) (hb : Bound σ τ d u) :
    σ.base d ≤ u.l "u" ∧ u.l "u" + u.l "len" ≤ σ.base d + σ.len d ∧
    u.l "u" + u.l "len" ≤ USER_TOP ∧ u.l "len" ≤ τ.cap := by
  have hr := range_checked hd hσ hpc
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨b1, b2⟩ := hb
  refine ⟨by omega, by omega, by omega, h3⟩

/-- What the machine's run of a copy in keeps (dispatch_copy.lean's
`CopyIn`, at one copy). -/
def SafeIn (base lim u len : Nat) : Prop :=
  ∀ (E : Env) (kbuf k : Nat) (m0 : Nat → Nat) (m m' : Machine),
    KBuf E kbuf len → Entry copyIn len u kbuf m0 m → Run E image k m m' →
    m'.st ≠ .panicked ∧ k ≤ len + COPY_STEPS ∧
    (∀ a ∈ m'.rd, base ≤ a ∧ a < lim ∧ a < USER_TOP) ∧
    (∀ a ∈ m'.wr, kbuf ≤ a ∧ a < kbuf + len) ∧
    (∀ a, ¬ (kbuf ≤ a ∧ a < kbuf + len) → m'.mem a = m0 a) ∧
    (m'.st = .returned →
      m'.ac = false ∧ m'.rax ≤ len ∧ m'.mem = copied m0 u kbuf (len - m'.rax) ∧
      (m'.rax = 0 ∨ ∃ a, m'.faults = [a] ∧ base ≤ a ∧ a < lim))

/-- The same of a copy out. -/
def SafeOut (base lim u len : Nat) : Prop :=
  ∀ (E : Env) (kbuf k : Nat) (m0 : Nat → Nat) (m m' : Machine),
    KBuf E kbuf len → Entry copyOut len kbuf u m0 m → Run E image k m m' →
    m'.st ≠ .panicked ∧ k ≤ len + COPY_STEPS ∧
    (∀ a ∈ m'.wr, base ≤ a ∧ a < lim ∧ a < USER_TOP) ∧
    (∀ a ∈ m'.rd, kbuf ≤ a ∧ a < kbuf + len) ∧
    (∀ a, ¬ (u ≤ a ∧ a < u + len) → m'.mem a = m0 a) ∧
    (m'.st = .returned →
      m'.ac = false ∧ m'.rax ≤ len ∧ m'.mem = copied m0 kbuf u (len - m'.rax) ∧
      (m'.rax = 0 ∨ ∃ a, m'.faults = [a] ∧ base ≤ a ∧ a < lim))

/-- A copy in: the dispatcher at a site that copies from user
memory, its body at its copy call with the site's arguments. The
copy asked for is inside the site's range and the kernel buffer, and
its run on the machine is safe. -/
theorem prim_copy_in (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    {σ : DispatchCopy.Site} (hσ : σ ∈ DispatchCopy.sites) (hpc : (s.cpu c).pc = σ.pc)
    (hdir : σ.dir = .fromUser)
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    {τ : Ucopy.Site} (hτ : τ ∈ Ucopy.sites) (hpc' : (r.cpu c').pc = τ.pc)
    (hb : Bound σ τ (s.cpu c) (r.cpu c')) :
    (σ.base (s.cpu c) ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ σ.base (s.cpu c) + σ.len (s.cpu c) ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ τ.cap) ∧
    SafeIn (σ.base (s.cpu c)) (σ.base (s.cpu c) + σ.len (s.cpu c))
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  have hin := inside (sites_checked n h c) hσ hpc (Ucopy.copies_within n' hr c' hτ hpc') hb
  refine ⟨hin, ?_⟩
  have hs := copies_stay n h c hσ hpc
  unfold Stays at hs
  rw [hdir] at hs
  intro E kbuf k m0 m m' hk he hrun
  exact hs E _ _ kbuf k m0 m m' hin.1 hin.2.1 hk he hrun

/-- A copy out, likewise. -/
theorem prim_copy_out (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    {σ : DispatchCopy.Site} (hσ : σ ∈ DispatchCopy.sites) (hpc : (s.cpu c).pc = σ.pc)
    (hdir : σ.dir = .toUser)
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    {τ : Ucopy.Site} (hτ : τ ∈ Ucopy.sites) (hpc' : (r.cpu c').pc = τ.pc)
    (hb : Bound σ τ (s.cpu c) (r.cpu c')) :
    (σ.base (s.cpu c) ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ σ.base (s.cpu c) + σ.len (s.cpu c) ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ τ.cap) ∧
    SafeOut (σ.base (s.cpu c)) (σ.base (s.cpu c) + σ.len (s.cpu c))
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  have hin := inside (sites_checked n h c) hσ hpc (Ucopy.copies_within n' hr c' hτ hpc') hb
  refine ⟨hin, ?_⟩
  have hs := copies_stay n h c hσ hpc
  unfold Stays at hs
  rw [hdir] at hs
  intro E kbuf k m0 m m' hk he hrun
  exact hs E _ _ kbuf k m0 m m' hin.1 hin.2.1 hk he hrun

/-! ## Through the wrapper

A body's `uaccess_copy_out(u, buf, len)` (`body_calls`) is not one
raw copy: hal/uaccess_wrap.lean's loop makes a raw copy and, after a
residue, asks vm to break the range's shares and copies again,
whole. `SafeOut` is of one raw copy from any memory, so it covers
each of them: what is shown here is that every try is a raw copy of
the same three arguments, that there are between one and
UACCESS_COW_TRIES + 1 of them, and that the body is answered the last
one's residue. -/

/-- The wrapper's bound on tries, the constant of its program. -/
def UACCESS_COW_TRIES : Nat := 4

theorem tries_eq : Arch.UaccessWrap.tries = .sym "UACCESS_COW_TRIES" UACCESS_COW_TRIES := rfl

/-- What each of the wrapper's loops keeps past
hal/uaccess_wrap.lean's `InvCpu`: `more` is 1 inside the loop until
a branch clears it, and the loop is left only with `more` cleared,
after a raw call. So at a copy's return at least one raw call was
made. The copy in's loop first, then the copy out's, seventeen pcs
on. -/
def WrapExit (c : Cpu) : Prop :=
  (c.pc = 3 → c.l "more" = 1) ∧
  (5 ≤ c.pc ∧ c.pc ≤ 16 ∧ c.pc ≠ 11 ∧ c.pc ≠ 15 → c.l "more" = 1) ∧
  (c.pc = 4 ∨ c.pc = 17 → c.l "more" ≠ 1 → 1 ≤ c.l "calls") ∧
  (c.pc = 18 → 1 ≤ c.l "calls") ∧
  (c.pc = 20 → c.l "more" = 1) ∧
  (22 ≤ c.pc ∧ c.pc ≤ 33 ∧ c.pc ≠ 28 ∧ c.pc ≠ 32 → c.l "more" = 1) ∧
  (c.pc = 21 ∨ c.pc = 34 → c.l "more" ≠ 1 → 1 ≤ c.l "calls") ∧
  (c.pc = 35 → 1 ≤ c.l "calls")

def WrapInv (c : Cpu) : Prop := Arch.UaccessWrap.InvCpu c ∧ WrapExit c

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem wrapInv_step_cpu {n : Nat} (s : Sys n) (c : Fin n) (v : Nat) (h : ∀ c, WrapInv (s.cpu c)) :
    WrapInv ((step Arch.UaccessWrap.prog s c v).cpu c) := by
  have hi := h c
  by_cases hlt : (s.cpu c).pc < 36
  · pc_cases (s.cpu c).pc : 36 with hp
    all_goals first
      | (exfalso; omega)
      | (simp only [WrapInv, Arch.UaccessWrap.InvCpu, WrapExit, hp, Nat.reduceLeDiff, Nat.reduceEqDiff,
                    true_and, and_true, false_and, and_false, true_implies, false_implies,
                    implies_true, and_self, or_false, false_or, or_true, true_or] at hi
         simp only [step, Arch.UaccessWrap.prog_eq, hp, List.getElem?_cons_succ,
                    List.getElem?_cons_zero, execInstr, Cond.eval, Bool.and_eq_true,
                    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, upd_same]
         (try split)
           <;> (try simp only [WrapInv, Arch.UaccessWrap.InvCpu, WrapExit, Nat.reduceAdd,
                               Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                               and_false, true_implies, false_implies, implies_true, and_self,
                               or_false, false_or, or_true, true_or])
           <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                               true_and, not_or] at *)
           <;> (try split)
           <;> omega)
  · step_halted Arch.UaccessWrap.prog Arch.UaccessWrap.prog_eq hi (s.cpu c).pc

theorem wrapInv_reach (n : Nat) {s : Sys n} (h : Reach Arch.UaccessWrap.prog (init n) s) (c : Fin n) :
    WrapInv (s.cpu c) := by
  refine Reach.inv (P := fun s => ∀ c, WrapInv (s.cpu c)) ?_ ?_ h c
  · intro c; simp [WrapInv, Arch.UaccessWrap.InvCpu, WrapExit, init]
  · intro s k v hs c
    by_cases hck : c = k
    · rw [hck]; exact wrapInv_step_cpu s k v hs
    · rw [Arch.UaccessWrap.step_other s k c v hck]; exact hs c

/-- At the copy out's return, between one and UACCESS_COW_TRIES + 1
raw calls were made in this copy. -/
theorem raw_calls_between (n : Nat) {s : Sys n} (h : Reach Arch.UaccessWrap.prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = Arch.UaccessWrap.siteDone) :
    1 ≤ (s.cpu c).l "calls" ∧ (s.cpu c).l "calls" ≤ UACCESS_COW_TRIES + 1 := by
  have hw := wrapInv_reach n h c
  simp only [WrapInv, Arch.UaccessWrap.InvCpu, WrapExit, Arch.UaccessWrap.siteDone] at hw hp
  simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
             true_implies, false_implies, implies_true, and_self, or_false, false_or] at hw
  simp only [UACCESS_COW_TRIES]
  omega

/-- The same at the copy in's return. -/
theorem raw_in_calls_between (n : Nat) {s : Sys n} (h : Reach Arch.UaccessWrap.prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = Arch.UaccessWrap.siteInDone) :
    1 ≤ (s.cpu c).l "calls" ∧ (s.cpu c).l "calls" ≤ UACCESS_COW_TRIES + 1 := by
  have hw := wrapInv_reach n h c
  simp only [WrapInv, Arch.UaccessWrap.InvCpu, WrapExit, Arch.UaccessWrap.siteInDone] at hw hp
  simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
             true_implies, false_implies, implies_true, and_self, or_false, false_or] at hw
  simp only [UACCESS_COW_TRIES]
  omega

/-- A copy out through the wrapper: the dispatcher at a site that
copies to user memory, its body at its copy call with the site's
arguments, and the wrapper in any reachable state. The copy asked
for is inside the site's range and the kernel buffer (`prim_copy_out`);
the wrapper writes none of its three arguments and hands them, as
they came, to every raw call (`args_kept`, `calls_eq`); a CPU at the
raw call is making its try number `calls + 1`, at most
UACCESS_COW_TRIES + 1, and that try is a raw copy `SafeOut` covers,
whatever memory it starts from; at the return between one and
UACCESS_COW_TRIES + 1 tries were made; and the result, `left`, is
written by the raw calls alone (`result_is_last`), so the body is
answered the last try's residue. -/
theorem wrap_copy_out (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    {σ : DispatchCopy.Site} (hσ : σ ∈ DispatchCopy.sites) (hpc : (s.cpu c).pc = σ.pc)
    (hdir : σ.dir = .toUser)
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    {τ : Ucopy.Site} (hτ : τ ∈ Ucopy.sites) (hpc' : (r.cpu c').pc = τ.pc)
    (hb : Bound σ τ (s.cpu c) (r.cpu c'))
    (nw : Nat) {w : Sys nw} (hw : Reach Arch.UaccessWrap.prog (init nw) w) (cw : Fin nw) :
    (σ.base (s.cpu c) ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ σ.base (s.cpu c) + σ.len (s.cpu c) ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ τ.cap) ∧
    (∀ ins ∈ Arch.UaccessWrap.prog,
      "dst" ∉ Arch.UaccessWrap.written ins ∧ "src" ∉ Arch.UaccessWrap.written ins ∧
      "n" ∉ Arch.UaccessWrap.written ins) ∧
    (Arch.UaccessWrap.callTexts Arch.UaccessWrap.copyOutBody).head? = some Arch.UaccessWrap.rawOutCall ∧
    Arch.UaccessWrap.rawOutCall = "left = uaccess_copy_out_raw(dst, src, n)" ∧
    ((w.cpu cw).pc = Arch.UaccessWrap.siteRawOut →
      (w.cpu cw).l "calls" + 1 ≤ UACCESS_COW_TRIES + 1 ∧
      SafeOut (σ.base (s.cpu c)) (σ.base (s.cpu c) + σ.len (s.cpu c))
        ((r.cpu c').l "u") ((r.cpu c').l "len")) ∧
    ((w.cpu cw).pc = Arch.UaccessWrap.siteDone →
      1 ≤ (w.cpu cw).l "calls" ∧ (w.cpu cw).l "calls" ≤ UACCESS_COW_TRIES + 1) ∧
    (Arch.UaccessWrap.prog.zipIdx.filter fun x => (Arch.UaccessWrap.written x.1).contains "left").map (·.2) =
      [Arch.UaccessWrap.siteRawIn, Arch.UaccessWrap.siteRawOut] := by
  obtain ⟨hin, hsafe⟩ := prim_copy_out n h c hσ hpc hdir n' hr c' hτ hpc' hb
  have hcalls := Arch.UaccessWrap.calls_eq.2
  refine ⟨hin, Arch.UaccessWrap.args_kept, by rw [hcalls]; rfl, rfl, fun hp => ?_,
    raw_calls_between nw hw cw, Arch.UaccessWrap.result_is_last⟩
  refine ⟨?_, hsafe⟩
  have := (Arch.UaccessWrap.raw_calls_bounded nw hw cw).1 hp
  simp only [UACCESS_COW_TRIES]
  omega

/-- A copy in through the wrapper, since PLAN.md's m5b a loop too
(a page not yet touched has no present entry, and the kernel's read
of it is answered as a user's is): the same statement with the copy
in's raw call and `SafeIn`. Every try is a raw copy of the three
arguments as they came, at most UACCESS_COW_TRIES + 1 of them and at
least one, each reading user memory only inside the site's range and
writing the kernel only inside the buffer; the body is answered the
last try's residue. -/
theorem wrap_copy_in (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    {σ : DispatchCopy.Site} (hσ : σ ∈ DispatchCopy.sites) (hpc : (s.cpu c).pc = σ.pc)
    (hdir : σ.dir = .fromUser)
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    {τ : Ucopy.Site} (hτ : τ ∈ Ucopy.sites) (hpc' : (r.cpu c').pc = τ.pc)
    (hb : Bound σ τ (s.cpu c) (r.cpu c'))
    (nw : Nat) {w : Sys nw} (hw : Reach Arch.UaccessWrap.prog (init nw) w) (cw : Fin nw) :
    (σ.base (s.cpu c) ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ σ.base (s.cpu c) + σ.len (s.cpu c) ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ τ.cap) ∧
    (∀ ins ∈ Arch.UaccessWrap.prog,
      "dst" ∉ Arch.UaccessWrap.written ins ∧ "src" ∉ Arch.UaccessWrap.written ins ∧
      "n" ∉ Arch.UaccessWrap.written ins) ∧
    (Arch.UaccessWrap.callTexts Arch.UaccessWrap.copyInBody).head? = some Arch.UaccessWrap.rawInCall ∧
    Arch.UaccessWrap.rawInCall = "left = uaccess_copy_in_raw(dst, src, n)" ∧
    ((w.cpu cw).pc = Arch.UaccessWrap.siteRawIn →
      (w.cpu cw).l "calls" + 1 ≤ UACCESS_COW_TRIES + 1 ∧
      SafeIn (σ.base (s.cpu c)) (σ.base (s.cpu c) + σ.len (s.cpu c))
        ((r.cpu c').l "u") ((r.cpu c').l "len")) ∧
    ((w.cpu cw).pc = Arch.UaccessWrap.siteInDone →
      1 ≤ (w.cpu cw).l "calls" ∧ (w.cpu cw).l "calls" ≤ UACCESS_COW_TRIES + 1) ∧
    (Arch.UaccessWrap.prog.zipIdx.filter fun x => (Arch.UaccessWrap.written x.1).contains "left").map (·.2) =
      [Arch.UaccessWrap.siteRawIn, Arch.UaccessWrap.siteRawOut] := by
  obtain ⟨hin, hsafe⟩ := prim_copy_in n h c hσ hpc hdir n' hr c' hτ hpc' hb
  have hcalls := Arch.UaccessWrap.calls_eq.1
  refine ⟨hin, Arch.UaccessWrap.args_kept, by rw [hcalls]; rfl, rfl, fun hp => ?_,
    raw_in_calls_between nw hw cw, Arch.UaccessWrap.result_is_last⟩
  refine ⟨?_, hsafe⟩
  have := (Arch.UaccessWrap.raw_in_calls_bounded nw hw cw).1 hp
  simp only [UACCESS_COW_TRIES]
  omega

/-! ## Through the file layer -/

theorem chunk_out_site : (⟨Ucopy.siteChunkOut, .toUser, fun c => c.l "p", fun c => c.l "n", 256⟩ :
    Ucopy.Site) ∈ Ucopy.sites := by
  simp [Ucopy.sites]

theorem chunk_in_site : (⟨Ucopy.siteChunkIn, .fromUser, fun c => c.l "p", fun c => c.l "n", 256⟩ :
    Ucopy.Site) ∈ Ucopy.sites := by
  simp [Ucopy.sites]

/-- read, readv and getdents64, from the check to the copy: the
dispatcher at the site, files/rw.lean's loop at its copy out on the
dispatcher's `n`, the chunk body at its call on the loop's `p + i`
and `got`. The copy asked for is inside the dispatcher's range, at
most the chunk buffer, and safe on the machine. -/
theorem chunk_copy_out (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = Dispatch.siteRead ∨ (s.cpu c).pc = Dispatch.siteReadvBuf ∨
           (s.cpu c).pc = Dispatch.siteGetdents ∨ (s.cpu c).pc = Dispatch.siteRecvfromBuf ∨
           (s.cpu c).pc = Dispatch.siteRecvmsgBuf ∨ (s.cpu c).pc = Dispatch.sitePread ∨
           (s.cpu c).pc = Dispatch.siteRecvfromNBuf)
    (n₁ : Nat) {q : Sys n₁} (hq : Reach Files.RW.prog (init n₁) q) (c₁ : Fin n₁)
    (hs : (q.cpu c₁).pc = Files.RW.siteCopyOut)
    (hn : (q.cpu c₁).l "n" = (s.cpu c).l "n")
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    (hpc' : (r.cpu c').pc = Ucopy.siteChunkOut)
    (hp : (r.cpu c').l "p" = (s.cpu c).l "p" + (q.cpu c₁).l "i")
    (hg : (r.cpu c').l "n" = (q.cpu c₁).l "got") :
    ((s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ 256) ∧
    SafeOut ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n")
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  obtain ⟨g1, g2, g3⟩ := DispatchCopy.read_chunks_stay n h c hpc n₁ hq c₁ hs hn
  have hr0 := DispatchCopy.file_range (sites_checked n h c) (by rcases hpc with h | h | h | h | h | h | h <;> simp [h])
  obtain ⟨w1, w2, w3⟩ := Ucopy.copies_within n' hr c' chunk_out_site hpc'
  simp only at w1 w2 w3
  have hin : (s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
      (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" := by
    constructor <;> omega
  refine ⟨⟨hin.1, hin.2, by omega, w3⟩, ?_⟩
  intro E kbuf k m0 m m' hk he hrun
  exact g3 E _ _ kbuf k m0 m m' hin.1 hin.2 hk he hrun

/-- write and writev, likewise, with the loop's copy in and `k`. -/
theorem chunk_copy_in (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = Dispatch.siteWrite ∨ (s.cpu c).pc = Dispatch.siteWritevBuf ∨
           (s.cpu c).pc = Dispatch.siteSendtoBuf ∨ (s.cpu c).pc = Dispatch.siteSendmsgBuf ∨
           (s.cpu c).pc = Dispatch.sitePwrite ∨ (s.cpu c).pc = Dispatch.siteSendtoNBuf)
    (n₁ : Nat) {q : Sys n₁} (hq : Reach Files.RW.prog (init n₁) q) (c₁ : Fin n₁)
    (hs : (q.cpu c₁).pc = Files.RW.siteCopyIn)
    (hn : (q.cpu c₁).l "n" = (s.cpu c).l "n")
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    (hpc' : (r.cpu c').pc = Ucopy.siteChunkIn)
    (hp : (r.cpu c').l "p" = (s.cpu c).l "p" + (q.cpu c₁).l "i")
    (hg : (r.cpu c').l "n" = (q.cpu c₁).l "k") :
    ((s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ 256) ∧
    SafeIn ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n")
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  obtain ⟨g1, g2, g3⟩ := DispatchCopy.write_chunks_stay n h c hpc n₁ hq c₁ hs hn
  have hr0 := DispatchCopy.file_range (sites_checked n h c) (by rcases hpc with h | h | h | h | h | h <;> simp [h])
  obtain ⟨w1, w2, w3⟩ := Ucopy.copies_within n' hr c' chunk_in_site hpc'
  simp only at w1 w2 w3
  have hin : (s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
      (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" := by
    constructor <;> omega
  refine ⟨⟨hin.1, hin.2, by omega, w3⟩, ?_⟩
  intro E kbuf k m0 m m' hk he hrun
  exact g3 E _ _ kbuf k m0 m m' hin.1 hin.2 hk he hrun

/-! ## Through poll's scan -/

theorem scratch_in_site : (⟨Ucopy.siteScratchIn, .fromUser, fun c => c.l "p", fun c => c.l "n", 512⟩ :
    Ucopy.Site) ∈ Ucopy.sites := by
  simp [Ucopy.sites]

theorem scratch_out_site : (⟨Ucopy.siteScratchOut, .toUser, fun c => c.l "p", fun c => c.l "n", 512⟩ :
    Ucopy.Site) ∈ Ucopy.sites := by
  simp [Ucopy.sites]

/-- poll and ppoll, from the check to the copy of one pollfd: the
dispatcher at the site, files/pollscan.lean's scan at its copy in on
the dispatcher's `p` and `a1`, the scratch body at its call on the
scan's `q` and POLLFD_LEN. The copy asked for is inside the
dispatcher's range, at most the scratch area, and safe on the
machine. -/
theorem scan_copy_in (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = Dispatch.sitePoll ∨ (s.cpu c).pc = Dispatch.sitePpoll)
    (n₁ : Nat) {q : Sys n₁} (hq : Reach Files.PollScan.prog (init n₁) q) (c₁ : Fin n₁)
    (hs : (q.cpu c₁).pc = Files.PollScan.siteCopyIn)
    (hp₁ : (q.cpu c₁).l "p" = (s.cpu c).l "p") (hn : (q.cpu c₁).l "nfds" = (s.cpu c).l "a1")
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    (hpc' : (r.cpu c').pc = Ucopy.siteScratchIn)
    (hp : (r.cpu c').l "p" = (q.cpu c₁).l "q")
    (hg : (r.cpu c').l "n" = 8) :
    ((s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ 512) ∧
    SafeIn ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n")
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  obtain ⟨g1, g2, g3⟩ := DispatchCopy.poll_in_stays n h c hpc n₁ hq c₁ hs hp₁ hn
  have hr0 := DispatchCopy.poll_range (sites_checked n h c) hpc
  obtain ⟨w1, w2, w3⟩ := Ucopy.copies_within n' hr c' scratch_in_site hpc'
  simp only at w1 w2 w3
  have hin : (s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
      (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" := by
    constructor <;> omega
  refine ⟨⟨hin.1, hin.2, by omega, w3⟩, ?_⟩
  intro E kbuf k m0 m m' hk he hrun
  exact g3 E _ _ kbuf k m0 m m' hin.1 hin.2 hk he hrun

/-- The revents back, likewise, with the scan's copy out on `q + 6`
and POLLFD_REVENTS_LEN. -/
theorem scan_copy_out (n : Nat) {s : Sys n} (h : Reach Syscall.Dispatch.prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = Dispatch.sitePoll ∨ (s.cpu c).pc = Dispatch.sitePpoll)
    (n₁ : Nat) {q : Sys n₁} (hq : Reach Files.PollScan.prog (init n₁) q) (c₁ : Fin n₁)
    (hs : (q.cpu c₁).pc = Files.PollScan.siteCopyOut)
    (hp₁ : (q.cpu c₁).l "p" = (s.cpu c).l "p") (hn : (q.cpu c₁).l "nfds" = (s.cpu c).l "a1")
    (n' : Nat) {r : Sys n'} (hr : Reach Syscall.Ucopy.prog (init n') r) (c' : Fin n')
    (hpc' : (r.cpu c').pc = Ucopy.siteScratchOut)
    (hp : (r.cpu c').l "p" = (q.cpu c₁).l "q" + 6)
    (hg : (r.cpu c').l "n" = 2) :
    ((s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" ∧
     (r.cpu c').l "u" + (r.cpu c').l "len" ≤ USER_TOP ∧ (r.cpu c').l "len" ≤ 512) ∧
    SafeOut ((s.cpu c).l "p") ((s.cpu c).l "p" + (s.cpu c).l "n")
      ((r.cpu c').l "u") ((r.cpu c').l "len") := by
  obtain ⟨g1, g2, g3⟩ := DispatchCopy.poll_out_stays n h c hpc n₁ hq c₁ hs hp₁ hn
  have hr0 := DispatchCopy.poll_range (sites_checked n h c) hpc
  obtain ⟨w1, w2, w3⟩ := Ucopy.copies_within n' hr c' scratch_out_site hpc'
  simp only at w1 w2 w3
  have hin : (s.cpu c).l "p" ≤ (r.cpu c').l "u" ∧
      (r.cpu c').l "u" + (r.cpu c').l "len" ≤ (s.cpu c).l "p" + (s.cpu c).l "n" := by
    constructor <;> omega
  refine ⟨⟨hin.1, hin.2, by omega, w3⟩, ?_⟩
  intro E kbuf k m0 m m' hk he hrun
  exact g3 E _ _ kbuf k m0 m m' hin.1 hin.2 hk he hrun

/-! ## The signal frame

The one copy to a user address no system call names
(arch/x86_64/hal/sigframe.lean). -/

/-- A signal's frame, from any stack pointer to the copy: the
emitted placement at its copy out asks for a range below `sp`,
inside the user half and no longer than its buffer, and the copy,
run on the machine, is safe and writes user memory only inside that
range. -/
theorem frame_copy_out (n : Nat) {s : Sys n} (h : Reach Arch.Sigframe.prog (init n) s)
    (c : Fin n) (hs : (s.cpu c).pc = Arch.Sigframe.siteCopy) :
    ((s.cpu c).l "u" + (s.cpu c).l "len" ≤ (s.cpu c).l "sp" ∧
     (s.cpu c).l "u" + (s.cpu c).l "len" ≤ USER_TOP ∧
     (s.cpu c).l "len" ≤ Arch.Sigframe.SIGFRAME_MAX) ∧
    SafeOut ((s.cpu c).l "u") ((s.cpu c).l "u" + (s.cpu c).l "len")
      ((s.cpu c).l "u") ((s.cpu c).l "len") := by
  obtain ⟨f1, _, f3, f4, _⟩ := Arch.Sigframe.frame_within n h c hs
  have ht : Arch.Sigframe.USER_TOP = USER_TOP := by decide
  rw [ht] at f3
  refine ⟨⟨f1, f3, f4⟩, ?_⟩
  intro E kbuf k m0 m m' hk he hrun
  exact DispatchCopy.copyOut_of_checked f3 E _ _ kbuf k m0 m m' (Nat.le_refl _) (Nat.le_refl _)
    hk he hrun

/-- info: 'Syscall.UcopySites.prim_copy_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prim_copy_in
/-- info: 'Syscall.UcopySites.prim_copy_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prim_copy_out
/-- info: 'Syscall.UcopySites.raw_calls_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw_calls_between
/-- info: 'Syscall.UcopySites.wrap_copy_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrap_copy_out
/-- info: 'Syscall.UcopySites.chunk_copy_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chunk_copy_out
/-- info: 'Syscall.UcopySites.chunk_copy_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chunk_copy_in
/-- info: 'Syscall.UcopySites.frame_copy_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_copy_out

end Syscall.UcopySites
