-- Copyright 2026 Pebblebed Management Company, LLC.
import syscall.dispatch

/-!
# syscall/dispatch_step.lean

The second half of syscall/dispatch.lean's step theorem: its pc
windows from the cut on, `inv_step` (every window's), and the
theorems of the dispatcher's runs (`sites_checked`, the TSO form,
the named ranges, `calls_eq` and `prims_eq`). One module of the
fifty-seven windows peaked at 6.4 GB on two threads, past
lakefile.toml's 6 GB cap (HACKING.md, "Memory"); each window keeps
some 95 MB. syscall/regen_proof.py writes the windows of both files
and `inv_step`; the program, its invariant, `quiet` and the closers
are dispatch.lean's. What imports the dispatcher's theorems imports
this module; what wants the program alone imports dispatch.lean.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Syscall.Dispatch
open Model

variable {n : Nat}

/-- `USER_TOP`, as dispatch.lean's clauses write it (a local notation
there, so it is repeated here). -/
local notation "T" => (140737488355328 : Nat)

set_option maxRecDepth 100000 in
def text43 : { C : List Instr // (prog.drop 1376).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w43 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1376 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1408) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1376 .. 1408 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text43.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text43)

set_option maxRecDepth 100000 in
def text44 : { C : List Instr // (prog.drop 1408).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w44 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1408 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1440) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1408 .. 1440 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text44.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text44)

set_option maxRecDepth 100000 in
def text45 : { C : List Instr // (prog.drop 1440).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w45 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1440 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1472) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1440 .. 1472 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text45.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text45)

set_option maxRecDepth 100000 in
def text46 : { C : List Instr // (prog.drop 1472).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w46 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1472 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1504) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1472 .. 1504 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text46.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text46)

set_option maxRecDepth 100000 in
def text47 : { C : List Instr // (prog.drop 1504).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w47 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1504 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1536) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1504 .. 1536 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text47.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text47)

set_option maxRecDepth 100000 in
def text48 : { C : List Instr // (prog.drop 1536).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w48 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1536 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1568) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1536 .. 1568 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text48.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text48)

set_option maxRecDepth 100000 in
def text49 : { C : List Instr // (prog.drop 1568).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w49 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1568 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1600) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1568 .. 1600 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text49.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text49)

set_option maxRecDepth 100000 in
def text50 : { C : List Instr // (prog.drop 1600).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w50 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1600 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1632) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1600 .. 1632 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text50.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text50)

set_option maxRecDepth 100000 in
def text51 : { C : List Instr // (prog.drop 1632).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w51 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1632 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1664) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1632 .. 1664 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text51.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text51)

set_option maxRecDepth 100000 in
def text52 : { C : List Instr // (prog.drop 1664).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w52 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1664 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1696) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1664 .. 1696 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text52.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text52)

set_option maxRecDepth 100000 in
def text53 : { C : List Instr // (prog.drop 1696).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w53 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1696 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1728) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1696 .. 1728 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text53.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text53)

set_option maxRecDepth 100000 in
def text54 : { C : List Instr // (prog.drop 1728).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w54 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1728 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1760) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1728 .. 1760 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text54.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text54)

set_option maxRecDepth 100000 in
def text55 : { C : List Instr // (prog.drop 1760).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w55 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1760 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1792) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1760 .. 1792 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text55.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text55)

set_option maxRecDepth 100000 in
def text56 : { C : List Instr // (prog.drop 1792).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w56 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1792 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1824) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1792 .. 1824 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text56.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text56)

set_option maxRecDepth 100000 in
def text57 : { C : List Instr // (prog.drop 1824).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w57 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1824 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1856) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1824 .. 1856 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text57.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text57)

set_option maxRecDepth 100000 in
def text58 : { C : List Instr // (prog.drop 1856).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w58 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1856 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1888) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1856 .. 1888 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text58.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text58)

set_option maxRecDepth 100000 in
def text59 : { C : List Instr // (prog.drop 1888).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w59 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1888 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1920) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1888 .. 1920 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text59.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text59)

set_option maxRecDepth 100000 in
def text60 : { C : List Instr // (prog.drop 1920).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w60 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1920 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1952) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1920 .. 1952 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text60.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text60)

set_option maxRecDepth 100000 in
def text61 : { C : List Instr // (prog.drop 1952).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w61 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1952 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 1984) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1952 .. 1984 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text61.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text61)

set_option maxRecDepth 100000 in
def text62 : { C : List Instr // (prog.drop 1984).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w62 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 1984 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2016) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 1984 .. 2016 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text62.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text62)

set_option maxRecDepth 100000 in
def text63 : { C : List Instr // (prog.drop 2016).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w63 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2016 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2048) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2016 .. 2048 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text63.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text63)

set_option maxRecDepth 100000 in
def text64 : { C : List Instr // (prog.drop 2048).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w64 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2048 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2080) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2048 .. 2080 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text64.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text64)

set_option maxRecDepth 100000 in
def text65 : { C : List Instr // (prog.drop 2080).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w65 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2080 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2112) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2080 .. 2112 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text65.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text65)

set_option maxRecDepth 100000 in
def text66 : { C : List Instr // (prog.drop 2112).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w66 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2112 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2144) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2112 .. 2144 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text66.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text66)

set_option maxRecDepth 100000 in
def text67 : { C : List Instr // (prog.drop 2144).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w67 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2144 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2176) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2144 .. 2176 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text67.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text67)

set_option maxRecDepth 100000 in
def text68 : { C : List Instr // (prog.drop 2176).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w68 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2176 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2208) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2176 .. 2208 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text68.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text68)

set_option maxRecDepth 100000 in
def text69 : { C : List Instr // (prog.drop 2208).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w69 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2208 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2240) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2208 .. 2240 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text69.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text69)

set_option maxRecDepth 100000 in
def text70 : { C : List Instr // (prog.drop 2240).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w70 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2240 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2272) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2240 .. 2272 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text70.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text70)

set_option maxRecDepth 100000 in
def text71 : { C : List Instr // (prog.drop 2272).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w71 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2272 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2304) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2272 .. 2304 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text71.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text71)

set_option maxRecDepth 100000 in
def text72 : { C : List Instr // (prog.drop 2304).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w72 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2304 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2336) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2304 .. 2336 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text72.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text72)

set_option maxRecDepth 100000 in
def text73 : { C : List Instr // (prog.drop 2336).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w73 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2336 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2368) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2336 .. 2368 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text73.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text73)

set_option maxRecDepth 100000 in
def text74 : { C : List Instr // (prog.drop 2368).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w74 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2368 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2400) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2368 .. 2400 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text74.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text74)

set_option maxRecDepth 100000 in
def text75 : { C : List Instr // (prog.drop 2400).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w75 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2400 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2432) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2400 .. 2432 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text75.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text75)

set_option maxRecDepth 100000 in
def text76 : { C : List Instr // (prog.drop 2432).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w76 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2432 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2464) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2432 .. 2464 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text76.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text76)

set_option maxRecDepth 100000 in
def text77 : { C : List Instr // (prog.drop 2464).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w77 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2464 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2496) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2464 .. 2496 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text77.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text77)

set_option maxRecDepth 100000 in
def text78 : { C : List Instr // (prog.drop 2496).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w78 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2496 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2528) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2496 .. 2528 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text78.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text78)

set_option maxRecDepth 100000 in
def text79 : { C : List Instr // (prog.drop 2528).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w79 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2528 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2560) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2528 .. 2560 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text79.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text79)

set_option maxRecDepth 100000 in
def text80 : { C : List Instr // (prog.drop 2560).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w80 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2560 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2592) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2560 .. 2592 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text80.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text80)

set_option maxRecDepth 100000 in
def text81 : { C : List Instr // (prog.drop 2592).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w81 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2592 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2624) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2592 .. 2624 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text81.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text81)

set_option maxRecDepth 100000 in
def text82 : { C : List Instr // (prog.drop 2624).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w82 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2624 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2656) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2624 .. 2656 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text82.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text82)

set_option maxRecDepth 100000 in
def text83 : { C : List Instr // (prog.drop 2656).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w83 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2656 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2688) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2656 .. 2688 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text83.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text83)

set_option maxRecDepth 100000 in
def text84 : { C : List Instr // (prog.drop 2688).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w84 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2688 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2720) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2688 .. 2720 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text84.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text84)

set_option maxRecDepth 100000 in
def text85 : { C : List Instr // (prog.drop 2720).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w85 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2720 ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < 2752) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2720 .. 2752 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text85.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text85)

set_option maxRecDepth 100000 in
def text86 : { C : List Instr // (prog.drop 2752).take 32 = C } :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w86 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 2752 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 2752 .. 2777 with hp
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text86.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteTimerIn, siteTimerOld, siteTimerGet, siteSysinfo, siteUname, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteStatxOut, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteLockOut] at hi
       site_closer hp hi text86)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 32 ∨ (32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 64) ∨ (64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 96) ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 128) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 160) ∨ (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 192) ∨ (192 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 224) ∨ (224 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 256) ∨ (256 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 288) ∨ (288 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 320) ∨ (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 352) ∨ (352 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 384) ∨ (384 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 416) ∨ (416 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 448) ∨ (448 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 480) ∨ (480 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 512) ∨ (512 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 544) ∨ (544 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 576) ∨ (576 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 608) ∨ (608 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 640) ∨ (640 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 672) ∨ (672 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 704) ∨ (704 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 736) ∨ (736 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 768) ∨ (768 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 800) ∨ (800 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 832) ∨ (832 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 864) ∨ (864 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 896) ∨ (896 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 928) ∨ (928 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 960) ∨ (960 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 992) ∨ (992 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1024) ∨ (1024 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1056) ∨ (1056 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1088) ∨ (1088 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1120) ∨ (1120 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1152) ∨ (1152 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1184) ∨ (1184 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1216) ∨ (1216 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1248) ∨ (1248 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1280) ∨ (1280 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1312) ∨ (1312 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1344) ∨ (1344 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1376) ∨ (1376 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1408) ∨ (1408 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1440) ∨ (1440 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1472) ∨ (1472 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1504) ∨ (1504 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1536) ∨ (1536 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1568) ∨ (1568 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1600) ∨ (1600 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1632) ∨ (1632 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1664) ∨ (1664 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1696) ∨ (1696 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1728) ∨ (1728 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1760) ∨ (1760 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1792) ∨ (1792 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1824) ∨ (1824 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1856) ∨ (1856 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1888) ∨ (1888 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1920) ∨ (1920 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1952) ∨ (1952 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 1984) ∨ (1984 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2016) ∨ (2016 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2048) ∨ (2048 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2080) ∨ (2080 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2112) ∨ (2112 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2144) ∨ (2144 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2176) ∨ (2176 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2208) ∨ (2208 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2240) ∨ (2240 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2272) ∨ (2272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2304) ∨ (2304 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2336) ∨ (2336 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2368) ∨ (2368 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2400) ∨ (2400 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2432) ∨ (2432 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2464) ∨ (2464 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2496) ∨ (2496 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2528) ∨ (2528 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2560) ∨ (2560 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2592) ∨ (2592 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2624) ∨ (2624 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2656) ∨ (2656 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2688) ∨ (2688 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2720) ∨ (2720 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 2752) ∨ 2752 ≤ (s.cpu c).pc) with hw | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h h1 h2
    · exact inv_step_w2 s c v h h1 h2
    · exact inv_step_w3 s c v h h1 h2
    · exact inv_step_w4 s c v h h1 h2
    · exact inv_step_w5 s c v h h1 h2
    · exact inv_step_w6 s c v h h1 h2
    · exact inv_step_w7 s c v h h1 h2
    · exact inv_step_w8 s c v h h1 h2
    · exact inv_step_w9 s c v h h1 h2
    · exact inv_step_w10 s c v h h1 h2
    · exact inv_step_w11 s c v h h1 h2
    · exact inv_step_w12 s c v h h1 h2
    · exact inv_step_w13 s c v h h1 h2
    · exact inv_step_w14 s c v h h1 h2
    · exact inv_step_w15 s c v h h1 h2
    · exact inv_step_w16 s c v h h1 h2
    · exact inv_step_w17 s c v h h1 h2
    · exact inv_step_w18 s c v h h1 h2
    · exact inv_step_w19 s c v h h1 h2
    · exact inv_step_w20 s c v h h1 h2
    · exact inv_step_w21 s c v h h1 h2
    · exact inv_step_w22 s c v h h1 h2
    · exact inv_step_w23 s c v h h1 h2
    · exact inv_step_w24 s c v h h1 h2
    · exact inv_step_w25 s c v h h1 h2
    · exact inv_step_w26 s c v h h1 h2
    · exact inv_step_w27 s c v h h1 h2
    · exact inv_step_w28 s c v h h1 h2
    · exact inv_step_w29 s c v h h1 h2
    · exact inv_step_w30 s c v h h1 h2
    · exact inv_step_w31 s c v h h1 h2
    · exact inv_step_w32 s c v h h1 h2
    · exact inv_step_w33 s c v h h1 h2
    · exact inv_step_w34 s c v h h1 h2
    · exact inv_step_w35 s c v h h1 h2
    · exact inv_step_w36 s c v h h1 h2
    · exact inv_step_w37 s c v h h1 h2
    · exact inv_step_w38 s c v h h1 h2
    · exact inv_step_w39 s c v h h1 h2
    · exact inv_step_w40 s c v h h1 h2
    · exact inv_step_w41 s c v h h1 h2
    · exact inv_step_w42 s c v h h1 h2
    · exact inv_step_w43 s c v h h1 h2
    · exact inv_step_w44 s c v h h1 h2
    · exact inv_step_w45 s c v h h1 h2
    · exact inv_step_w46 s c v h h1 h2
    · exact inv_step_w47 s c v h h1 h2
    · exact inv_step_w48 s c v h h1 h2
    · exact inv_step_w49 s c v h h1 h2
    · exact inv_step_w50 s c v h h1 h2
    · exact inv_step_w51 s c v h h1 h2
    · exact inv_step_w52 s c v h h1 h2
    · exact inv_step_w53 s c v h h1 h2
    · exact inv_step_w54 s c v h h1 h2
    · exact inv_step_w55 s c v h h1 h2
    · exact inv_step_w56 s c v h h1 h2
    · exact inv_step_w57 s c v h h1 h2
    · exact inv_step_w58 s c v h h1 h2
    · exact inv_step_w59 s c v h h1 h2
    · exact inv_step_w60 s c v h h1 h2
    · exact inv_step_w61 s c v h h1 h2
    · exact inv_step_w62 s c v h h1 h2
    · exact inv_step_w63 s c v h h1 h2
    · exact inv_step_w64 s c v h h1 h2
    · exact inv_step_w65 s c v h h1 h2
    · exact inv_step_w66 s c v h h1 h2
    · exact inv_step_w67 s c v h h1 h2
    · exact inv_step_w68 s c v h h1 h2
    · exact inv_step_w69 s c v h h1 h2
    · exact inv_step_w70 s c v h h1 h2
    · exact inv_step_w71 s c v h h1 h2
    · exact inv_step_w72 s c v h h1 h2
    · exact inv_step_w73 s c v h h1 h2
    · exact inv_step_w74 s c v h h1 h2
    · exact inv_step_w75 s c v h h1 h2
    · exact inv_step_w76 s c v h h1 h2
    · exact inv_step_w77 s c v h h1 h2
    · exact inv_step_w78 s c v h h1 h2
    · exact inv_step_w79 s c v h h1 h2
    · exact inv_step_w80 s c v h h1 h2
    · exact inv_step_w81 s c v h h1 h2
    · exact inv_step_w82 s c v h h1 h2
    · exact inv_step_w83 s c v h h1 h2
    · exact inv_step_w84 s c v h h1 h2
    · exact inv_step_w85 s c v h h1 h2
    · exact inv_step_w86 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU satisfies
the invariant: at each user-access site the range it is about to pass
to the primitive is bounded and inside the user half. -/
theorem sites_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide +kernel

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem sites_checked_tso (n : Nat) {S : SysT n} (h : ReachT prog (initT n) S) (c : Fin n) :
    InvCpu (S.cpu c) :=
  sites_checked n (ReachT_storeFree prog_storeFree h).1 c

/-- Read one pc's facts out of the invariant: the clauses whose range
holds the pc, the rest reduced away. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| set_option maxRecDepth 100000 in (
      simp only [InvCpu, execRange, waitRange, sitePath, siteArgWord, siteArg, siteEnvWord, siteEnv, siteWaitStatus, siteSigactionIn, siteSigactionOut, siteSigmaskIn, siteSigmaskOut, siteRlimitIn, siteRlimitOut, siteClock, siteSleep, siteUname, siteSysinfo, siteTimerIn, siteTimerOld, siteTimerGet, siteRandom, siteGetFs, siteTidAddress, siteAltstackIn, siteAltstackOut, siteSigreturnUc, siteSigreturnFp, siteCloneCtid, siteCloneTid, siteClockSleep, siteFutexIn, siteFutex, siteWrite, siteIovBase, siteIovLen, siteWritevBuf, siteGIovBase, siteGIovLen, siteGatherIn, siteRead, siteRIovBase, siteRIovLen, siteReadvBuf, sitePathOpen, sitePathOpenat, siteFstatOut, sitePathStat, siteStatOut, sitePathLstat, siteLstatOut, sitePathFstatat, siteFstatatOut, siteGetdents, sitePathAccess, sitePathFaccessat, sitePathFaccessat2, siteGetcwdOut, sitePathChdir, sitePathReadlinkat, sitePathReadlink, siteReadlinkatOut, siteReadlinkOut, sitePipe2Out, sitePipeOut, siteIoctlIn, siteIoctlOut, sitePoll, siteSigsuspendIn, siteSelPairA, siteSelPairB, siteSelTimeA, siteSelTimeB, siteSelMask, siteSelIn0, siteSelIn1, siteSelIn2, siteSelOut0, siteSelOut1, siteSelOut2, siteSelTimeOut, sitePpTimeA, sitePpTimeB, sitePpMask, sitePpoll, sitePpTimeOut, siteAffinity, siteEpCtlIn, siteEpMask, siteWaitRuStatus, siteWaitRu, siteGetrusage, siteMountType, siteMountSrc, siteMountData, sitePathMount, sitePathUmount, siteConnectIn, sitePathUnlink, sitePathUnlinkat, siteSockpairOut, siteSendtoBuf, siteRecvfromBuf, siteSendmsgIn, siteSendmsgName, siteSendmsgCtl, siteSIovBase, siteSIovLen, siteSendmsgBuf, siteSGIovBase, siteSGIovLen, siteSGatherIn, siteRecvmsgIn, siteMIovBase, siteMIovLen, siteRecvmsgBuf, siteRecvmsgName, siteRecvmsgCtl, siteRecvmsgOut, siteSockoptLenIn, siteSockoptOut, siteSockoptLenOut, siteSetsockoptIn, sitePathStatfs, siteStatfsOut, siteFstatfsOut, sitePathChmod, sitePathFchmodat, sitePathChown, sitePathLchown, sitePathFchownat, siteUtimensIn, sitePathUtimensat, sitePathTruncate, sitePread, sitePwrite, sitePathMkdir, sitePathRmdir, sitePathMkdirat, sitePath2Link, sitePathLink, sitePath2Symlink, sitePathSymlink, sitePath2Linkat, sitePathLinkat, sitePath2Symlinkat, sitePathSymlinkat, siteBindIn, siteSnameLenIn, siteSnameOut, siteSnameLenOut, sitePnameLenIn, sitePnameOut, sitePnameLenOut, siteSendtoName, siteSendtoNBuf, siteRecvfromNBuf, siteRfromLenIn, siteRfromName, siteRfromLenOut, siteDevnameIn, siteAcceptLenIn, siteAcceptOut, siteAcceptLenOut, siteAccept4LenIn, siteAccept4Out, siteAccept4LenOut, siteConnNameIn, sitePath2Rename, sitePathRename, sitePath2Renameat, sitePathRenameat, sitePath2Renameat2, sitePathRenameat2, sitePathChroot, sitePath2Pivot, sitePathPivot, sitePathMknod, sitePathMknodat, sitePathCreat, siteLockIn, siteLockOut, siteTime, siteTimeval, siteTimezone, sitePathStatx, siteRangeSrcIn, siteRangeDstIn, siteRangeSrcOut, siteRangeDstOut, siteCloneArgs, siteClone3Ctid, siteClone3Tid, siteNameIn, siteNameOut, siteStatxOut] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- write's site: the range `[p, p + n)` handed to the file layer is
inside the user half; files/rw.lean's `copy_within` keeps every chunk
inside it. -/
theorem write_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteWrite) : (s.cpu c).l "p" + (s.cpu c).l "n" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- read's site, likewise. -/
theorem read_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteRead) : (s.cpu c).l "p" + (s.cpu c).l "n" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- getcwd's copy out: the length the primitive reported is inside the
checked range. -/
theorem getcwd_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteGetcwdOut) : (s.cpu c).l "q" + (s.cpu c).l "len" ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- readlinkat's and readlink's copy out: `len` bytes of the link's
text, `len` at most the size `n` and `n` at most SCRATCH_LEN, and
`[q, q + len)` inside the user half. -/
theorem readlink_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteReadlinkatOut ∨ (s.cpu c).pc = siteReadlinkOut) :
    (s.cpu c).l "q" + (s.cpu c).l "len" ≤ T ∧ (s.cpu c).l "len" ≤ (s.cpu c).l "n" ∧
      (s.cpu c).l "n" ≤ 512 := by
  have hc := sites_checked n h c
  rcases hs with hs | hs
  · at_site hc hs
  · at_site hc hs

/-- execve's argv read: the word at `v + 8 * i` is inside the user
half. -/
theorem argv_word_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteArgWord) :
    (s.cpu c).l "v" + 8 * (s.cpu c).l "i" + 8 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- A structure copy out: rt_sigaction's old disposition goes to a
pointer that is not NULL and has SIGACTION_LEN bytes inside the user
half. -/
theorem sigaction_out_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteSigactionOut) :
    (s.cpu c).l "q" ≠ 0 ∧ (s.cpu c).l "q" + 32 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- set_tid_address: the pointer the primitive keeps for the write at
exit is NULL or has four bytes inside the user half. -/
theorem tid_address_checked (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteTidAddress) :
    (s.cpu c).l "p" = 0 ∨ (s.cpu c).l "p" + 4 ≤ T := by
  have hc := sites_checked n h c
  at_site hc hs

/-- A record file's gather (`gather`): the append of each chunk
copied in lands inside the record stage, `[tot + i, tot + i + k)`
within the stage's room `rec`, which is at most RECORD_MSG_MAX, with
`k ≤ SYS_WRITE_MAX` (record_put's check, which the trusted glue makes
again against the room, never fails). -/
theorem record_put_inside (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 95) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "tot" + (s.cpu c).l "i" + (s.cpu c).l "k" ≤ (s.cpu c).l "rec" ∧
      (s.cpu c).l "rec" ≤ 65507 := by
  have hc := sites_checked n h c
  at_site hc hs

/-- The gather's one hand-over (`sys_write_record`, pc 113) is reached
only with `ok = 1`, which every failure of the gather (a vector word
or a chunk not copied, a range outside the user half, a total over
the room) clears: so a fault part-way hands nothing over, and what is
handed over is `tot` bytes, 1 to the room `rec`, at most
RECORD_MSG_MAX. -/
theorem record_write_whole (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 113) :
    (s.cpu c).l "ok" = 1 ∧ (s.cpu c).l "tot" ≠ 0 ∧ (s.cpu c).l "tot" ≤ (s.cpu c).l "rec" ∧
      (s.cpu c).l "rec" ≤ 65507 := by
  have hc := sites_checked n h c
  at_site hc hs

/-- The gather's shape, one pass over a listing from pc `p`: an
instruction in 65..114 goes only to 65..115; the one at 115 is
`record_done` and goes only to 116; any other goes into 65..115 only
from 62 to 65. -/
def gatherShape : List Instr → Nat → Bool
  | [], _ => true
  | ins :: rest, p =>
    (if 65 ≤ p ∧ p < 115 then (ins.nextPcs p).all fun q => decide (65 ≤ q ∧ q ≤ 115)
     else if p = 115 then decide (ins = .prim "record_done") && decide (ins.nextPcs p = [116])
     else (ins.nextPcs p).all fun q => !decide (65 ≤ q ∧ q ≤ 115) || decide (p = 62 ∧ q = 65))
    && gatherShape rest (p + 1)

/-- The record stage is given back exactly once on every path out of
the gather, a fact of the program's text (`gatherShape`).
`sys_fd_record`'s answer (pc 20) of a room, `1 ≤ rec ≤
RECORD_MSG_MAX`, is the one way into the gather's pcs 65..115 (from
the test at 62, `rec ≠ 0` there by the test at 21, `rec ≤
RECORD_MSG_MAX` by its own: the invariant's two clauses); no
instruction of 65..114 goes outside 65..115; pc 115 is
`record_done`, and it goes to 116, outside. So every run that takes
a stage and leaves the gather passes `record_done` once and once only
before it can take another; the answers 0 (no record file) and an
error (no stage held: ENOMEM) go to 22 and 63, never into the
gather. That each loop of the gather ends (at most WRITEV_IOV_MAX
iovecs of at most RECORD_MSG_MAX bytes) is not proved here. -/
theorem record_done_once :
    gatherShape prog 0 = true ∧
    prog[20]? = some (.choose "rec" (.lit 18446744073709551616)) ∧
    prog[62]? = some (.br (.lt (.sym "RECORD_MSG_MAX" 65507) (.var "rec")) 65) := by
  rw [prog_eq]; decide +kernel

/-- info: 'Syscall.Dispatch.sites_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sites_checked
/-- info: 'Syscall.Dispatch.sites_checked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sites_checked_tso

/-! ## The sites are the only ones

Syntactically: the texts of the calls in `dispatch`, so a reader can
see which calls there are, and that the sites above are the only calls
given a pointer; the others take numbers, and the primitives (`prim`)
take nothing. -/

/-- The call texts of a statement, in order. -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The primitive names of a statement, in order. -/
def primNames : Stmt → List String
  | .prim p => [p]
  | .seq a b => primNames a ++ primNames b
  | .ite _ t e => primNames t ++ primNames e
  | .«while» _ b | .ghost b | .block b | .call _ b => primNames b
  | _ => []

set_option maxRecDepth 100000 in
theorem calls_eq : callTexts dispatch =
    ["ret = sys_write(a0, p, n)", "rec = sys_fd_record(a0)", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_write(a0, p, n)",
    "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "left = vfs_copy_in_chunk(p + i, k)", "record_put(tot + i, k)", "ret = record_too_long()",
    "ret = sys_write_record(a0, tot)", "record_done()",
    "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = exec_path(p)",
    "left = copy_in_word(v + 8 * i, &w)", "left = exec_arg(i, w)", "left = copy_in_word(e + 8 * j, &w)",
    "left = exec_env(j, w)", "ret = sys_exec_image(argc, envc)", "ret = sys_wait4(a0, a2, a3, &st)",
    "left = copy_out_word(p, st)", "ret = sys_getpid()", "ret = sys_gettid()", "ret = sys_getppid()",
    "ret = sys_clone(a0, a1, a2, a3, a4)", "left = clone_settid(p, ret)", "ret = sys_fork()",
    "ret = sys_vfork()", "ret = sys_kill(a0, a1)", "left = copy_in_scratch(p, SIGACTION_LEN)",
    "ret = sys_rt_sigaction(a0, p != 0, q != 0, a3)", "left = copy_out_scratch(q, SIGACTION_LEN)",
    "left = copy_in_scratch(p, SIGSET_LEN)", "ret = sys_rt_sigprocmask(a0, p != 0, q != 0, a3)",
    "left = copy_out_scratch(q, SIGSET_LEN)", "left = copy_in_scratch(p, RLIMIT_LEN)",
    "ret = sys_prlimit64(a0, a1, p != 0, q != 0)", "left = copy_out_scratch(q, RLIMIT_LEN)",
    "ret = sys_clock_gettime(a0)", "left = copy_out_scratch(q, TIMESPEC_LEN)",
    "left = copy_in_scratch(p, TIMESPEC_LEN)", "ret = sys_nanosleep()", "ret = sys_uname()",
    "left = copy_out_scratch(q, UTS_LEN)", "left = copy_out_random(p + i, k)",
    "ret = sys_arch_prctl_get_fs()", "left = copy_out_scratch(q, 8)", "ret = sys_arch_prctl(a0, a1)",
    "ret = sys_set_tid_address(p)", "ret = sys_set_robust_list(a0, a1)", "ret = sys_brk(a0)",
    "ret = sys_mmap(a0, a1, a2, a3, a4, a5)", "ret = sys_munmap(a0, a1)", "ret = sys_madvise(a0, a1, a2, nr == SYS_msync)",
    "n = sys_ioctl_len(a1)", "ret = sys_ioctl(a0, a1, a2)", "left = copy_in_scratch(p, n)",
    "ret = sys_ioctl(a0, a1, a2)", "left = copy_out_scratch(p, n)", "ret = sys_sched_yield()",
    "ret = sys_getuid()", "ret = sys_geteuid()", "ret = sys_getgid()", "ret = sys_getegid()",
    "left = copy_in_scratch(p, STACK_T_LEN)", "ret = sys_sigaltstack(p != 0, q != 0)",
    "left = copy_out_scratch(q, STACK_T_LEN)", "p = sys_sigreturn_sp()",
    "left = copy_in_scratch(p, SIGFRAME_UC_LEN)", "ret = sys_sigreturn_fail()",
    "w = sys_sigreturn_fpstate()", "left = copy_in_fpu(w)", "ret = sys_sigreturn_fail()",
    "ret = sys_rt_sigreturn()", "ret = sys_sigreturn_fail()", "ret = sys_mprotect(a0, a1, a2)",
    "left = copy_in_scratch(p, TIMESPEC_LEN)", "ret = sys_futex(w, a1, a2, p != 0, a3, a4, a5, w != a0)",
    "ret = sys_tkill(a0, a1)",
    "ret = sys_tgkill(a0, a1, a2)", "left = copy_in_scratch(p, TIMESPEC_LEN)",
    "ret = sys_clock_nanosleep(a0, a1)", "ret = sys_read(a0, p, n, false)", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_read(a0, p, n, true)",
    "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "left = vfs_path_in(p)",
    "ret = sys_openat(AT_FDCWD, a1, a2)", "left = vfs_path_in(p)", "ret = sys_openat((int32_t)a0, a2, a3)",
    "ret = sys_close(a0)", "ret = sys_lseek(a0, a1, a2)", "ret = sys_fstat(a0)",
    "left = copy_out_scratch(q, STAT_LEN)", "left = vfs_path_in(p)", "ret = sys_stat(AT_FDCWD, 0)",
    "left = copy_out_scratch(q, STAT_LEN)", "left = vfs_path_in(p)",
    "ret = sys_stat(AT_FDCWD, AT_SYMLINK_NOFOLLOW)", "left = copy_out_scratch(q, STAT_LEN)",
    "left = vfs_path_in(p)", "ret = sys_stat((int32_t)a0, (uint32_t)a3)", "left = copy_out_scratch(q, STAT_LEN)",
    "ret = sys_getdents64(a0, p, n)", "ret = sys_dup(a0)", "ret = sys_dup2(a0, a1)",
    "ret = sys_dup3(a0, a1, a2)", "ret = sys_fcntl(a0, a1, a2)", "left = vfs_path_in(p)",
    "ret = sys_faccessat(AT_FDCWD, a1, 0)", "left = vfs_path_in(p)", "ret = sys_faccessat((int32_t)a0, a2, 0)",
    "left = sys_getcwd(n, &len)", "left = copy_out_scratch(q, len)", "left = vfs_path_in(p)",
    "ret = sys_chdir()", "left = vfs_path_in(p)", "len = sys_readlinkat((int32_t)a0)",
    "left = copy_out_scratch(q, len)", "left = vfs_path_in(p)", "len = sys_readlinkat(AT_FDCWD)",
    "left = copy_out_scratch(q, len)", "ret = sys_pipe2(a1)", "left = copy_out_scratch(q, 8)",
    "ret = sys_pipe2_abort()", "sys_pipe2_commit()", "ret = sys_pipe2(0)", "left = copy_out_scratch(q, 8)",
    "ret = sys_pipe2_abort()", "sys_pipe2_commit()", "ret = sys_poll(p, a1, a2)",
    "ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT)", "ret = sys_setpgid(a0, a1)",
    "ret = sys_getpgid(a0)", "ret = sys_getpgid(0)", "ret = sys_setsid()", "ret = sys_getsid(a0)",
    "ret = sys_pause()", "left = copy_in_scratch(p, SIGSET_LEN)", "ret = sys_rt_sigsuspend(a1)",
    "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)",
    "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)", "n = sys_select_len(a0)",
    "left = copy_in_scratch(p, n)", "sys_select_set(0)", "left = copy_in_scratch(p, n)", "sys_select_set(1)",
    "left = copy_in_scratch(p, n)", "sys_select_set(2)",
    "ret = sys_select(a0, a1 != 0, a2 != 0, a3 != 0, a4 != 0, t0, t1, nr == SYS_pselect6, v != 0, m)",
    "sys_select_get(0)", "left = copy_out_scratch(p, n)", "sys_select_get(1)",
    "left = copy_out_scratch(p, n)", "sys_select_get(2)", "left = copy_out_scratch(p, n)", "sys_time_left()",
    "left = copy_out_scratch(q, TIMESPEC_LEN)", "left = copy_in_word(q, &w)", "left = copy_in_word(q, &w)",
    "left = copy_in_word(q, &w)", "ret = sys_ppoll(p, a1, a2 != 0, t0, t1, v != 0, m)", "sys_time_left()",
    "left = copy_out_scratch(q, TIMESPEC_LEN)", "ret = a1 > POLL_MAX_FDS ? ERR(EINVAL) : ERR(EFAULT)",
    "ret = sys_sched_getaffinity(a0, a1)", "left = copy_out_scratch(q, n)", "ret = sys_eventfd2(a0, a1)",
    "ret = sys_epoll_create1(a0)", "left = copy_in_scratch(p, EPOLL_EVENT_LEN)",
    "ret = sys_epoll_ctl(a0, a1, a2, p != 0)", "left = copy_in_word(q, &w)",
    "ret = sys_epoll_pwait(a0, p, a2, c, a3, v != 0, m, true)",
    "ret = sys_epoll_pwait(a0, 0, a2, c, a3, v != 0, m, false)", "ret = sys_wait4(a0, a2, a3, &st)",
    "left = copy_out_word(p, st)", "left = copy_out_scratch(q, RUSAGE_LEN)", "ret = sys_getrusage(a0)",
    "left = copy_out_scratch(q, RUSAGE_LEN)", "left = mount_type_in(p)", "left = vfs_path_in(p)",
    "left = mount_data_in(p)", "left = vfs_path_in(p)", "ret = sys_mount(a0 != 0, a2 != 0, a3, a4 != 0)",
    "ret = sys_umount2_flags(a1)", "left = vfs_path_in(p)", "ret = sys_umount2(a1)",
    "ret = sys_socket(a0, a1, a2)", "left = copy_in_scratch(p, SOCKADDR_IN_LEN)",
    "ret = sys_connect(a0, p != 0, a2)", "left = vfs_path_in(p)", "ret = sys_unlink()",
    "left = vfs_path_in(p)", "ret = sys_unlinkat((int32_t)a0, a2)", "ret = sys_socketpair(a0, a1, a2)",
    "left = copy_out_scratch(q, 8)", "ret = sys_pipe2_abort()", "sys_pipe2_commit()",
    "ret = sys_shutdown(a0, a1)", "ret = sys_send_begin(a0, a3, a4, a5)", "ret = sys_write(a0, p, n)",
    "ret = sys_send_end(a0, a2, ret)", "ret = sys_recv_begin(a0, a3)", "ret = sys_read(a0, p, n, false)",
    "ret = sys_recv_end(ret)", "left = copy_in_scratch(p, MSGHDR_LEN)", "ret = sys_sendmsg_begin(a0, a2)",
    "n = sock_msg_namelen()", "p = sock_msg_name()", "left = copy_in_scratch(p, n)", "sys_send_name(n)",
    "n = sock_ctl_len()", "p = sock_ctl_ptr()", "left = sock_ctl_in(p + i, k)", "ret = sys_sendmsg_ctl(a0)",
    "v = sock_iov()", "c = sock_iovlen()", "rec = sys_fd_record(a0)", "left = copy_in_word(v + 16 * j, &w)",
    "left = copy_in_word(v + 16 * j + 8, &w)", "ret = sys_write(a0, p, n)",
    "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "left = vfs_copy_in_chunk(p + i, k)", "record_put(tot + i, k)", "ret = record_too_long()",
    "ret = sys_write_record(a0, tot)", "record_done()",
    "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)", "ret = sys_sendmsg_end(a0, ret)",
    "left = copy_in_scratch(p, MSGHDR_LEN)", "ret = sys_recvmsg_begin(a0, a2)", "v = sock_iov()",
    "c = sock_iovlen()", "left = copy_in_word(v + 16 * j, &w)", "left = copy_in_word(v + 16 * j + 8, &w)",
    "ret = sys_read(a0, p, n, false)", "ret = c > WRITEV_IOV_MAX ? ERR(EINVAL) : ERR(EFAULT)",
    "n = sock_msg_nameout()", "p = sock_msg_name()", "left = copy_out_scratch(p, n)",
    "n = sys_recvmsg_ctl(a0)", "p = sock_ctl_ptr()", "left = sock_ctl_out(p + i, k)",
    "left = copy_out_scratch(q, MSGHDR_LEN)", "ret = sys_recvmsg_end(ret)", "left = copy_in_scratch(p, 4)",
    "ret = sys_getsockopt(a0, a1, a2)", "n = sys_getsockopt_len()", "left = copy_out_scratch(p, n)",
    "sys_getsockopt_put()", "left = copy_out_scratch(q, 4)", "ret = sys_setsockopt(a0, a1, a2, 0)",
    "left = copy_in_scratch(p, 4)", "ret = sys_setsockopt(a0, a1, a2, 1)", "left = vfs_path_in(p)",
    "ret = sys_statfs(AT_FDCWD)", "left = copy_out_scratch(q, STATFS_LEN)", "ret = sys_fstatfs(a0)",
    "left = copy_out_scratch(q, STATFS_LEN)", "left = vfs_path_in(p)", "ret = sys_fchmodat(AT_FDCWD, a1)",
    "ret = sys_fchmod(a0, a1)", "left = vfs_path_in(p)", "ret = sys_fchmodat((int32_t)a0, a2)",
    "left = vfs_path_in(p)", "ret = sys_fchownat(AT_FDCWD, a1, a2, 0)", "ret = sys_fchown(a0, a1, a2)",
    "left = vfs_path_in(p)", "ret = sys_fchownat(AT_FDCWD, a1, a2, AT_SYMLINK_NOFOLLOW)",
    "left = vfs_path_in(p)", "ret = sys_fchownat((int32_t)a0, a2, a3, a4)", "left = copy_in_scratch(q, UTIMENS_LEN)",
    "ret = sys_utimensat((int32_t)a0, 0, q != 0, a3)", "left = vfs_path_in(p)",
    "ret = sys_utimensat((int32_t)a0, 1, q != 0, a3)", "ret = sys_umask(a0)", "left = vfs_path_in(p)",
    "ret = sys_truncate(a1)", "ret = sys_ftruncate(a0, a1)", "ret = sys_pread64(a0, p, n, a3)",
    "ret = sys_pwrite64(a0, p, n, a3)", "ret = sys_fsync(a0, nr == SYS_fdatasync)", "left = vfs_path_in(p)",
    "ret = sys_mkdir(a1)", "left = vfs_path_in(p)", "ret = sys_rmdir()", "left = vfs_path_in(p)",
    "ret = sys_mkdirat((int32_t)a0, a2)", "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_link()",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_symlink()", "ret = sys_linkat_flags(a4)",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_linkat((int32_t)a0, (int32_t)a2, a4)",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_symlinkat((int32_t)a1)", "ret = sock_fd_check(a0)",
    "n = sock_name_len(a2)", "ret = sys_bind(a0, n)", "left = copy_in_scratch(p, n)",
    "ret = sys_bind(a0, n)", "ret = sys_getname(a0, 0)", "left = copy_in_scratch(p, 4)",
    "e = sock_name_out()", "n = sock_name_n()", "left = copy_out_scratch(p, n)", "sock_name_put()",
    "left = copy_out_scratch(q, 4)", "ret = sys_getname(a0, 1)", "left = copy_in_scratch(p, 4)",
    "e = sock_name_out()", "n = sock_name_n()", "left = copy_out_scratch(p, n)", "sock_name_put()",
    "left = copy_out_scratch(q, 4)", "ret = sys_send_begin(a0, a3, a4, a5)", "n = sock_name_len(a5)",
    "sys_send_name(n)", "left = copy_in_scratch(p, n)", "sys_send_name(n)", "ret = sys_write(a0, p, n)",
    "ret = sys_send_end(a0, a2, ret)", "ret = sys_recv_begin(a0, a3)", "ret = sys_read(a0, p, n, false)",
    "left = copy_in_scratch(p, 4)", "e = sock_name_out()", "n = sock_name_n()",
    "left = copy_out_scratch(p, n)", "sock_name_put()", "left = copy_out_scratch(q, 4)",
    "ret = sys_recv_end(ret)", "n = sock_devname_len(a4)", "ret = sys_setsockopt_buf(a0, a1, a2, n)",
    "left = copy_in_scratch(p, n)", "ret = sys_setsockopt_buf(a0, a1, a2, n)",
    "ret = sys_listen(a0, a1)",
    "ret = sys_accept(a0, 0)",
    "left = copy_in_scratch(p, 4)",
    "e = sock_name_out()",
    "n = sock_name_n()",
    "left = copy_out_scratch(p, n)",
    "sock_name_put()",
    "left = copy_out_scratch(q, 4)",
    "ret = sys_accept_commit()",
    "sys_accept_abort()",
    "ret = sys_accept(a0, a3)",
    "left = copy_in_scratch(p, 4)",
    "e = sock_name_out()",
    "n = sock_name_n()",
    "left = copy_out_scratch(p, n)",
    "sock_name_put()",
    "left = copy_out_scratch(q, 4)",
    "ret = sys_accept_commit()",
    "sys_accept_abort()",
    "ret = sock_fd_check(a0)",
    "n = sock_name_len(a2)",
    "ret = sys_connect_name(a0, n)",
    "left = copy_in_scratch(p, n)",
    "ret = sys_connect_name(a0, n)",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_renameat2(AT_FDCWD, AT_FDCWD, 0)",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_renameat2((int32_t)a0, (int32_t)a2, 0)",
    "ret = sys_rename_flags(a4)", "left = vfs_path2_in(p)", "left = vfs_path_in(p)",
    "ret = sys_renameat2((int32_t)a0, (int32_t)a2, a4)", "ret = sys_flock(a0, a1)",
    "left = copy_in_scratch(p, FLOCK_LEN)", "ret = sys_fcntl_lock(a0, a1)",
    "left = copy_out_scratch(q, FLOCK_LEN)", "ret = sys_fchdir(a0)",
    "left = vfs_path_in(p)", "ret = sys_chroot()",
    "left = vfs_path2_in(p)", "left = vfs_path_in(p)", "ret = sys_pivot_root()",
    "left = vfs_path_in(p)", "ret = sys_mknodat(AT_FDCWD, a1)",
    "left = vfs_path_in(p)", "ret = sys_mknodat((int32_t)a0, a2)",
    "ret = sys_mremap(a0, a1, a2, a3, a4)",
    "ret = sys_sysinfo()", "left = copy_out_scratch(q, SYSINFO_LEN)",
    "ok = faccessat2_args_ok(a2, a3)", "left = vfs_path_in(p)", "ret = sys_faccessat((int32_t)a0, a2, a3)",
    "left = copy_in_scratch(p, ITIMER_LEN)", "ret = sys_setitimer(a0, p != 0)",
    "left = copy_out_scratch(q, ITIMER_LEN)", "ret = sys_getitimer(a0)",
    "left = copy_out_scratch(q, ITIMER_LEN)", "left = vfs_path_in(p)",
    "ret = sys_openat(AT_FDCWD, O_CREAT | O_WRONLY | O_TRUNC, a1)",
    "ret = sys_time()", "left = copy_out_scratch(q, 8)",
    "ret = sys_timeval()", "left = copy_out_scratch(q, 16)",
    "ret = sys_timezone()", "left = copy_out_scratch(q, 8)",
    "ret = statx_begin((int32_t)a0, a1 == 0, a2, a3)", "left = vfs_path_in(p)",
    "ret = sys_statx((int32_t)a0, a2, a3)", "left = copy_out_scratch(q, 256)",
    "ret = sys_fadvise64(a0, a1, a2, a3)",
    "ret = sys_sync_file_range(a0, a1, a2, a3)",
    "ret = range_begin(a0, a2, &src, &dst)",
    "left = copy_in_word(p, &w)",
    "left = copy_in_word(p, &st)",
    "ret = sys_copy_file_range(src, a1 != 0, w, dst, a3 != 0, st, a4, a5)",
    "range_offset(w, ret)",
    "left = copy_out_scratch(q, 8)",
    "range_offset(st, ret)",
    "left = copy_out_scratch(q, 8)",
    "range_end(src, dst)",
    "left = copy_in_scratch(p, n)",
    "ret = clone3_tail(n)",
    "ret = clone3_args(n, &a0, &a1, &a2, &a3, &a4)",
    "ret = sys_clone(a0, a1, a2, a3, a4)",
    "left = clone_settid(p, ret)",
    "left = prctl_name_in(p)", "ret = sys_set_name()", "ret = sys_get_name()",
    "left = copy_out_scratch(q, 16)", "ret = sys_get_dumpable()", "ret = sys_set_dumpable(a1)",
    "ret = sys_set_no_new_privs()", "ret = sys_get_no_new_privs()",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_setids(nr, a0, a1, a2)",
    "ret = sys_res_snapshot(nr)",
    "st = sys_resid(0)",
    "left = copy_out_word(p, st)",
    "st = sys_resid(1)",
    "left = copy_out_word(p, st)",
    "st = sys_resid(2)",
    "left = copy_out_word(p, st)",
    "ret = sys_groups_prepare(nr, a0)",
    "ret = sys_groups_finish(nr, n)",
    "left = copy_out_scratch(p, n)",
    "ret = sys_groups_finish(nr, n)",
    "ret = sys_groups_prepare(nr, a0)",
    "ret = sys_groups_finish(nr, n)",
    "left = copy_in_scratch(p, n)",
    "ret = sys_groups_finish(nr, n)"] := by
  decide
theorem prims_eq : primNames dispatch = ["record_put", "record_done", "exec_begin", "exec_end", "sys_exit", "sys_exit_group", "sys_send_name", "record_put",
    "record_done", "sys_getsockopt_put", "sock_name_put", "sock_name_put", "sys_send_name", "sys_send_name",
    "sock_name_put", "sock_name_put", "sys_accept_abort", "sock_name_put", "sys_accept_abort", "sys_enosys"] := by decide

end Syscall.Dispatch
