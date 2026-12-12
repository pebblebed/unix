-- Copyright 2026 Pebblebed Management Company, LLC.
import model.FlagStmt
import arch.x86_64.hal.fpu_defer
import arch.x86_64.hal.intr_off_max
import concurrency.xcall2_masked
import proc.mm
import proc.mm_calls
import proc.proc_table
import proc.proc_tree
import proc.sigfatal
import proc.sigtake
import memory_management.page_alloc.frame
import memory_management.page_alloc.share
import memory_management.boot_alloc
import memory_management.slab_alloc.slab
import vm.kva
import vm.kva_region
import vm.slot_arena
import vm.space
import vm.space_switch
import vm.space_switch_masked
import threads.thread_alloc
import files.tmpfs_held
import files.vcount
import files.calls_fdg
import files.walk
import files.tmpfs_dir
import files.tmpfs_pages
import files.mtabd
import files.fuse_node
import files.epoll
import files.pipe2
import files.fscontext
import files.fdg
import files.unixname
import files.vnode
import devices.tty.ldisc
import devices.tty.ldisc_lock
import devices.tty.tty_io
import devices.tty.tty_rw
import syscall.dispatch

/-!
# concurrency/unmasked_rest.lean

`Unmasked` and statement-level `stmtFlagFree` instances for the rest of
the kernel's emitted programs outside `files/unmasked.lean` (Linear
PEB-1122): `proc/mm`, the allocators (`frame`, `slab`, `kva`, `kva_region`,
`slot_arena`, `boot_alloc`, `share`, `thread_alloc`), address-space code
(`space`, `space_switch`), the cross-call (`xcall2`), the remaining
emitted adaptive-lock clients (`tmpfs_held`, `tty`, `proc_*`, `vcount`,
`calls_fdg`, `walk`), and `syscall/dispatch`.

This module imports no real adaptive-lock bodies (neither `gatelock2.lean`
nor `adaptive.lean`): every client is proved over the lock's specification
(`absAcquire`, `absRelease`). The matching theorems over the kernel's
hand-off lock (`progLend`) live in `concurrency/unmasked_lend.lean`.

Two programs mask on purpose inside bounded windows (`concurrency/xcall2.lean`
and `vm/space_switch.lean`), and two adaptive-lock programs (`vm/kva.lean`
and `vm/space.lean`) invoke `xcall2` for TLB shootdowns under their locks.
For those, this file proves:
- For `kva` and `space`: `Unmasked` (no direct flag writer), `stmtFlagFree`,
  AND `*_outside_xcall` (counting the shootdown `.prim`s as flag-writing too,
  only the named shootdown pcs touch the flag, and their cross-call windows
  are `Alone.push` and `Alone.poll` in `arch/x86_64/hal/intr_off_max.lean`,
  cited read-only without editing `intr_off_max.lean`).
- For `xcall2` and `space_switch`: `*_flag_pcs` (exact set of flag-writing
  pcs), `*_stmt_no_call_flag` (no hidden flag writer in any `.call`),
  `*_unmasked_outside` (via `MaskReach`, the thread arm is unmasked at every
  pc outside the exact bounded windows), and `*_windows_in_intr_off_max`
  (naming `Alone.push`, `Alone.poll`, `Alone.switch` and `chain_bounded`).
-/

set_option warningAsError true

namespace Concurrency.UnmaskedRest
open Model Files.Unmasked
open Concurrency.Adaptive.Spec (absAcquire absRelease)

/-! ## Closing the `.call` hole (`stmtFlagFree` vs `flagFree`) -/

/-- `fpu_defer.lean`'s `sync` writes the flag via `.call "was = intr_disable()" .skip`
and `.call "intr_set(was)" .skip` (`fpu_defer.lean:117, 124`). Because `.skip`
compiles to `[]`, `flagFree` on the compiled instructions misses it, while
`stmtFlagFree` catches it. -/
theorem fpu_sync_caught :
    stmtFlagFree (Arch.FpuDefer.sync "t") = false ∧
    flagFree (compile (Arch.FpuDefer.sync "t") 0) = true := by decide

/-- Statement-level check for all ten programs in `files/unmasked.lean`: none
hides a flag writer inside a `.call` text. -/
theorem files_existing_stmtFlagFree :
    stmtFlagFree (Files.TmpfsDir.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.TmpfsPages.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Mtabd.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.FuseNode.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Epoll.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Pipe2.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Fsc.test absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Fdg.test false absAcquire absRelease) = true ∧
    stmtFlagFree (Files.Unixname.test absAcquire absRelease) = true ∧
    stmtFlagFree Files.Vn.test = true := by decide +kernel

/-! ## Group A: `proc/mm` and the allocators (`frame`, `slab`, `kva`, `space`) -/

/-- `proc/mm.lean` (`proc/mm.c`): stated by program name only (no pc numbers,
so edits to `proc/mm.lean` in PEB-1121 do not disturb this theorem). -/
theorem mm_stmtFlagFree : stmtFlagFree (Proc.Mm.test absAcquire absRelease) = true := by
  decide +kernel

theorem mm_unmasked : Unmasked Proc.Mm.prog :=
  unmasked_of_stmtFlagFree mm_stmtFlagFree

theorem mm_calls_stmtFlagFree :
    stmtFlagFree (Proc.MmCalls.client absAcquire absRelease Proc.MmCalls.MM) = true ∧
    stmtFlagFree (Proc.MmCalls.client absAcquire absRelease (.add (.lit 2) (.mod .cpu (.lit 2)))) = true := by
  decide +kernel

theorem mm_calls_unmasked : Unmasked Proc.MmCalls.prog ∧ Unmasked Proc.MmCalls.progTwo :=
  ⟨unmasked_of_stmtFlagFree mm_calls_stmtFlagFree.1,
   unmasked_of_stmtFlagFree mm_calls_stmtFlagFree.2⟩

/-- `memory_management/page_alloc/frame.lean` (`frame.c`). -/
theorem frame_stmtFlagFree :
    stmtFlagFree (MemoryManagement.Frame.test absAcquire absRelease) = true := by
  decide +kernel

theorem frame_unmasked : Unmasked MemoryManagement.Frame.progA :=
  unmasked_of_stmtFlagFree frame_stmtFlagFree

/-- `memory_management/slab_alloc/slab.lean` (`slab.c`). -/
theorem slab_stmtFlagFree :
    stmtFlagFree (MemoryManagement.Slab.test absAcquire absRelease) = true := by
  decide +kernel

theorem slab_unmasked : Unmasked MemoryManagement.Slab.progA :=
  unmasked_of_stmtFlagFree slab_stmtFlagFree

/-- `vm/kva.lean` (`vm/kva.c`): no instruction writes `IF` directly. -/
theorem kva_stmtFlagFree :
    stmtFlagFree (VM.Kva.test absAcquire absRelease) = true := by
  decide +kernel

theorem kva_unmasked : Unmasked VM.Kva.progA :=
  unmasked_of_stmtFlagFree kva_stmtFlagFree

/-- Under `kva_lock`, `kva_unmap_run` calls `xcall2(XCALL_TLB_FLUSH, va, n, members)`
at pc 67 of `VM.Kva.progA` (`vm/kva.lean:152, 257`, `.prim "kva_flush_run"`).
Counting `"kva_flush_run"` as flag-writing too, every other instruction of
`VM.Kva.progA` leaves `IF` untouched, so any path avoiding pc 67 stays unmasked. -/
def kvaXcallPrims : List String := ["kva_flush_run"]

theorem kva_xcall_at_67 : VM.Kva.progA[67]? = some (.prim "kva_flush_run") := by
  rw [VM.Kva.progA_eq]; rfl

theorem kva_flagFreeOutside :
    flagFreeOutside kvaXcallPrims VM.Kva.progA (fun pc => pc == 67) = true := by
  rw [VM.Kva.progA_eq]; decide +kernel

theorem kva_outside_xcall {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs, pc ≠ 67)
    (r : FlagRunOr kvaXcallPrims VM.Kva.progA false pcs m') : m' = false :=
  unmasked_outside kva_flagFreeOutside
    (fun pc hp => by simp [hav pc hp]) r

/-- The masked stretches inside `kva_flush_run`'s cross-call (`concurrency/xcall2.lean`)
are `Arch.IntrOff.Alone.push` (`XCALL_PUSH_MAX = 4`) and `Arch.IntrOff.Alone.poll`
(`XCALL_POLL_MAX n`), each bounded by `Arch.IntrOff.INTR_OFF_MAX n`. -/
theorem kva_xcall_in_intr_off_max (n : Nat) :
    Concurrency.XCall2.XCALL_PUSH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n ∧
    Concurrency.XCall2.XCALL_POLL_MAX n ≤ Arch.IntrOff.INTR_OFF_MAX n :=
  ⟨Arch.IntrOff.chain_bounded n (.alone .push),
   Arch.IntrOff.chain_bounded n (.alone .poll)⟩

/-- `vm/space.lean` (`vm/space_vm.c`): no instruction writes `IF` directly. -/
theorem space_stmtFlagFree :
    stmtFlagFree (VM.Space.test absAcquire absRelease) = true := by
  decide +kernel

theorem space_unmasked : Unmasked VM.Space.progA :=
  unmasked_of_stmtFlagFree space_stmtFlagFree

/-- Under a space's lock, `space_unmap_run`, `space_protect` (narrowing), and
`space_trim` call `xcall2(XCALL_TLB_FLUSH, ...)` at pcs 69 (`.prim "space_flush"`),
180 (`.prim "space_flush_one"`), and 217 (`.prim "space_flush_all"`) of
`VM.Space.progA` (`vm/space.lean:615, 726, 763`). Counting all three as
flag-writing, every other instruction leaves `IF` untouched. -/
def spaceXcallPrims : List String := ["space_flush", "space_flush_one", "space_flush_all"]

def spaceXcallPc (pc : Nat) : Bool := pc == 69 || pc == 180 || pc == 217

theorem space_xcall_pcs :
    VM.Space.progA[69]? = some (.prim "space_flush") ∧
    VM.Space.progA[180]? = some (.prim "space_flush_one") ∧
    VM.Space.progA[217]? = some (.prim "space_flush_all") := by
  rw [VM.Space.progA_eq]; decide

theorem space_flagFreeOutside :
    flagFreeOutside spaceXcallPrims VM.Space.progA spaceXcallPc = true := by
  rw [VM.Space.progA_eq]; decide +kernel

theorem space_outside_xcall {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs, pc ≠ 69 ∧ pc ≠ 180 ∧ pc ≠ 217)
    (r : FlagRunOr spaceXcallPrims VM.Space.progA false pcs m') : m' = false :=
  unmasked_outside space_flagFreeOutside
    (fun pc hp => by
      obtain ⟨h1, h2, h3⟩ := hav pc hp
      simp [spaceXcallPc, h1, h2, h3]) r

/-- The masked stretches inside `space_flush*`'s cross-calls are `Alone.push`
and `Alone.poll`, each at most `Arch.IntrOff.INTR_OFF_MAX n`. -/
theorem space_xcall_in_intr_off_max (n : Nat) :
    Concurrency.XCall2.XCALL_PUSH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n ∧
    Concurrency.XCall2.XCALL_POLL_MAX n ≤ Arch.IntrOff.INTR_OFF_MAX n :=
  kva_xcall_in_intr_off_max n

/-! ## Windowed theorems for programs that mask on purpose (`xcall2`, `space_switch`) -/

/-- `concurrency/xcall2.lean` (`concurrency/xcall.c`): no `.call` hides a flag
writer, and the only flag-writing instructions in `prog` are pcs 20, 24 (the
push window's `intr_off`/`intr_on`) and pcs 33, 48 (the poll window's
`intr_off`/`intr_on`). -/
theorem xcall2_stmt_no_call_flag :
    stmtFlagFreeOr ["intr_off", "intr_on"] Concurrency.XCall2.test = true := by
  decide +kernel

theorem xcall2_only_intr : onlyIntrOffOn Concurrency.XCall2.prog = true := by
  rw [Concurrency.XCall2.prog_eq]; decide +kernel

theorem xcall2_flag_pcs :
    (List.range Concurrency.XCall2.prog.length).all (fun pc =>
      match Concurrency.XCall2.prog[pc]? with
      | some i => writesFlag i == (pc == 20 || pc == 24 || pc == 33 || pc == 48)
      | none => true) = true := by
  rw [Concurrency.XCall2.prog_eq]; decide +kernel

/-- The thread arm of `Concurrency.XCall2.prog` (pcs 0..53 and back-edge 69;
pcs 54..68 are the interrupt stub arm). -/
def xcall2ThreadArm (pc : Nat) : Bool := pc < 54 || pc == 69

/-- The two masked windows of `Concurrency.XCall2.prog` on the thread arm:
push window (pcs 21..24) and poll window (pcs 34..48). -/
def xcall2Win (pc : Nat) : Bool := (21 ≤ pc && pc ≤ 24) || (34 ≤ pc && pc ≤ 48)

theorem xcall2_mask_chk :
    maskInvChk Concurrency.XCall2.prog xcall2ThreadArm xcall2Win = true := by
  rw [Concurrency.XCall2.prog_eq]; decide +kernel

/-- **On the thread arm of `xcall2`, the CPU is masked iff it is inside the
push window (pcs 21..24) or the poll window (pcs 34..48)**; outside both
windows it is unmasked. -/
theorem xcall2_mask_exact {pc : Nat} {m : Bool}
    (hr : MaskReach Concurrency.XCall2.prog xcall2ThreadArm 0 false pc m) :
    m = xcall2Win pc :=
  maskReach_inv xcall2_mask_chk rfl hr

theorem xcall2_unmasked_outside {pc : Nat} {m : Bool}
    (hr : MaskReach Concurrency.XCall2.prog xcall2ThreadArm 0 false pc m)
    (hpush : ¬ (21 ≤ pc ∧ pc ≤ 24)) (hpoll : ¬ (34 ≤ pc ∧ pc ≤ 48)) :
    m = false := by
  refine maskReach_unmasked xcall2_mask_chk rfl hr ?_
  unfold xcall2Win
  cases h1 : (21 ≤ pc && pc ≤ 24)
  · cases h2 : (34 ≤ pc && pc ≤ 48)
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact absurd h2 hpoll
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact absurd h1 hpush

/-- Both windows of `xcall2` are terms of `Arch.IntrOff.INTR_OFF_MAX`:
`Alone.push` (`XCALL_PUSH_MAX`, proved by `push_bounded`) and `Alone.poll`
(`XCALL_POLL_MAX n`, proved by `poll_bounded`). -/
theorem xcall2_windows_in_intr_off_max (n : Nat) :
    (Arch.IntrOff.Alone.push).cost Arch.IntrOff.Build.checked n = Concurrency.XCall2.XCALL_PUSH_MAX ∧
    (Arch.IntrOff.Alone.poll).cost Arch.IntrOff.Build.checked n = Concurrency.XCall2.XCALL_POLL_MAX n ∧
    Concurrency.XCall2.XCALL_PUSH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n ∧
    Concurrency.XCall2.XCALL_POLL_MAX n ≤ Arch.IntrOff.INTR_OFF_MAX n :=
  ⟨rfl, rfl, Arch.IntrOff.chain_bounded n (.alone .push),
   Arch.IntrOff.chain_bounded n (.alone .poll)⟩

/-- `vm/space_switch.lean` (`vm/space_switch.c`): no `.call` hides a flag
writer, and the only flag-writing instructions in `prog` are pcs 27, 36
(`enter`'s `space_switch`), 65, 74 (`evict`'s self `space_switch`), and
105, 114 (the stub arm's `leaveOn` -> `space_switch`). -/
theorem space_switch_stmt_no_call_flag :
    stmtFlagFreeOr ["intr_off", "intr_on"] VM.Switch.test = true := by
  decide +kernel

theorem space_switch_only_intr : onlyIntrOffOn VM.Switch.prog = true := by
  rw [VM.Switch.prog_eq]; decide +kernel

theorem space_switch_flag_pcs :
    (List.range VM.Switch.prog.length).all (fun pc =>
      match VM.Switch.prog[pc]? with
      | some i => writesFlag i ==
          (pc == 27 || pc == 36 || pc == 65 || pc == 74 || pc == 105 || pc == 114)
      | none => true) = true := by
  rw [VM.Switch.prog_eq]; decide +kernel

/-- The thread arm of `VM.Switch.prog` (pcs 0..97 and back-edge 118; pcs
98..117 are the interrupt stub arm for `XCALL_SPACE_LEAVE`). -/
def switchThreadArm (pc : Nat) : Bool := pc < 98 || pc == 118

/-- The two masked windows of `VM.Switch.prog` on the thread arm: `enter`'s
switch (pcs 28..36) and `evict`'s self-handler switch (pcs 66..74). -/
def switchWin (pc : Nat) : Bool := (28 ≤ pc && pc ≤ 36) || (66 ≤ pc && pc ≤ 74)

theorem space_switch_mask_chk :
    maskInvChk VM.Switch.prog switchThreadArm switchWin = true := by
  rw [VM.Switch.prog_eq]; decide +kernel

/-- **On the thread arm of `space_switch`, the CPU is masked iff it is inside
pcs 28..36 or pcs 66..74**; outside both windows it is unmasked. -/
theorem space_switch_mask_exact {pc : Nat} {m : Bool}
    (hr : MaskReach VM.Switch.prog switchThreadArm 0 false pc m) :
    m = switchWin pc :=
  maskReach_inv space_switch_mask_chk rfl hr

theorem space_switch_unmasked_outside {pc : Nat} {m : Bool}
    (hr : MaskReach VM.Switch.prog switchThreadArm 0 false pc m)
    (h1 : ¬ (28 ≤ pc ∧ pc ≤ 36)) (h2 : ¬ (66 ≤ pc ∧ pc ≤ 74)) :
    m = false := by
  refine maskReach_unmasked space_switch_mask_chk rfl hr ?_
  unfold switchWin
  cases ha : (28 ≤ pc && pc ≤ 36)
  · cases hb : (66 ≤ pc && pc ≤ 74)
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact absurd hb h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact absurd ha h1

/-- Both thread-arm windows of `space_switch` are `Arch.IntrOff.Alone.switch`
(`VM.Switch.SPACE_SWITCH_MAX = 9`, proved by `switch_bounded` and
`self_bounded`), at most `Arch.IntrOff.INTR_OFF_MAX n`. -/
theorem space_switch_windows_in_intr_off_max (n : Nat) :
    (Arch.IntrOff.Alone.switch).cost Arch.IntrOff.Build.checked n = VM.Switch.SPACE_SWITCH_MAX ∧
    VM.Switch.SPACE_SWITCH_MAX ≤ Arch.IntrOff.INTR_OFF_MAX n :=
  ⟨rfl, Arch.IntrOff.chain_bounded n (.alone .switch)⟩

/-! ## Group B: Remaining emitted adaptive-lock programs -/

theorem tmpfs_held_stmtFlagFree :
    stmtFlagFree (Files.TmpfsHeld.test absAcquire absRelease) = true := by decide +kernel

theorem tmpfs_held_unmasked : Unmasked Files.TmpfsHeld.prog :=
  unmasked_of_stmtFlagFree tmpfs_held_stmtFlagFree

theorem vcount_stmtFlagFree :
    stmtFlagFree (Files.Vc.test absAcquire absRelease) = true := by decide +kernel

theorem vcount_unmasked : Unmasked Files.Vc.progA :=
  unmasked_of_stmtFlagFree vcount_stmtFlagFree

theorem calls_fdg_stmtFlagFree :
    stmtFlagFree (Files.CallsFdg.test absAcquire absRelease) = true := by decide +kernel

theorem calls_fdg_unmasked : Unmasked Files.CallsFdg.prog :=
  unmasked_of_stmtFlagFree calls_fdg_stmtFlagFree

theorem walk_stmtFlagFree : stmtFlagFree Files.Walk.test = true := by decide +kernel

theorem walk_unmasked : Unmasked Files.Walk.prog :=
  unmasked_of_stmtFlagFree walk_stmtFlagFree

theorem ldisc_stmtFlagFree : stmtFlagFree Devices.Tty.whole = true := by decide +kernel

theorem ldisc_unmasked : Unmasked Devices.Tty.prog :=
  unmasked_of_stmtFlagFree ldisc_stmtFlagFree

theorem ldisc_lock_stmtFlagFree :
    stmtFlagFree (Devices.Tty.Lock.client absAcquire absRelease) = true := by decide +kernel

theorem ldisc_lock_unmasked : Unmasked Devices.Tty.Lock.progA :=
  unmasked_of_stmtFlagFree ldisc_lock_stmtFlagFree

theorem tty_io_stmtFlagFree :
    stmtFlagFree (Devices.Tty.Io.clientT absAcquire absRelease) = true := by decide +kernel

theorem tty_io_unmasked : Unmasked Devices.Tty.Io.progT :=
  unmasked_of_stmtFlagFree tty_io_stmtFlagFree

theorem tty_rw_stmtFlagFree :
    stmtFlagFree (Devices.Tty.RW.clientR absAcquire absRelease) = true := by decide +kernel

theorem tty_rw_unmasked : Unmasked Devices.Tty.RW.progR :=
  unmasked_of_stmtFlagFree tty_rw_stmtFlagFree

theorem proc_table_stmtFlagFree :
    stmtFlagFree (Proc.Table.test absAcquire absRelease) = true := by decide +kernel

theorem proc_table_unmasked : Unmasked Proc.Table.prog :=
  unmasked_of_stmtFlagFree proc_table_stmtFlagFree

theorem proc_tree_stmtFlagFree :
    stmtFlagFree (Proc.Tree.test absAcquire absRelease) = true := by decide +kernel

theorem proc_tree_unmasked : Unmasked Proc.Tree.prog :=
  unmasked_of_stmtFlagFree proc_tree_stmtFlagFree

theorem sigfatal_stmtFlagFree :
    stmtFlagFree (Proc.Sigfatal.test absAcquire absRelease) = true := by decide +kernel

theorem sigfatal_unmasked : Unmasked Proc.Sigfatal.prog :=
  unmasked_of_stmtFlagFree sigfatal_stmtFlagFree

theorem sigtake_stmtFlagFree :
    stmtFlagFree (Proc.Sigtake.test absAcquire absRelease) = true := by decide +kernel

theorem sigtake_unmasked : Unmasked Proc.Sigtake.prog :=
  unmasked_of_stmtFlagFree sigtake_stmtFlagFree

/-! ## Group C: Remaining allocators and `syscall/dispatch` -/

theorem boot_alloc_stmtFlagFree :
    stmtFlagFree MemoryManagement.Boot.test = true := by decide +kernel

theorem boot_alloc_unmasked : Unmasked MemoryManagement.Boot.prog :=
  unmasked_of_stmtFlagFree boot_alloc_stmtFlagFree

theorem share_stmtFlagFree :
    stmtFlagFree MM.Share.test = true := by decide +kernel

theorem share_unmasked : Unmasked MM.Share.prog :=
  unmasked_of_stmtFlagFree share_stmtFlagFree

theorem kva_region_stmtFlagFree :
    stmtFlagFree VM.KvaRegion.test = true := by decide +kernel

theorem kva_region_unmasked : Unmasked VM.KvaRegion.prog :=
  unmasked_of_stmtFlagFree kva_region_stmtFlagFree

theorem slot_arena_stmtFlagFree (A : VM.SlotArena.Arena) :
    stmtFlagFree (VM.SlotArena.test A) = true := rfl

theorem slot_arena_unmasked (A : VM.SlotArena.Arena) :
    Unmasked (VM.SlotArena.prog A) :=
  unmasked_of_stmtFlagFree (slot_arena_stmtFlagFree A)

theorem thread_alloc_stmtFlagFree (cap : Nat) :
    stmtFlagFree (Threads.Alloc.test cap) = true := rfl

theorem thread_alloc_unmasked (cap : Nat) :
    Unmasked (Threads.Alloc.prog cap) :=
  unmasked_of_stmtFlagFree (thread_alloc_stmtFlagFree cap)

set_option maxRecDepth 100000 in
theorem dispatch_stmtFlagFree :
    stmtFlagFree Syscall.Dispatch.test = true := by decide +kernel

theorem dispatch_unmasked : Unmasked Syscall.Dispatch.prog :=
  unmasked_of_stmtFlagFree dispatch_stmtFlagFree

/-! ## Axiom pins -/

/-- info: 'Concurrency.UnmaskedRest.mm_unmasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mm_unmasked
/-- info: 'Concurrency.UnmaskedRest.frame_unmasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_unmasked
/-- info: 'Concurrency.UnmaskedRest.slab_unmasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_unmasked
/-- info: 'Concurrency.UnmaskedRest.kva_outside_xcall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kva_outside_xcall
/-- info: 'Concurrency.UnmaskedRest.space_outside_xcall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms space_outside_xcall
/-- info: 'Concurrency.UnmaskedRest.xcall2_unmasked_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms xcall2_unmasked_outside
/-- info: 'Concurrency.UnmaskedRest.space_switch_unmasked_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms space_switch_unmasked_outside
/-- info: 'Concurrency.UnmaskedRest.dispatch_unmasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatch_unmasked

end Concurrency.UnmaskedRest
