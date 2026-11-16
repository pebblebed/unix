-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.fpu_defer
import model.Window

/-!
# arch/x86_64/hal/fpu_masked.lean

fpu_sync's masked stretch (PLAN.md, X11b; X10's table, row 25) and
thread_self's (row 23), bounded by a ranking over hal/fpu_defer.lean's
program text, the program hal/fpu.c's fpu_sync is printed from.

fpu_sync (hal/fpu.c) masks from its test to its save: `intr_disable`,
the owner word's load, the mark's load, the test, FXSAVE64 (in the
model the register file's load and the area's store), `intr_set`. The
two calls are `.call` texts over `.skip`, no instruction of the model,
so the stretch is the statement's six instructions: pcs 13 to 18, 25
to 30 and 36 to 41 (`sync self` in fpu_area_init and in the two forms
of fpu_area_copy) and 249 to 254 (the hook before the switch), each
ending at the instruction after it (`syncWins`). Each goes forward only
(model/Window.lean's `fwdChk`, by `decide`), so a CPU in one leaves it
within `FPU_SYNC_MAX = 6` of its own steps on every schedule, whatever
the other CPUs do (`sync_bounded`), and a run of it alone from the
first instruction to the last is five steps (`sync_run`).

thread_self (threads/thread_prims.h) masks around the load of the
CPU's `current`; the program has it as one load, pc 7 (`threadSelf`),
so `THREAD_SELF_MAX = 1` (`self_bounded`). The C is two loads, the
CPU's index (`movq %gs:0`) and that CPU's word; the model indexes by
the CPU in one step, which threads/INVARIANTS.md's line on
thread_prims.h says.

What is read, not proved: that the `.call` texts over `.skip` are the
C's `intr_disable` and `intr_set` (hal/fpu_gen.lean prints them), and
that a model step is a bounded number of instructions (FXSAVE64 one).
-/

set_option warningAsError true

namespace Arch.FpuDefer
open Model

/-- fpu_sync's masked stretch: its six instructions. -/
def FPU_SYNC_MAX : Nat := 6

/-- thread_self's masked stretch: one load. -/
def THREAD_SELF_MAX : Nat := 1

/-- The first pc of each `sync`: in fpu_area_init, in fpu_area_copy's
two forms, and the hook's. -/
def syncWins : List Nat := [13, 25, 36, 249]

set_option maxRecDepth 100000 in
/-- Each `sync` goes forward only. -/
theorem sync_fwd : ∀ a ∈ syncWins, fwdChk prog a (a + 5) = true := by
  rw [prog_eq]; decide

set_option maxRecDepth 100000 in
/-- The windows are fpu_sync's text: the owner's load first, the jump
past the save last. -/
theorem sync_text : ∀ a ∈ syncWins, progL[a]? = some (.load "so" (Ref.at "owner" .cpu)) ∧
    progL[a + 5]? = some (.jmp (a + 6)) := by
  decide

set_option maxRecDepth 100000 in
/-- thread_self's load goes forward. -/
theorem self_fwd : fwdChk prog 7 7 = true := by
  rw [prog_eq]; decide

variable {n : Nat}

/-- **fpu_sync's masked stretch ends within `FPU_SYNC_MAX` of the CPU's
own steps**, on every schedule and whatever the other CPUs do. -/
theorem sync_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s) {a : Nat} (ha : a ∈ syncWins)
    (hin : InWin a (a + 5) k s) {σ : Trace n} {c : Nat}
    (hA : Awaited prog (InWin a (a + 5) k) (fun _ j => j = k) s σ c) : c ≤ FPU_SYNC_MAX := by
  have := win_bounded (sync_fwd a ha) k hr hin hA
  unfold FPU_SYNC_MAX; omega

/-- From the stretch's first instruction to its last, five steps of
the CPU alone. -/
theorem sync_run (k : Fin n) (s : Sys n) {a : Nat} (ha : a ∈ syncWins) (vs : List Nat)
    (hin : allWin prog a (a + 5) k s vs) (hend : InWin a (a + 5) k (runAlone prog k s vs)) :
    vs.length ≤ 5 := by
  have := win_run (sync_fwd a ha) k s vs hin hend
  omega

/-- **thread_self's masked stretch is one step of the CPU.** -/
theorem self_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s) (hin : InWin 7 7 k s)
    {σ : Trace n} {c : Nat} (hA : Awaited prog (InWin 7 7 k) (fun _ j => j = k) s σ c) :
    c ≤ THREAD_SELF_MAX := by
  have := win_bounded self_fwd k hr hin hA
  unfold THREAD_SELF_MAX; omega

/-- info: 'Arch.FpuDefer.sync_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sync_bounded

end Arch.FpuDefer
