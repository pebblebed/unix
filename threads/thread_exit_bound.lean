-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Window
import threads.thread_life
import threads.life2

/-!
# threads/thread_exit_bound.lean

thread_exit, from its mask to its call of `schedule`, is a straight
line (PLAN.md, X12d): in threads/thread_life.lean's program, the one
threads/thread_life.c is emitted from, and in threads/life2.lean's,
every instruction from the `intr_disable` to the last before
`schedule` goes forward (model/Window.lean's `fwdChk`, by `decide`
on each program's literal). So a CPU in it leaves it within its
length of its own steps, on every schedule and whatever the other
CPUs do (`exit_bounded`, `exit2_bounded`): the push waits on nobody
and loses to nobody.

Until X12d the push was a compare-and-swap in a loop, no such
theorem could be stated (another exit's push or the reaper's take
sent it round again, and records are recycled, so no constant
bounded the trips: threads/INVARIANTS.md, "The exit's push"), and
arch/x86_64/hal/intr_off_max.lean's `chain_bounded` carried the
loop's trips as a hypothesis, `exit_losses`. The push is the wake
list's now: one exchange of the zombie list's head, which cannot
lose, and the store of the link.

The count is of this module's programs, which have the mark `dead`
(a ghost: no C) and six ghost assignments behind the push (thread_
life.lean's `pad`) as instructions, so it is over the C's:
`EXIT_PUSH_MAX` = 15 where thread_life.c has seven statements to
its call of `schedule`. The constant the chain uses, in its own
unit with the flag's helpers counted, is arch/x86_64/hal/
masked_ends.lean's `EXIT_MAX`, of the C read as text.

Not here: that `schedule(SCHED_BLOCK)` does not return to
thread_exit (threads/thread_life.lean's docstring), and the pass
itself (scheduler/whole3_live.lean's `schedule_bounded`).
-/

set_option warningAsError true

namespace Threads.Life
open Model

variable {n : Nat}

/-- thread_exit's instructions before `schedule`: the mask (44), the
read of `current`, the mark, the exchange, the link's store, the six
of no C, and the three that arm the block (55 to 58). -/
def EXIT_PUSH_MAX : Nat := 15

set_option maxRecDepth 100000 in
/-- From the mask to the last instruction before `schedule`, every
instruction goes forward. -/
theorem exit_fwd : fwdChk prog 44 58 = true := by
  rw [prog_eq]; decide +kernel

/-- **thread_exit reaches its call of `schedule` within
`EXIT_PUSH_MAX` of its own steps**, on every schedule and whatever
the other CPUs do. -/
theorem exit_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s) (hin : InWin 44 58 k s)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InWin 44 58 k) (fun _ j => j = k) s σ c) :
    c ≤ EXIT_PUSH_MAX :=
  win_bounded exit_fwd k hr hin ha

/-- A step of the CPU in it goes forward, for any choice: there is
no instruction to lose at. -/
theorem exit_step (s : Sys n) (k : Fin n) (v : Nat) (hin : InWin 44 58 k s) :
    (s.cpu k).pc < ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 59 :=
  fwd_step exit_fwd s k v hin

/-- info: 'Threads.Life.exit_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_bounded

end Threads.Life

namespace Threads.Life2
open Model

variable {n : Nat}

/-- The same in threads/life2.lean's program: 190 to 202, the jump to
`schedule` at 203. -/
def EXIT_PUSH_MAX : Nat := 13

set_option maxRecDepth 100000 in
theorem exit2_fwd : fwdChk prog 190 202 = true := by
  rw [prog_eq]; decide +kernel

/-- **In life2.lean's program too.** -/
theorem exit2_bounded {s0 s : Sys n} (k : Fin n) (hr : Reach prog s0 s)
    (hin : InWin 190 202 k s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InWin 190 202 k) (fun _ j => j = k) s σ c) : c ≤ EXIT_PUSH_MAX :=
  win_bounded exit2_fwd k hr hin ha

/-- info: 'Threads.Life2.exit2_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit2_bounded

end Threads.Life2
