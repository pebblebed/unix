-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.timer_stub
import arch.x86_64.hal.resched_stub
import arch.x86_64.hal.serial_stub
import arch.x86_64.hal.keyboard_stub
import arch.x86_64.hal.spurious_stub
import scheduler.wakebatch_irq

/-!
# arch/x86_64/hal/stub_max.lean

`STUB_MAX`: the most steps of its own any interrupt stub but the
cross-call's takes, from its first instruction to its return (PLAN.md
X11a). It is the largest of the stubs' constants and the wake
list's: `STUB_TICK_MAX` (timer_stub.lean), `STUB_RESCHED_MAX`
(resched_stub.lean), `STUB_SERIAL_MAX` (serial_stub.lean),
`STUB_KBD_MAX` (keyboard_stub.lean), `STUB_SPURIOUS_MAX`
(spurious_stub.lean) and scheduler/wakebatch_irq.lean's
`STUB_WAKE_MAX`, its test's wake path. Each is at most it
(`*_le_max`), and each stub ends within it (`stubs_bounded`).

Not here: the cross-call's stub (hal/apic.c's `xcall_handler`, X10's
row 12), whose drain waits on pushers' windows on other CPUs and is
bounded in awaited steps by concurrency/xcall2_masked.lean
(`stub_bounded`, XCALL_STUB_MAX n; X11b); the
stop stub, which never returns by design (row 9); and the gate and
the exit around every stub (rows 1 and 2, hal/entry.lean).
-/

set_option warningAsError true

namespace Arch.Stub
open Model

def STUB_MAX : Nat :=
  max Timer.STUB_TICK_MAX (max Resched.STUB_RESCHED_MAX (max Serial.STUB_SERIAL_MAX
    (max Keyboard.STUB_KBD_MAX (max Spurious.STUB_SPURIOUS_MAX
      Scheduler.WakeBatch.STUB_WAKE_MAX))))

theorem tick_le_max : Timer.STUB_TICK_MAX ≤ STUB_MAX := by decide
theorem resched_le_max : Resched.STUB_RESCHED_MAX ≤ STUB_MAX := by decide
theorem serial_le_max : Serial.STUB_SERIAL_MAX ≤ STUB_MAX := by decide
theorem kbd_le_max : Keyboard.STUB_KBD_MAX ≤ STUB_MAX := by decide
theorem spurious_le_max : Spurious.STUB_SPURIOUS_MAX ≤ STUB_MAX := by decide
theorem wake_le_max : Scheduler.WakeBatch.STUB_WAKE_MAX ≤ STUB_MAX := by decide

/-- The largest is the timer's. -/
theorem max_is_tick : STUB_MAX = Timer.STUB_TICK_MAX := by decide

/-- **Every stub but the cross-call's and the stop's ends within
`STUB_MAX` of its own steps, waiting on nobody**: from its first
instruction, along any run in which its CPU takes `STUB_MAX` steps of
its own, whatever happens between them that leaves its own pc and
locals, it is at its program's end. -/
theorem stubs_bounded {n : Nat} {k : Fin n} {s : Sys n} {c : Nat}
    (h0 : (s.cpu k).pc = 0) (hc : STUB_MAX ≤ c) :
    (∀ {s'}, Run Timer.prog k s s' c → (s'.cpu k).pc = Timer.prog.length) ∧
    (∀ {s'}, Run Resched.prog k s s' c → (s'.cpu k).pc = Resched.prog.length) ∧
    (∀ {s'}, Run Serial.prog k s s' c → (s'.cpu k).pc = Serial.prog.length) ∧
    (∀ {s'}, Run Keyboard.prog k s s' c → (s'.cpu k).pc = Keyboard.prog.length) ∧
    (∀ {s'}, Run Spurious.prog k s s' c → (s'.cpu k).pc = Spurious.prog.length) :=
  ⟨fun hr => Timer.timer_stub_bounded hr h0 (Nat.le_trans tick_le_max hc),
   fun hr => Resched.resched_stub_bounded hr h0 (Nat.le_trans resched_le_max hc),
   fun hr => Serial.serial_stub_bounded hr h0 (Nat.le_trans serial_le_max hc),
   fun hr => Keyboard.keyboard_stub_bounded hr h0 (Nat.le_trans kbd_le_max hc),
   fun hr => Spurious.spurious_stub_bounded hr h0 (Nat.le_trans spurious_le_max hc)⟩

/-- info: 'Arch.Stub.stubs_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stubs_bounded

end Arch.Stub
