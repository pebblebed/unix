-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_line

/-!
# arch/x86_64/hal/spurious_stub.lean

The spurious interrupt's stub (hal/apic.c, `spurious_handler`;
PLAN.md X11a, X10's row 14): nothing, and no EOI, since the local
APIC does not set an in-service bit for the spurious vector. Its
program is empty, so it is at its end at its first instruction:
`STUB_SPURIOUS_MAX` is 0, and `spurious_stub_bounded` says so in the
form of timer_stub.lean's. The body (`(void)f;`) is read; its axiom
line is arch/x86_64/INVARIANTS.md's, the stubs' line under
"Constants".
-/

set_option warningAsError true

namespace Arch.Stub.Spurious
open Model Arch.Stub

/-- `spurious_handler`: nothing. -/
def handler : Stmt := .skip

def prog : List Instr := compile handler 0

theorem prog_ok : lineOK prog = true := by decide

/-- The spurious stub takes no step of its own. -/
def STUB_SPURIOUS_MAX : Nat := 0

theorem rank_zero : rank prog 0 = STUB_SPURIOUS_MAX := by decide

/-- **The spurious stub is at its end from its first instruction.** -/
theorem spurious_stub_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0) (hc : STUB_SPURIOUS_MAX ≤ c) :
    (s'.cpu k).pc = prog.length :=
  ends_within prog_ok hr h0 (by rw [rank_zero]; exact hc)

/-- info: 'Arch.Stub.Spurious.spurious_stub_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spurious_stub_bounded

end Arch.Stub.Spurious
