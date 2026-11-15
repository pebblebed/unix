-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_post

/-!
# arch/x86_64/hal/serial_stub.lean

The serial port's stub (hal/serial.c, `serial_stub`; PLAN.md X11a,
X10's row 13) as one program with its callees' bodies in it, and the
theorem that it ends within `STUB_SERIAL_MAX` of its own steps,
waiting on nobody:

    serial_stub
      if (serial_thread != THREAD_NONE)
          handoff_post(&serial_pending, serial_thread);
                            stub_post.lean: post, wake
      apic_eoi();           one wrmsr

The post and the wake it may make are stub_post.lean's `post`
(thread.lean's CAS, wakelist.lean's push, sched_stub_wake's tail).
The stub's own two lines are trusted C counted by reading, written
here as the text has them (the thread's word read twice, as the C
reads it: in the test and as the argument); their axiom line is
arch/x86_64/INVARIANTS.md's, the stubs' line under "Constants".

What is proved: `prog_ok` (no way back), `rank_zero` (the longest
path is `STUB_SERIAL_MAX` instructions) and so `serial_stub_bounded`, in
the form of timer_stub.lean's: from pc 0, `STUB_SERIAL_MAX` steps of
its own, whatever happens between them, end it.
-/

set_option warningAsError true

namespace Arch.Stub.Serial
open Model Arch.Stub

/-- `serial_stub`: post to the thread if there is one, then the EOI. -/
def handler : Stmt :=
  .seq (.seq (.load "tt" (Ref.scalar "serial_thread"))
    (.ite (.ne (.var "tt") (.sym "THREAD_NONE" 0))
      (.seq (.load "t" (Ref.scalar "serial_thread"))
        (.call "handoff_post(&serial_pending, serial_thread)" post))
      .skip))
    eoi

def prog : List Instr := compile handler 0

theorem calls_eq : callTexts handler =
    ["handoff_post(&serial_pending, serial_thread)", "(void)sched_stub_wake(t, this_ccb())",
     "thread_wake(t)", "wakelist_push(t, d)", "smp_send_resched(d)", "apic_eoi()"] := by decide

theorem prims_eq : prims handler = ["wrmsr(X2APIC_ICR)", "wrmsr(X2APIC_EOI)"] := by decide

/-- No way back: no loop and no switch. -/
theorem prog_ok : lineOK prog = true := by decide +kernel

/-- The most steps the serial port's stub takes, from its first
instruction to its return. -/
def STUB_SERIAL_MAX : Nat := 20

theorem rank_zero : rank prog 0 = STUB_SERIAL_MAX := by decide +kernel

/-- **The serial port's stub ends within `STUB_SERIAL_MAX` of its own
steps, waiting on nobody**, whatever happens between them that leaves
its own pc and locals. -/
theorem serial_stub_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0) (hc : STUB_SERIAL_MAX ≤ c) :
    (s'.cpu k).pc = prog.length :=
  ends_within prog_ok hr h0 (by rw [rank_zero]; exact hc)

/-- The ranking itself (recipe 11), for `Ranked.bound`. -/
theorem serial_stub_ranked {n : Nat} (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (Pend prog k) (fun _ j => j = k) (fun s m => m = rank prog (s.cpu k).pc) :=
  ranked prog_ok s0 k

/-- info: 'Arch.Stub.Serial.serial_stub_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms serial_stub_bounded

end Arch.Stub.Serial
