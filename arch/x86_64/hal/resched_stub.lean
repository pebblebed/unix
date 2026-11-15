-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_post

/-!
# arch/x86_64/hal/resched_stub.lean

The reschedule interrupt's stub (hal/apic.c, `resched_handler`;
PLAN.md X11a, X10's row 11) as one program with its callee's body in
it, and the theorem that it ends within `STUB_RESCHED_MAX` of its own
steps, waiting on nobody:

    resched_handler
      sched_resched_stub()       scheduler/sched.c, trusted
        c = me();
        c->need_resched = 1;
        c->resched_ipis++;
      apic_eoi();                one wrmsr

`sched_resched_stub` is trusted C of three lines, two stores and a
load, counted by reading and written here as its text has them; its
axiom line is arch/x86_64/INVARIANTS.md's, the stubs' line under
"Constants". Counted and not emitted for the reason timer_stub.lean
gives: it sits in sched.c among trusted functions, and every path of
its text is in the statement.

What is proved: `prog_ok` (no way back), `rank_zero` and so
`resched_stub_bounded`, in the form of timer_stub.lean's.
-/

set_option warningAsError true

namespace Arch.Stub.Resched
open Model Arch.Stub

/-- `sched_resched_stub()` (scheduler/sched.c). -/
def reschedStub : Stmt :=
  .seq (meS "c")
    (.seq (.store (Ref.at "need_resched" (.var "c")) (.lit 1))
      (.seq (.load "ri" (Ref.at "resched_ipis" (.var "c")))
        (.store (Ref.at "resched_ipis" (.var "c")) (.add (.var "ri") (.lit 1)))))

/-- `resched_handler`. -/
def handler : Stmt := .seq (.call "sched_resched_stub()" reschedStub) eoi

def prog : List Instr := compile handler 0

theorem calls_eq : callTexts handler = ["sched_resched_stub()", "apic_eoi()"] := by decide

theorem prims_eq : prims handler = ["wrmsr(X2APIC_EOI)"] := by decide

/-- No way back: no loop and no switch. -/
theorem prog_ok : lineOK prog = true := by decide +kernel

/-- The most steps the reschedule stub takes, from its first
instruction to its return. -/
def STUB_RESCHED_MAX : Nat := 5

theorem rank_zero : rank prog 0 = STUB_RESCHED_MAX := by decide +kernel

/-- **The reschedule stub ends within `STUB_RESCHED_MAX` of its own
steps, waiting on nobody**, whatever happens between them that leaves
its own pc and locals. -/
theorem resched_stub_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0) (hc : STUB_RESCHED_MAX ≤ c) :
    (s'.cpu k).pc = prog.length :=
  ends_within prog_ok hr h0 (by rw [rank_zero]; exact hc)

/-- The ranking itself (recipe 11), for `Ranked.bound`. -/
theorem resched_stub_ranked {n : Nat} (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (Pend prog k) (fun _ j => j = k) (fun s m => m = rank prog (s.cpu k).pc) :=
  ranked prog_ok s0 k

/-- info: 'Arch.Stub.Resched.resched_stub_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms resched_stub_bounded

end Arch.Stub.Resched
