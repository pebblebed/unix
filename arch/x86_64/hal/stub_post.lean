-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_line
import model.Run
import threads.thread
import scheduler.wakelist

/-!
# arch/x86_64/hal/stub_post.lean

The part three stubs share (the timer's, the serial port's and the
keyboard's, PLAN.md X11a): a handoff's post and the stub wake it may
make, as one statement with its callees' bodies in it, for
timer_stub.lean, serial_stub.lean and keyboard_stub.lean to inline.

    handoff_post(flag, t)              time/handoff.c, emitted
      old = fetch_or(flag, 1)          one RMW
      if (old & HANDOFF_WAITING)
        sched_stub_wake(t, this_ccb()) scheduler/sched.c, trusted
          thread_wake(t)               threads/thread.lean's `wake`
          if it won:
            if (t->pinned_cpu) d = t->pinned_cpu
            wakelist_push(t, d)        scheduler/wakelist.lean's `push`
            if (d == me()) me()->need_resched = 1
            else smp_send_resched(d)   hal/smp.c: the id, the ICR write

Where a callee has a model its text is used: the CAS is
`Threads.wake`, the push `Scheduler.WakeList.push`, word for word.
time/handoff.lean has the post as one atomic step of its own machine
(`post`), not in this language, which has no fetch-or: here it is one
instruction whose result is any value (`choose`), which is what the
bound needs of it, since the rank reads no value (stub_line.lean).
The rest is trusted C, counted by reading and written here as its
text has it, one model instruction a load, a store, a test, an RMW or
`me()` (`cpu_id()`'s one load of %gs:0); `wrmsr` is a primitive of
one step (arch/x86_64/INVARIANTS.md, "Constants", the stubs' line).

`sched_stub_wake` is called here on a thread pinned to this CPU, so its
`smp_send_resched` arm is not taken; it is in the text, and counted,
since the bound is over the text's every path.
-/

set_option warningAsError true

namespace Arch.Stub
open Model

/-- `me()`, `this_ccb()`: the CPU's own record, one load of %gs:0. -/
def meS (x : String) : Stmt := .assign x .cpu

/-- `smp_send_resched(d)`: the target's APIC id, then the ICR's
`wrmsr`, which does not wait (x2APIC has no delivery-status poll). -/
def sendResched : Stmt :=
  .seq (.load "aid" (Ref.at "apic_id" (.var "d"))) (.prim "wrmsr(X2APIC_ICR)")

/-- CCBs are indexed from zero. Encode a nullable pointer as
zero for NULL and the index plus one for a pin, including CPU 0. -/
def wakeTarget : Stmt :=
  .seq (.load "home" (Ref.at "pinned_cpu" (.var "t")))
    (.ite (.ne (.var "home") (.lit 0))
      (.assign "d" (.sub (.var "home") (.lit 1))) .skip)

/-- The immutable pin alone determines the destination when set.
Without a pin the caller's choice stands. -/
theorem wake_destination (id : Nat) (g : Store) (l : String → Nat) :
    (Run.evalS id 3 wakeTarget g l).map (fun o => o.l "d") =
      some (match g "pinned_cpu" (l "t") with
            | 0 => l "d"
            | home + 1 => home) := by
  cases h : g "pinned_cpu" (l "t") <;>
    simp [wakeTarget, Run.evalS, Run.atom, Run.cpuOf, execInstr,
      Cond.eval, Expr.eval, h, upd]

/-- A successful wake pushes and signals the same destination. -/
def stubWake : Stmt :=
  .seq (.call "thread_wake(t)" Threads.wake)
    (.ite (.eq (.var "old") (.lit Threads.BLOCKED))
      (.seq wakeTarget
        (.seq (.call "wakelist_push(t, d)" Scheduler.WakeList.push)
          (.seq (meS "m")
            (.ite (.eq (.var "d") (.var "m"))
              (.seq (meS "m") (.store (Ref.at "need_resched" (.var "m")) (.lit 1)))
              (.call "smp_send_resched(d)" sendResched)))))
      .skip)

/-- `handoff_post(flag, t)`: the fetch-or, and the wake if the thread
was waiting in its loop (bit `HANDOFF_WAITING`, 2). -/
def post : Stmt :=
  .seq (.choose "o" (.lit 4))
    (.ite (.lt (.lit 1) (.mod (.var "o") (.lit 4)))
      (.seq (meS "d") (.call "(void)sched_stub_wake(t, this_ccb())" stubWake))
      .skip)

/-- `apic_eoi()`: one `wrmsr`. -/
def eoi : Stmt := .call "apic_eoi()" (.prim "wrmsr(X2APIC_EOI)")

theorem post_calls : callTexts post =
    ["(void)sched_stub_wake(t, this_ccb())", "thread_wake(t)", "wakelist_push(t, d)",
     "smp_send_resched(d)"] := by decide

end Arch.Stub
