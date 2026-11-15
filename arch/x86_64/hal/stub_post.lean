-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_line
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

`sched_stub_wake` is always called here with `d` this CPU, so its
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

/-- `sched_stub_wake(t, d)`: the wake CAS; if it won, the push and the
need-resched store here or the reschedule interrupt there. -/
def stubWake : Stmt :=
  .seq (.call "thread_wake(t)" Threads.wake)
    (.ite (.eq (.var "old") (.lit Threads.BLOCKED))
      (.seq (.call "wakelist_push(t, d)" Scheduler.WakeList.push)
        (.seq (meS "m")
          (.ite (.eq (.var "d") (.var "m"))
            (.seq (meS "m") (.store (Ref.at "need_resched" (.var "m")) (.lit 1)))
            (.call "smp_send_resched(d)" sendResched))))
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
