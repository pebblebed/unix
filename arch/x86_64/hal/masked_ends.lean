-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_post

/-!
# arch/x86_64/hal/masked_ends.lean

The masked stretches around a pass of the scheduler (PLAN.md, X11d;
X10's row 16), each as one program with the pass a `prim` of one
step, and the theorem that it ends within its constant of its CPU's
own steps, waiting on nobody: the stretch from the mask to the call
of `schedule` and from `schedule`'s return to the unmask, both
within the one constant. The pass itself is
scheduler/whole3_live.lean's `schedule_bounded`; the stretch that
crosses a switch ends in the suffix of the thread switched to, which
is another of these programs (arch/x86_64/hal/intr_off_max.lean has
the composition).

    sched_idle_loop      scheduler/sched.c: one round, to intr_wait
    sched_yield          sched.c; and sys_sched_yield (proc/sys.c),
                         sleepq_block (scheduler/sleepq_prims.h),
                         sched_block (concurrency/turnstile_prims.h):
                         the same three lines
    preempt_enable       concurrency/corelock_prims.h: the end of
                         every core lock's release and of sched_wake
    sched_irq_exit       sched.c: the interrupt's and the system
                         call's exit, to its schedule
    handoff_loop         time/handoff.c: the block, from its mask
    sleep_ticks          time/callout_glue.c: callout_set a prim
                         (time/callout_bound.lean has its section)
    thread_start         sched.c: sched_finish and the unmask
    make_runnable_here   sched.c: the wake CAS, pin if requested,
                         enqueue_here a prim
    thread_exit          threads/thread_life.c: whole, since its
                         push is one exchange and the link's store
                         (PLAN.md, X12d; until then a loop, counted
                         here for one trip, the rest a hypothesis)

All of it is trusted C, or emitted C read as text (thread_exit,
intr.c), a few lines each inside files of other functions; written
here as its text has it, a load, store, test or read-modify-write an
instruction, `me()` one, and counted by reading (the axiom line is
arch/x86_64/INVARIANTS.md's, "the masked ends", under "Constants").
The flag's helpers are hal/intr.c's, emitted from intr.lean, which
counts them in its own machine (`disable_steps` 3, `set_steps` 2,
`wait_steps` 2); here they are their statements: the read of the
flag (any answer), the `cli`, the return; the test and the `sti` or
`cli`; `sti` and `hlt`. The handoff's fetch-and is one instruction
of any result (model/Lang.lean has no fetch-and), as stub_post.lean
has the fetch-or.

What is proved: each program has no way back (`*_ok`), and so ends
within its longest path (`*_bounded`, by stub_line.lean); `ENDS_MAX`
is the largest (`ends_le`). What is not: that the C has these paths
(read), and what `schedule`, `callout_set`, `enqueue_here`
and `sched_finish` do in their one step (their own modules).
-/

set_option warningAsError true

namespace Arch.Masked
open Model Arch.Stub

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `was = intr_disable()` (hal/intr.c): the flag read, `cli`, the
return. -/
def intrDisable (was : String) : Stmt :=
  .call s!"{was} = intr_disable()"
    (seqs [.choose "f" (.lit 2), .prim "cli()", .assign was (.var "f")])

/-- `intr_set(was)`: the test, and `sti` or `cli`. -/
def intrSet (was : String) : Stmt :=
  .call s!"intr_set({was})" (.ite (.ne (.var was) (.lit 0)) (.prim "sti()") (.prim "cli()"))

/-- `intr_set(true)`. -/
def intrOn : Stmt := .call "intr_set(true)" (.ite .tt (.prim "sti()") (.prim "cli()"))

/-- `intr_wait()`: `sti; hlt`. -/
def intrWait : Stmt := .call "intr_wait()" (.seq (.prim "sti()") (.prim "hlt()"))

/-- One round of `sched_idle_loop`. -/
def idle : Stmt := seqs [intrDisable "was", .prim "schedule(SCHED_YIELD)", intrWait]

/-- `sched_yield`, `sys_sched_yield`, `sleepq_block`, `sched_block`. -/
def yield : Stmt := seqs [intrDisable "was", .prim "schedule(how)", intrSet "was"]

/-- `preempt_enable`. -/
def preemptEnable : Stmt := seqs [
  intrDisable "was",
  meS "c",
  .load "pc" (Ref.at "preempt_count" (.var "c")),
  .store (Ref.at "preempt_count" (.var "c")) (.sub (.var "pc") (.lit 1)),
  .load "nr" (Ref.at "need_resched" (.var "c")),
  .ite (.and (.eq (.var "pc") (.lit 1)) (.ne (.var "nr") (.lit 0)))
    (.prim "schedule(SCHED_YIELD)") .skip,
  intrSet "was"]

/-- `sched_irq_exit`. -/
def irqExit : Stmt := seqs [
  meS "c",
  .load "nr" (Ref.at "need_resched" (.var "c")),
  .load "pc" (Ref.at "preempt_count" (.var "c")),
  .ite (.and (.ne (.var "nr") (.lit 0)) (.eq (.var "pc") (.lit 0)))
    (.prim "schedule(SCHED_YIELD)") .skip]

/-- `handoff_loop`'s block: from its mask round to `intr_set(1)`. -/
def handoffBlock : Stmt := seqs [
  intrDisable "was",
  .load "y" (Ref.scalar "flag"),
  .ite (.eq (.var "y") (.lit 0))
    (seqs [.store (Ref.scalar "flag") (.sym "HANDOFF_WAITING" 2),
           .prim "schedule(SCHED_BLOCK)",
           .choose "o" (.lit 4)])
    .skip,
  intrOn]

/-- `sleep_ticks`, from its mask to its `intr_set`. The cancel of its
callout that follows (time/callout_glue.c, since X12a (i)) is made
unmasked and is no part of this stretch. -/
def sleepTicks : Stmt := seqs [
  intrDisable "was",
  meS "c",
  .load "cur" (Ref.at "current" (.var "c")),
  .prim "callout_set(&co, ticks, sleep_wake, cur)",
  .prim "schedule(SCHED_BLOCK)",
  intrSet "was"]

/-- `thread_start`, to its unmask. -/
def threadStart : Stmt := .seq (.prim "sched_finish()") intrOn

/-- Record the CCB under the mask, with the nullable encoding
used by `wakeTarget`. The C code stores the pointer itself. -/
def bindPin : Stmt :=
  .seq (meS "c")
    (.ite (.ne (.var "pin") (.lit 0))
      (.store (Ref.at "pinned_cpu" (.var "t"))
        (.add (.var "c") (.lit 1))) .skip)

theorem bind_pin (id : Nat) (g : Store) (l : String → Nat)
    (pin : l "pin" ≠ 0) :
    (Run.evalS id 3 bindPin g l).map
      (fun o => o.g "pinned_cpu" (l "t")) = some (id + 1) := by
  simp [bindPin, meS, Run.evalS, Run.atom, Run.cpuOf, execInstr,
    Cond.eval, Expr.eval, upd, pin]

/-- `make_runnable_here`. -/
def makeRunnable : Stmt := seqs [
  intrDisable "was",
  .call "thread_wake(t)" Threads.wake,
  .ite (.eq (.var "old") (.lit Threads.BLOCKED)) .skip (.prim "panic"),
  bindPin,
  .prim "enqueue_here(t, c, false)",
  intrSet "was"]

/-- `thread_exit`, to its switch: the push is one exchange and the
store of the link, and there is no loop (threads/thread_life.lean,
whose own program has the same straight line: threads/
thread_exit_bound.lean). -/
def exitOnce : Stmt := seqs [
  intrDisable "_",
  meS "c",
  .load "xt" (Ref.at "current" (.var "c")),
  .xchg "xold" (Ref.scalar "thread_zombies") (.var "xt"),
  .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),
  .assign "st" (.sym "SCHED_BLOCK" 1),
  .assign "sq" (.lit 0),
  meS "c",
  .store (Ref.at "block_lock" (.var "c")) (.var "sq"),
  .prim "schedule(st)"]

/-! ## Each ends within its constant -/

def idleProg : List Instr := compile idle 0
theorem idle_ok : lineOK idleProg = true := by decide +kernel
/-- The most steps of a round of the idle loop, the pass one of them. -/
def IDLE_MAX : Nat := 6
theorem idle_rank : rank idleProg 0 = IDLE_MAX := by decide +kernel
theorem idle_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run idleProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : IDLE_MAX ≤ c) :
    (s'.cpu k).pc = idleProg.length :=
  ends_within idle_ok hr h0 (by rw [idle_rank]; exact hc)

def yieldProg : List Instr := compile yield 0
theorem yield_ok : lineOK yieldProg = true := by decide +kernel
/-- The most steps of a yield or a block, the pass one of them. -/
def YIELD_MAX : Nat := 7
theorem yield_rank : rank yieldProg 0 = YIELD_MAX := by decide +kernel
theorem yield_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run yieldProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : YIELD_MAX ≤ c) :
    (s'.cpu k).pc = yieldProg.length :=
  ends_within yield_ok hr h0 (by rw [yield_rank]; exact hc)

def preemptProg : List Instr := compile preemptEnable 0
theorem preempt_ok : lineOK preemptProg = true := by decide +kernel
/-- The most steps of `preempt_enable`, the pass one of them. -/
def PREEMPT_ENABLE_MAX : Nat := 13
theorem preempt_rank : rank preemptProg 0 = PREEMPT_ENABLE_MAX := by decide +kernel
theorem preempt_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run preemptProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : PREEMPT_ENABLE_MAX ≤ c) :
    (s'.cpu k).pc = preemptProg.length :=
  ends_within preempt_ok hr h0 (by rw [preempt_rank]; exact hc)

def irq_exitProg : List Instr := compile irqExit 0
theorem irq_exit_ok : lineOK irq_exitProg = true := by decide +kernel
/-- The most steps of `sched_irq_exit`, the pass one of them. -/
def IRQ_EXIT_MAX : Nat := 6
theorem irq_exit_rank : rank irq_exitProg 0 = IRQ_EXIT_MAX := by decide +kernel
theorem irq_exit_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run irq_exitProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : IRQ_EXIT_MAX ≤ c) :
    (s'.cpu k).pc = irq_exitProg.length :=
  ends_within irq_exit_ok hr h0 (by rw [irq_exit_rank]; exact hc)

def handoffProg : List Instr := compile handoffBlock 0
theorem handoff_ok : lineOK handoffProg = true := by decide +kernel
/-- The most steps of the handoff's block, the pass one of them. -/
def HANDOFF_BLOCK_MAX : Nat := 12
theorem handoff_rank : rank handoffProg 0 = HANDOFF_BLOCK_MAX := by decide +kernel
theorem handoff_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run handoffProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : HANDOFF_BLOCK_MAX ≤ c) :
    (s'.cpu k).pc = handoffProg.length :=
  ends_within handoff_ok hr h0 (by rw [handoff_rank]; exact hc)

def sleepProg : List Instr := compile sleepTicks 0
theorem sleep_ok : lineOK sleepProg = true := by decide +kernel
/-- The most steps of `sleep_ticks`, the pass one of them. -/
def SLEEP_TICKS_MAX : Nat := 10
theorem sleep_rank : rank sleepProg 0 = SLEEP_TICKS_MAX := by decide +kernel
theorem sleep_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run sleepProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : SLEEP_TICKS_MAX ≤ c) :
    (s'.cpu k).pc = sleepProg.length :=
  ends_within sleep_ok hr h0 (by rw [sleep_rank]; exact hc)

def startProg : List Instr := compile threadStart 0
theorem start_ok : lineOK startProg = true := by decide +kernel
/-- The most steps of `thread_start`'s finish, the pass one of them. -/
def THREAD_START_MAX : Nat := 4
theorem start_rank : rank startProg 0 = THREAD_START_MAX := by decide +kernel
theorem start_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run startProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : THREAD_START_MAX ≤ c) :
    (s'.cpu k).pc = startProg.length :=
  ends_within start_ok hr h0 (by rw [start_rank]; exact hc)

def runnableProg : List Instr := compile makeRunnable 0
theorem runnable_ok : lineOK runnableProg = true := by decide +kernel
/-- The most steps of `make_runnable_here`, the pass one of them. -/
def MAKE_RUNNABLE_MAX : Nat := 14
theorem runnable_rank : rank runnableProg 0 = MAKE_RUNNABLE_MAX := by decide +kernel
theorem runnable_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run runnableProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : MAKE_RUNNABLE_MAX ≤ c) :
    (s'.cpu k).pc = runnableProg.length :=
  ends_within runnable_ok hr h0 (by rw [runnable_rank]; exact hc)

def exitProg : List Instr := compile exitOnce 0
theorem exit_ok : lineOK exitProg = true := by decide +kernel
/-- The most steps of `thread_exit`, the pass one of them. -/
def EXIT_MAX : Nat := 12
theorem exit_rank : rank exitProg 0 = EXIT_MAX := by decide +kernel
theorem exit_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run exitProg k s s' c) (h0 : (s.cpu k).pc = 0) (hc : EXIT_MAX ≤ c) :
    (s'.cpu k).pc = exitProg.length :=
  ends_within exit_ok hr h0 (by rw [exit_rank]; exact hc)

/-- The largest of the ends around a pass that do not loop:
`make_runnable_here`'s. -/
def ENDS_MAX : Nat :=
  max IDLE_MAX (max YIELD_MAX (max PREEMPT_ENABLE_MAX (max IRQ_EXIT_MAX (max HANDOFF_BLOCK_MAX
    (max SLEEP_TICKS_MAX (max THREAD_START_MAX MAKE_RUNNABLE_MAX))))))

theorem ends_is : ENDS_MAX = MAKE_RUNNABLE_MAX := by decide

theorem ends_le : IDLE_MAX ≤ ENDS_MAX ∧ YIELD_MAX ≤ ENDS_MAX ∧ PREEMPT_ENABLE_MAX ≤ ENDS_MAX ∧
    IRQ_EXIT_MAX ≤ ENDS_MAX ∧ HANDOFF_BLOCK_MAX ≤ ENDS_MAX ∧ SLEEP_TICKS_MAX ≤ ENDS_MAX ∧
    THREAD_START_MAX ≤ ENDS_MAX ∧ MAKE_RUNNABLE_MAX ≤ ENDS_MAX := by decide

/-- **Every end around a pass but `thread_exit`'s ends within
`ENDS_MAX` of its own steps, waiting on nobody.** -/
theorem ends_bounded {n : Nat} {k : Fin n} {s : Sys n} {c : Nat}
    (h0 : (s.cpu k).pc = 0) (hc : ENDS_MAX ≤ c) :
    (∀ {s'}, Run idleProg k s s' c → (s'.cpu k).pc = idleProg.length) ∧
    (∀ {s'}, Run yieldProg k s s' c → (s'.cpu k).pc = yieldProg.length) ∧
    (∀ {s'}, Run preemptProg k s s' c → (s'.cpu k).pc = preemptProg.length) ∧
    (∀ {s'}, Run irq_exitProg k s s' c → (s'.cpu k).pc = irq_exitProg.length) ∧
    (∀ {s'}, Run handoffProg k s s' c → (s'.cpu k).pc = handoffProg.length) ∧
    (∀ {s'}, Run sleepProg k s s' c → (s'.cpu k).pc = sleepProg.length) ∧
    (∀ {s'}, Run startProg k s s' c → (s'.cpu k).pc = startProg.length) ∧
    (∀ {s'}, Run runnableProg k s s' c → (s'.cpu k).pc = runnableProg.length) :=
  ⟨fun hr => idle_bounded hr h0 (Nat.le_trans ends_le.1 hc),
   fun hr => yield_bounded hr h0 (Nat.le_trans ends_le.2.1 hc),
   fun hr => preempt_bounded hr h0 (Nat.le_trans ends_le.2.2.1 hc),
   fun hr => irq_exit_bounded hr h0 (Nat.le_trans ends_le.2.2.2.1 hc),
   fun hr => handoff_bounded hr h0 (Nat.le_trans ends_le.2.2.2.2.1 hc),
   fun hr => sleep_bounded hr h0 (Nat.le_trans ends_le.2.2.2.2.2.1 hc),
   fun hr => start_bounded hr h0 (Nat.le_trans ends_le.2.2.2.2.2.2.1 hc),
   fun hr => runnable_bounded hr h0 (Nat.le_trans ends_le.2.2.2.2.2.2.2 hc)⟩

/-- info: 'Arch.Masked.ends_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ends_bounded

/-- info: 'Arch.Masked.exit_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exit_bounded

end Arch.Masked
