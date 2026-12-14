-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_max
import arch.x86_64.hal.masked_ends
import arch.x86_64.hal.fpu_masked
import arch.x86_64.hal.entry
import concurrency.xcall2_masked
import concurrency.lockorder_cost
import scheduler.whole4_pass
import scheduler.whole4_jh
import time.callout_wait_c
import vm.space_switch_masked

/-!
# arch/x86_64/hal/intr_off_max.lean

INTR_OFF_MAX, bound (INVARIANTS.md, "Interrupt latency"; PLAN.md,
X11d, X12a for the chain as it is now, X12d for its last
hypothesis; G8p, Part 2, L2 for the text and the build it is of): one
definition, `INTR_OFF_MAX n`, an expression in the tree's named
constants and the number of CPUs (the cap on threads is in no term
since X12b: the pass's drain is in batches of DRAIN_BATCH), and the
theorem that it is at least the sum of the links' bounds along every
masked stretch the kernel has (`chain_bounded`, which has no
hypothesis).

## The text and the build it is of (G8p, Part 2, L2)

Until 2026-11-28 the pass's term was scheduler/whole3_live.lean's, of
the enqueue the kernel ran before 2026-11-16 and of a build with no
lock-order checker, and so was the enqueue's in make_runnable_here's
head (loop_irq3's WORK). Since L2 both are scheduler/whole4.lean's,
the loop with the enqueue the kernel runs (it reads the thread's
level under the queue's lock), and every link in which the default
build's wrappers of the core lock, of intr_dispatch and of
user_return_prepare run masked has their steps
(concurrency/lockorder_cost.lean's counts of lockorder.c's returning
paths).

What a build charges is a parameter, `Build`: the scheduler's
`Costs` (its `core`, the cost of a tenure to those behind it, at
least CORE), the lenders beside the loop at a run-queue lock and
their call's costs and bracket, the callout lock's admission and its
record and drop, the two entry wrappers, and the longest masked part
of a wrapper alone. `INTR_OFF_MAX_OF B n` and `chain_bounded_of` are
for any `Build`; `INTR_OFF_MAX n` is the kernel's (`Build.checked`),
with the permanent lock-order checker (owner decision, 2026-11-28;
PEB-1129 removed `LOCKORDER_CHECK=0` and made `core_class` and
`mixed_check` constant-time) and with priority lending.

## The kernel lends (Linear PEB-1165)

Since the lending switch (PEB-1099, 2026-12-04) a thread that lends
priority requeues the thread it lends to under that thread's
run-queue lock, masked (scheduler/lender_prims.h), and a masked pass
or enqueue can wait behind that tenure. From 2026-12-04 to
2026-12-14 this module's figures were of the loop alone and were
numbers of the kernel before the switch. Since 2026-12-14
`Build.checked` is the lending kernel's:

* its scheduler costs are scheduler/whole4_jh.lean's `CHECKED_L`, a
  tenure's `core` the lender's 69 where the loop's is 53;
* a run-queue lock has `n + lenders n` parties where it had `n`, and
  the kernel is read at `lenders n = n`: each CPU once in its pass
  and once lending, though it is never both. THE PASS'S AND THE
  ENQUEUE'S TERMS ARE AN OVER-COUNT OF ABOUT TWO (the owner,
  2026-12-14: taken as it is; the system with one party a CPU is
  Linear PEB-1188);
* the lender's own masked stretch is a new stretch with no pass,
  `Alone.lend`: its bracket and its call.

`Build.alone` is the build before: the loop alone, no lender. Its
figure is kept as a theorem (`intr_off_max_alone_4`) for comparison
and is a bound on nothing the kernel runs.

The scope and the unit, as the owner ruled (2026-11-15): from a
CPU's first unmask after boot; panic and halt excepted (they never
unmask); in model steps of the CPU and of the CPUs it waits on.

## A masked stretch is a chain

A stretch does not end where the code that masked it ends: a pass of
the scheduler entered masked ends in the thread switched to, at
that thread's own unmask (PLAN.md, X10, item 1). So a stretch is
one of two shapes (`Shape`):

* `alone a`: masked and unmasked by one piece of code, no pass
  between (`Alone`: the system call's entry, a ring-3 fault to its
  unmask, the cross-call's push window and poll, fpu_sync,
  thread_self, the short masks, the lock-order check, user_enter,
  the address-space switch where its caller is not masked, a
  lender's requeue);
* `through h t`: a head (`Head`), from the mask to the scheduler's
  entry; a pass; and a tail (`Tail`), from the pass's return in the
  thread switched to, to its unmask. A head whose pass is not taken
  (need-resched clear) or switches to nobody goes on into its own
  tail and is within the same sum.

The heads: an interrupt (the gate, the entry asm, the router, any
stub, sched_irq_exit); a fault taken to a fix-up or a ring-3
fault's way back; the system call's exit; the plain callers (the
idle loop, the yields and blocks, preempt_enable, the handoff's
block); make_runnable_here; a callout's segment (the set's, a
round of the cancel, a section of the pass to its unmask: the
callout's function is called after the unmask since X12a (i), so no
segment holds a wake or a kick any more, and since X12c no segment
walks a list, the pass's section being at most CALLOUT_BATCH
callouts; the head is kept for the release's preempt_enable);
sleep_ticks, the set's segment and
then its block; thread_exit. The
tails: the interrupt's exit (user_return_prepare for ring 3, the
pops, iretq); the system call's; the plain callers' (the unmask
after `schedule` returns, and the restore that follows it in a
callout segment or make_runnable_here, two instructions at most);
thread_start's.

## What the theorem is of

No one program has a whole chain: scheduler/whole4.lean has the pass
and no interrupt; hal/intr.lean and time/handoff.lean have the flag
as state and no scheduler; scheduler/wakebatch_irq.lean and
concurrency/xcall2_irq.lean have masked pcs by a discipline;
hal/entry.lean has the gate's asm with its C callees one step each.
So the theorem is in two parts, and the index (Guarantees.lean,
"Interrupt latency") tells them apart:

1. Each link ends within its constant: a theorem of the link's own
   program, in its own unit, cited below under "The links" (`pass`,
   `stubs`, `callout_set`, ... and the theorems this module
   exports); or a count by reading, an axiom line of
   arch/x86_64/INVARIANTS.md, where no model has the link; or owed,
   where a model has it and no theorem bounds it yet (the callout
   lock's wait).
2. `chain_bounded`: for every shape, the sum of its links'
   constants is at most `INTR_OFF_MAX n`. This is arithmetic over
   the definitions and is proved outright.

What joins them is trusted, not proved: that the stretches are these
shapes and no others (the table of PLAN.md, X10, is complete; a
stretch crosses a switch only into a tail listed; need-resched is
clear at a release under a mask taken with the preemption count 0,
unless the masked code itself woke a thread, so `callout_set` inside
sleep_ticks does not schedule); that a link's steps in its own
program are the kernel's (a model step is a bounded number of
instructions; a `prim` or a C callee counted as one step has its own
link); and that steps awaited of other CPUs become time only under
the fairness constants (Fq, IPI_MAX), those CPUs being themselves
in stretches these constants bound.

## The two exceptions, both struck

X11d left two masked loops as hypotheses of the theorem by name
(PLAN.md, X11c's (3) and (4)). Neither is one now.

* `kick_rounds`, struck by X12a. A masked `sleepq_kick` was the
  callouts' pass running a wait's timeout under the callout lock,
  and its rounds had no bound. Since X12a (i) a callout's function
  is called after the lock's release and the unmask (time/
  callout.lean; callout_thm.lean, `fn_due`: outside every lock
  section), and the only other kick, a signal sender's, runs under
  proc_lock, unmasked (proc/proc.c; by reading). So no masked
  stretch holds a kick, none waits for a sleep-queue lock, and the
  terms that bound them are gone from the definition. The
  hypothesis was not replaced by a theorem: it is no longer needed.
  That a kick goes round at most twice (scheduler/sleepq_kick.lean)
  is of unmasked code and is not a link here.
* `exit_losses`, struck by X12d. `thread_exit`'s push was a
  compare-and-swap in a loop, and the theorem assumed it lost at
  most `EXIT_LOSSES_MAX` times, which was true of no schedule class
  the model has: records are recycled, so the cap on threads does
  not bound the losses (threads/INVARIANTS.md, "The exit's push").
  The push is the wake list's now, one exchange that cannot lose
  and the store of the link (threads/thread_life.lean and life2.lean
  with their families re-proved over it). `thread_exit` from its
  mask to its call of `schedule` is a straight line: of the emitted
  program itself, threads/thread_exit_bound.lean's `exit_bounded`
  (fifteen instructions that only go forward, whatever the other
  CPUs do); in this module's unit, masked_ends.lean's `exit_bounded`
  and `EXIT_MAX`, as for the other ends. The hypothesis, its
  constant and the theorems that carried it for any value
  (`chain_bounded_at`, `chain_bounded_free`,
  `chain_bounded_but_exit`) are deleted: `chain_bounded` is the one
  statement.

Not in the theorem at all: a stretch that never unmasks (panic, an
unexpected vector's among them since Linear PEB-1172, hal/trap.c;
the stop stub; boot.S's halt); and boot, before a CPU's first
unmask.

The pass's theorem is of at most NCPU = 4 CPUs (whole4_live.lean,
whole4_jl.lean); the definition is written for any `n`.
-/

set_option warningAsError true

namespace Arch.IntrOff
open Model

/-! ## The links' constants

Proved, in their own modules: `Arch.Stub.STUB_MAX`,
`Concurrency.XCall2.XCALL_STUB_MAX`, `XCALL_PUSH_MAX`,
`XCALL_POLL_MAX`, `Scheduler.Whole4.SCHED_MAX_OF`, `WORK_OF`,
`LEND_CALL_MAX_OF`,
`Arch.FpuDefer.FPU_SYNC_MAX`, `THREAD_SELF_MAX`,
`Time.Callout.CALLOUT_SECTION_MAX`, `CALLOUT_WAIT_OF`,
`Arch.Masked.ENDS_MAX` and its
parts, `EXIT_MAX`, `VM.Switch.SPACE_SWITCH_MAX`. Here: the entry's, the counts by reading,
and the expressions with no theorem yet. -/

/-- The gate's entry and exit asm around one interrupt or fault,
each C callee one step (hal/entry.lean, `kernel_path`, `user_path`:
the run of 64 ends at the `iretq`). -/
def ENTRY_ASM_MAX : Nat := 64

/-- `intr_dispatch`, to its handler's call and back (hal/trap.c 27
to 32, emitted from trap.lean; read: three loads, a mask, a test, the
call, the return). -/
def DISPATCH_MAX : Nat := 7

/-- `intr_dispatch` on its two routes with no handler (hal/trap.c 27
to 42; read 2026-11-28, PLAN.md, G8p, L2): a ring-3 fault's, the
handler's route with two tests more (the vector's, the ring's), 9;
a kernel fault's to a fix-up, four tests in all, the call of
`uaccess_fixup`, the test of its answer and the return, 11. Until L2
the fault's head and the ring-3 fault alone used DISPATCH_MAX, 2 and
4 too few; neither is the longest of its kind and no figure moved. -/
def DISPATCH_FAULT_MAX : Nat := 11

/-- `user_return_prepare` with one masked pass of
`proc_return_to_user`, EVERY CALLEE'S STEPS COUNTED (read
2026-11-28, PLAN.md, G8p, L2; hal/user.c 100 to 127, hal/gdt.c 78 to
81, hal/fpu.c 36 to 49, proc/signal.c 95 to 100, 149 to 153, 171 to
179 and 209 to 235, proc/sigmask.c 20 to 30 and 96 to 108,
proc/proc.c 1156 to 1159). The function's own way with no fault, 52:
its tests of the frame and the thread (15), `tss_set_rsp0` (4), the
store, the comparison of the spaces (3), `space_switch`
(`SPACE_SWITCH_MAX`, 9, a theorem), `fpu_user_return` on its longer
branch (15), the TLS base (2), the call of the pass and the return.
The pass's last round, 70: `thread_self` (8), the group's and the
stop's tests (`leaving` 9, `proc_is_stopped` 5), the pending words
against the mask (6), and `syscall_no_handler` on its longest way, a
restart and a saved mask put back (39). A round that takes a signal,
parks or exits unmasks first, and the stretch from its
`intr_disable` back is no longer than this. Until L2 this constant
was 40: the same text with each callee one step; the callees' steps
were in no term. -/
def USER_RETURN_MAX : Nat := 122

/-- An edge of hal/user_entry.S: the system call's entry to its
`sti`; its exit from `cli` to `sysretq`; `user_enter` and
`user_return_to` to their jump. Each at most 27 instructions, a C
callee one (read). -/
def SYSCALL_EDGE_MAX : Nat := 27

/-- A ring-3 fault in `user_fault`: to its `intr_set(true)`, and
from its `intr_disable` back (hal/user.c; read). -/
def USER_FAULT_MAX : Nat := 8

/-- `uaccess_fixup`: the walk of the table of user-access sites, two
of them (hal/uaccess_table.lean, `image_sites`), a trip three
instructions (hal/uaccess_fixup.lean has the program; read). -/
def UACCESS_FIX_MAX : Nat := 12

/-- The lender's bracket around its requeue (scheduler/lender_prims.h,
`lender_requeue`, inlined in the emitted `sched_relevel`), masked,
without the call it brackets: from `intr_disable`'s `cli` to the call
of `sched_requeue_lent`, 12 instructions (the helper's `cli`, `pop`,
`ret`; the flag kept, this CPU's ccb, the test of its lender word,
its store, the argument, the call), and from that call's return to
`intr_set`'s `sti`, 14 (the answer kept, the ccb, the test, the
store, the flag, the call; the helper's `push`, `mov`, `test`, `je`,
`sti`). Read from build/kernel.elf's disassembly, 2026-12-05 and
again 2026-12-14: trusted C in no listing, so a count by reading, an
axiom line of arch/x86_64/INVARIANTS.md. -/
def LEND_BRACKET_MAX : Nat := 26

/-- The most core locks a CPU holds (concurrency/lockorder.c). -/
abbrev CORE_DEPTH : Nat := Concurrency.LockOrder.CORE_DEPTH

/-- What a build adds to the links: the scheduler's costs, and the
lock-order wrappers' steps where a link's own count or theorem has
none. -/
structure Build where
  /-- A pass's and an enqueue's charges, and a tenure's cost to those
  behind it (scheduler/whole4_live.lean). -/
  sched : Scheduler.Whole4.Costs
  /-- The lenders beside `n` CPUs at a run-queue lock: none in a
  build that does not lend. -/
  lenders : Nat → Nat
  /-- A lender's own call's costs: its admission is the lent one's
  (scheduler/whole4_jh.lean). -/
  lend : Scheduler.Whole4.Costs
  /-- The masked bracket around a lender's call. -/
  lendBracket : Nat
  /-- The callout lock's admission, wrapper entry to the ticket. -/
  calloutAdm : Nat
  /-- The record and the drop in each tenure of a callout lock. -/
  callout : Time.Callout.Charges
  /-- `__wrap_intr_dispatch` to its call, and after it. -/
  dispatch : Nat
  dispatchBack : Nat
  /-- `__wrap_user_return_prepare` after its call. -/
  userReturn : Nat
  /-- The longest masked part of a wrapper whose caller is not masked. -/
  wrapper : Nat

open Concurrency.LockOrder in
/-- The build before the lending switch, kept for comparison: the
loop alone (permanent lock-order checker; PEB-1129),
concurrency/lockorder_cost.lean's counts. A callout lock's drop is the
newest entry's (the segment is masked and takes no other lock; by
reading). -/
def Build.alone : Build :=
  { sched := Scheduler.Whole4.CHECKED, lenders := fun _ => 0,
    lend := Scheduler.Whole4.CHECKED, lendBracket := 0,
    calloutAdm := ADMISSION_CALLOUT,
    callout := ⟨recordPath.length, dropCost 1 0⟩, dispatch := dispatchWrapIn.length,
    dispatchBack := dispatchWrapBack.length, userReturn := userReturnWrap.length,
    wrapper := WRAPPER_MASKED_MAX }

/-- The kernel's build: the same checker, and priority lending
(Linear PEB-1099, PEB-1165). A tenure of a run-queue lock is the
lender's requeue's, and beside `n` CPUs are `n` lenders: a CPU is in
its pass or lending and never both, and is counted as both. -/
def Build.checked : Build :=
  { Build.alone with
    sched := Scheduler.Whole4.CHECKED_L, lenders := fun n => n,
    lend := Scheduler.Whole4.LEND_K, lendBracket := LEND_BRACKET_MAX }

/-- The parties at a run-queue lock: the CPUs and the lenders. -/
def Build.parties (B : Build) (n : Nat) : Nat := n + B.lenders n

/-- A masked part of the lock-order check in a caller that is not
masked, in the default build: the order check over a full record, the
record, or the drop of the oldest entry of a full record
(concurrency/lockorder_cost.lean, `WRAPPER_MASKED_MAX`: 213, the drop;
until L2 this was 8 + 12 * CORE_DEPTH = 200, read for the check alone
and less than the drop's worst). -/
def LOCKORDER_MAX : Nat := Build.checked.wrapper

/-- The short masks: preempt_disable, thread_may_block, the
sleeper's reads: the flag's two helpers around at most three loads
and a store (PLAN.md, X11b's axiom lines). -/
def SHORT_MAX : Nat := 9

/-- Any stub: the five handlers', or the cross-call's. -/
def STUB_ANY_MAX (n : Nat) : Nat := max Arch.Stub.STUB_MAX (Concurrency.XCall2.XCALL_STUB_MAX n)

/-- A pass: `schedule` to `sched_finish`'s return in the thread
switched to, with what the build charges its steps, behind every
party at a run-queue lock, and with fpu_sync's body where the pass's
program has one step for it. -/
def PASS_MAX_OF (B : Build) (n : Nat) : Nat :=
  Scheduler.Whole4.SCHED_MAX_OF B.sched (B.parties n) + Arch.FpuDefer.FPU_SYNC_MAX

/-- A lender's requeue, mask to unmask: its bracket and its call
(scheduler/whole4_jq.lean, `LEND_CALL_MAX_OF`: its way to the lock,
its lent admission, the tenures of every other party, its own, its
way back). The model's call begins at relevel's choice of a thread
and moves a lending count before the requeue, which the kernel does
before the mask: the term is of more than the masked text has. No
stretch in a build with no lender. -/
def LEND_MAX_OF (B : Build) (n : Nat) : Nat :=
  if B.lenders n = 0 then 0
  else B.lendBracket + Scheduler.Whole4.LEND_CALL_MAX_OF B.lend (B.parties n)

/-! ### The callout lock -/

/-- From a callout segment's mask to its ticket: the mask, the CPU,
preempt_disable, the fetch-and-add (time/callout.lean, pcs 91 to 94;
read: four instructions that wait on nobody). Until X12c this
constant was 11 and counted the spin's own instructions too, which
are now in the wait's theorem. -/
def CALLOUT_ENTER_MAX : Nat := 4
/-- A tenure of the callout lock, as those behind it see it: the end
of its holder's spin once its ticket is served, six steps at most,
and the section to its unmask (callout_wait.lean's `spin` and
callout_bound.lean's `rk`). Until X12a (i) the pass's round held the
function's run too, a wake or a kick with its waits behind the
sleep-queue lock; until X12c a section walked its list. -/
def CALLOUT_TENURE_MAX : Nat := 6 + Time.Callout.CALLOUT_SECTION_MAX
/-- A callout segment, mask to unmask: the way to its ticket, at most
n - 1 tenures ahead of its own (a cancel takes the arming CPU's lock
from any CPU), and its own. The wait is a theorem of this lock since
X12c (`callout_wait`, `callout_seg_eq`). -/
def CALLOUT_SEG_PLAIN (n : Nat) : Nat := CALLOUT_ENTER_MAX + n * CALLOUT_TENURE_MAX
/-- The same in a build: the wrapper's admission before the ticket
(its own preempt_disable and the fetch counted there too, so twice),
and its record and its drop in each of the n tenures
(time/callout_wait_c.lean, `lock_wait_charged`, `callout_seg_eq`). -/
def CALLOUT_SEG_OF (B : Build) (n : Nat) : Nat :=
  CALLOUT_ENTER_MAX + B.calloutAdm + n * (CALLOUT_TENURE_MAX + B.callout.record + B.callout.drop)

/-! ## The shapes -/

/-- From the mask to the scheduler's entry. -/
inductive Head where
  | interrupt | fault | sysexit | plain | runnable | callout | sleep | exit
  deriving DecidableEq

/-- From the pass's return in the thread switched to, to its
unmask. -/
inductive Tail where
  | interrupt | syscall | plain | start
  deriving DecidableEq

/-- Masked and unmasked with no pass between. -/
inductive Alone where
  | sysentry | userfault | push | poll | fpu | self | short | lockorder | userenter | switch
  | lend
  deriving DecidableEq

def Head.cost (B : Build) (n : Nat) : Head → Nat
  | .interrupt => ENTRY_ASM_MAX + (DISPATCH_MAX + B.dispatch + B.dispatchBack) + STUB_ANY_MAX n +
      Arch.Masked.IRQ_EXIT_MAX
  | .fault => ENTRY_ASM_MAX + (DISPATCH_FAULT_MAX + B.dispatch + B.dispatchBack) +
      (UACCESS_FIX_MAX + USER_FAULT_MAX) + Arch.Masked.IRQ_EXIT_MAX
  | .sysexit => SYSCALL_EDGE_MAX + Arch.Masked.IRQ_EXIT_MAX
  | .plain => Arch.Masked.ENDS_MAX
  | .runnable => Arch.Masked.MAKE_RUNNABLE_MAX +
      Scheduler.Whole4.WORK_OF B.sched (B.parties n) + Arch.Masked.PREEMPT_ENABLE_MAX
  | .callout => CALLOUT_SEG_OF B n + Arch.Masked.PREEMPT_ENABLE_MAX
  | .sleep => Arch.Masked.SLEEP_TICKS_MAX + CALLOUT_SEG_OF B n +
      Arch.Masked.PREEMPT_ENABLE_MAX
  | .exit => Arch.Masked.EXIT_MAX

/-- Both ring-3 tails return through user_return_prepare's wrapper.
The interrupt's tail has nothing of the dispatch's: the thread
switched to left by sched_irq_exit, which entry.S calls after
intr_dispatch and its wrapper have returned (they are the head's). -/
def Tail.cost (B : Build) : Tail → Nat
  | .interrupt => ENTRY_ASM_MAX + (USER_RETURN_MAX + B.userReturn)
  | .syscall => SYSCALL_EDGE_MAX + (USER_RETURN_MAX + B.userReturn) + ENTRY_ASM_MAX
  | .plain => Arch.Masked.ENDS_MAX + 2
  | .start => Arch.Masked.THREAD_START_MAX

def Alone.cost (B : Build) (n : Nat) : Alone → Nat
  | .sysentry => SYSCALL_EDGE_MAX
  | .userfault => ENTRY_ASM_MAX + (DISPATCH_FAULT_MAX + B.dispatch + B.dispatchBack) + USER_FAULT_MAX
  | .push => Concurrency.XCall2.XCALL_PUSH_MAX
  | .poll => Concurrency.XCall2.XCALL_POLL_MAX n
  | .fpu => Arch.FpuDefer.FPU_SYNC_MAX
  | .self => Arch.FpuDefer.THREAD_SELF_MAX
  | .short => SHORT_MAX
  | .lockorder => B.wrapper
  | .userenter => SYSCALL_EDGE_MAX + (USER_RETURN_MAX + B.userReturn) + ENTRY_ASM_MAX
  | .switch => VM.Switch.SPACE_SWITCH_MAX
  | .lend => LEND_MAX_OF B n

def Head.all : List Head :=
  [.interrupt, .fault, .sysexit, .plain, .runnable, .callout, .sleep, .exit]
def Tail.all : List Tail := [.interrupt, .syscall, .plain, .start]
def Alone.all : List Alone :=
  [.sysentry, .userfault, .push, .poll, .fpu, .self, .short, .lockorder, .userenter, .switch,
    .lend]

theorem Head.mem_all (h : Head) : h ∈ Head.all := by cases h <;> decide
theorem Tail.mem_all (t : Tail) : t ∈ Tail.all := by cases t <;> decide
theorem Alone.mem_all (a : Alone) : a ∈ Alone.all := by cases a <;> decide

/-- The largest of a list. -/
def maxOf (l : List Nat) : Nat := l.foldr max 0

theorem le_maxOf : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ maxOf l
  | [], _, h => by simp at h
  | a :: l, x, h => by
    have e : maxOf (a :: l) = max a (maxOf l) := rfl
    rcases List.mem_cons.1 h with e' | e'
    · rw [e, e']; exact Nat.le_max_left _ _
    · have := le_maxOf e'
      rw [e]; exact Nat.le_trans this (Nat.le_max_right _ _)

/-- The longest head. -/
def HEAD_MAX_OF (B : Build) (n : Nat) : Nat := maxOf (Head.all.map (Head.cost B n))
/-- The longest tail. -/
def TAIL_MAX_OF (B : Build) : Nat := maxOf (Tail.all.map (Tail.cost B))
/-- The longest stretch with no pass. -/
def ALONE_MAX_OF (B : Build) (n : Nat) : Nat := maxOf (Alone.all.map (Alone.cost B n))

/-- A masked stretch, as PLAN.md's X10 (row 16 and item 1) has them. -/
inductive Shape where
  | alone (a : Alone)
  | through (h : Head) (t : Tail)

/-- The sum of a stretch's links' bounds. -/
def Shape.cost (B : Build) (n : Nat) : Shape → Nat
  | .alone a => a.cost B n
  | .through h t => h.cost B n + PASS_MAX_OF B n + t.cost B

/-! ## The definition -/

/-- INTR_OFF_MAX of a build: the longest stretch with no pass, or the
longest head, a pass and the longest tail. -/
def INTR_OFF_MAX_OF (B : Build) (n : Nat) : Nat :=
  max (ALONE_MAX_OF B n) (HEAD_MAX_OF B n + PASS_MAX_OF B n + TAIL_MAX_OF B)

/-- The kernel's build's terms. -/
def PASS_MAX (n : Nat) : Nat := PASS_MAX_OF Build.checked n
def CALLOUT_SEG_MAX (n : Nat) : Nat := CALLOUT_SEG_OF Build.checked n
def HEAD_MAX (n : Nat) : Nat := HEAD_MAX_OF Build.checked n
def TAIL_MAX : Nat := TAIL_MAX_OF Build.checked
def ALONE_MAX (n : Nat) : Nat := ALONE_MAX_OF Build.checked n

/-- **INTR_OFF_MAX**: the longest a CPU runs masked, from its first
unmask after boot, panic and halt excepted, in model steps of the
CPU and of the CPUs and lenders it waits on and the lock-order
checker's source steps charged to them, on `n` CPUs, of the text the
kernel runs, lending included: the longest stretch with no pass, or
the longest head, a pass and the longest tail. -/
def INTR_OFF_MAX (n : Nat) : Nat := INTR_OFF_MAX_OF Build.checked n

theorem intr_off_max_def (n : Nat) :
    INTR_OFF_MAX n = max (ALONE_MAX n) (HEAD_MAX n + PASS_MAX n + TAIL_MAX) := rfl

/-! ## The chain's theorem -/

/-- **The chain's theorem**, for any build. The links' bounds along
every masked stretch sum to at most `INTR_OFF_MAX_OF B n`. No
hypothesis: the kick's rounds are on no masked stretch (X12a (i)) and
`thread_exit`'s push has no loop to lose in (X12d). -/
theorem chain_bounded_of (B : Build) (n : Nat) (c : Shape) :
    c.cost B n ≤ INTR_OFF_MAX_OF B n := by
  unfold INTR_OFF_MAX_OF
  cases c with
  | alone a =>
    have : a.cost B n ≤ ALONE_MAX_OF B n :=
      le_maxOf (List.mem_map.2 ⟨a, a.mem_all, rfl⟩)
    exact Nat.le_trans this (Nat.le_max_left _ _)
  | through h t =>
    have h1 : h.cost B n ≤ HEAD_MAX_OF B n :=
      le_maxOf (List.mem_map.2 ⟨h, h.mem_all, rfl⟩)
    have h2 : t.cost B ≤ TAIL_MAX_OF B := le_maxOf (List.mem_map.2 ⟨t, t.mem_all, rfl⟩)
    have : h.cost B n + PASS_MAX_OF B n + t.cost B ≤
        HEAD_MAX_OF B n + PASS_MAX_OF B n + TAIL_MAX_OF B := by omega
    exact Nat.le_trans this (Nat.le_max_right _ _)

/-- **The chain's theorem, of the kernel as built.** -/
theorem chain_bounded (n : Nat) (c : Shape) : c.cost Build.checked n ≤ INTR_OFF_MAX n :=
  chain_bounded_of Build.checked n c

/-- The figure at four CPUs, in model steps and the checker's source
steps: the pass is 20 270 of it, sixteen trips of the drain, the
pick's limit (25 of it since Linear PEB-726) and the pick with the
constant-time checker inside each queue operation and inside every
tenure waited behind, of eight parties, four CPUs and four lenders,
at a tenure of the lender's 69 (`pass_max_4`); the head 1 293,
sleep_ticks behind four tenures of a callout lock, its admission 94 of
that (`head_max_4`); the tail 223, the system call's, 122 of it the
return to ring 3 with its callees counted. The pass's term counts
each CPU twice, once in its pass and once lending (Linear PEB-1165,
the owner, 2026-12-14; the tighter count is PEB-1188). Of the loop
alone, the figure stated from 2026-12-12 until then and a number of
the kernel before the lending switch, it is 11 138
(`intr_off_max_alone_4`). Before the pick's limit
(PEB-726) that was 11 113. Before PEB-1129 (constant-
time `core_class` and `mixed_check`) it was 12 012. Until L2
(2026-11-28) the figure here was 6 924, of the enqueue before
2026-11-16 and of no checker, and was not a bound on what the kernel
ran. Before X12a (i) it was 16 339 591, the callout lock's wait behind
kicks 16 079 715 of that; before X12c 309 183; before X12b 260 915. No
term has the number of callouts, threads, or adaptive lock classes. -/
theorem intr_off_max_4 : INTR_OFF_MAX 4 = 21786 := by decide +kernel

/-- Its terms at four CPUs: the pass, the largest; the head; the
tail; the longest stretch with no pass, the lender's requeue (its
bracket, 26, and its call, 1 126). -/
theorem pass_max_4 : PASS_MAX 4 = 20270 := by decide +kernel
theorem head_max_4 : HEAD_MAX 4 = 1293 := by decide +kernel
theorem tail_max_is : TAIL_MAX = 223 := by decide +kernel
theorem alone_max_4 : ALONE_MAX 4 = 1152 := by decide +kernel
theorem lend_max_4 : (Alone.lend).cost Build.checked 4 = 1152 := by decide +kernel
theorem exit_max_is : (Head.exit).cost Build.checked 4 = 12 := by decide +kernel

/-- The loop alone at four CPUs: the figures before the lending
switch's were committed. Bounds on nothing the kernel runs. -/
theorem intr_off_max_alone_4 : INTR_OFF_MAX_OF Build.alone 4 = 11138 := by decide +kernel
theorem pass_max_alone_4 : PASS_MAX_OF Build.alone 4 = 9622 := by decide +kernel

/-! ## The links, each with its theorem

The constants above that are theorems elsewhere, restated or
exported here so that this module fails to build if one is renamed
or its constant changes. -/

/-- The pass (X10's row 15) in the kernel's build:
scheduler/whole4_jh.lean's `joint_checked_pass_bounded`, of the loop
the kernel runs with `n` lenders beside its `n` CPUs, in steps of
the CPUs and lenders awaited and the checker's source steps at them,
for at most NCPU CPUs. Nothing is assumed of what the CPU holds: the
checker panics where the count needs it shallow. -/
theorem pass {n : Nat} {x : Scheduler.Whole4.Joint n n} (hn : n ≤ Scheduler.Loop.NCPU)
    (d : Fin n) (hr : Scheduler.Whole4.JReach x) (hp : (x.p.cpu d).pc = 83)
    {σ : List ((Fin n ⊕ Fin n) × Nat)} {base extra : Nat}
    (h : Scheduler.Whole4.JChecked (fun y => Scheduler.Whole4.inSched (y.p.cpu d).pc)
      (Scheduler.Whole4.JAw d) x σ base extra) :
    base + extra ≤ PASS_MAX n :=
  Nat.le_trans (Scheduler.Whole4.joint_checked_pass_bounded hn d hr hp h) (Nat.le_add_right _ _)

/-- The pass of the loop alone, in the build before the lending
switch: scheduler/whole4_pass.lean's `checked_pass_bounded`. -/
theorem pass_alone {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach Scheduler.Whole4.prog (init n) s)
    (hp : (s.cpu d).pc = 83) {σ : Trace n} {base extra : Nat}
    (h : Scheduler.Whole4.CheckedPass d s σ base extra) :
    base + extra ≤ PASS_MAX_OF Build.alone n :=
  Nat.le_trans (Scheduler.Whole4.checked_pass_bounded hn d hr hp h) (Nat.le_add_right _ _)

/-- The pass for any build whose costs the ranking admits (a tenure
at least the lender's; the serve no longer than the yielding arm),
with that build's lenders beside the loop: whole4_jl.lean's
`joint_pass_bounded`. -/
theorem pass_of (B : Build) (hK : B.sched.OK)
    (hL : Scheduler.Whole4.LENDER_TENURE_MAX ≤ B.sched.core) {n : Nat}
    {x : Scheduler.Whole4.Joint n (B.lenders n)} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Scheduler.Whole4.JReach x) (hp : (x.p.cpu d).pc = 83)
    {σ : List ((Fin n ⊕ Fin (B.lenders n)) × Nat)} {c : Nat}
    (ha : Scheduler.Whole4.JCharged B.sched (fun y => Scheduler.Whole4.inSched (y.p.cpu d).pc)
      (Scheduler.Whole4.JAw d) x σ c) : c ≤ PASS_MAX_OF B n :=
  Nat.le_trans (Scheduler.Whole4.joint_pass_bounded B.sched hK hL hn d x hr hp σ c ha)
    (Nat.le_add_right _ _)

/-- The kernel's pass is an expression in `n` and DRAIN_BATCH, of
`n + n` parties: the cap on threads is not in it. -/
theorem pass_eq (n : Nat) (hn : 0 < n) : PASS_MAX n =
    Scheduler.WakeBatch.DRAIN_BATCH * (44 + 109 * (n + n)) + 376 + 654 * (n + n) +
      Arch.FpuDefer.FPU_SYNC_MAX := by
  unfold PASS_MAX PASS_MAX_OF
  rw [show Scheduler.Whole4.SCHED_MAX_OF Build.checked.sched (Build.checked.parties n) =
    Scheduler.Whole4.SCHED_MAX_OF Scheduler.Whole4.CHECKED_L (n + n) from rfl,
    Scheduler.Whole4.sched_max_cl_eq (n + n) (by omega)]

/-- make_runnable_here's enqueue (the head `runnable`), for any build
the ranking admits, with that build's lenders beside the loop:
whole4_jl.lean's `joint_work_bounded`, from the thread's assignment
to past the preempt_enable after the release. -/
theorem runnable_work (B : Build) (hK : B.sched.OK)
    (hL : Scheduler.Whole4.LENDER_TENURE_MAX ≤ B.sched.core) {n : Nat}
    {x : Scheduler.Whole4.Joint n (B.lenders n)} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Scheduler.Whole4.JReach x) (hp : (x.p.cpu d).pc = 34)
    {σ : List ((Fin n ⊕ Fin (B.lenders n)) × Nat)} {c : Nat}
    (ha : Scheduler.Whole4.JCharged B.sched (fun y => Scheduler.Whole4.inWork (y.p.cpu d).pc)
      (Scheduler.Whole4.JAwW d) x σ c) :
    c ≤ Scheduler.Whole4.WORK_OF B.sched (B.parties n) :=
  Scheduler.Whole4.joint_work_bounded B.sched hK hL hn d x hr hp σ c ha

/-- The same in the kernel's build, the checker's steps witnessed
(scheduler/whole4_jh.lean, `joint_checked_work_bounded`). -/
theorem runnable_work_checked {n : Nat} {x : Scheduler.Whole4.Joint n n}
    (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (hr : Scheduler.Whole4.JReach x)
    (hp : (x.p.cpu d).pc = 34) {σ : List ((Fin n ⊕ Fin n) × Nat)} {base extra : Nat}
    (h : Scheduler.Whole4.JChecked (fun y => Scheduler.Whole4.inWork (y.p.cpu d).pc)
      (Scheduler.Whole4.JAwW d) x σ base extra) :
    base + extra ≤ Scheduler.Whole4.WORK_OF Build.checked.sched (Build.checked.parties n) :=
  Scheduler.Whole4.joint_checked_work_bounded hn d hr hp h

/-- A lender's requeue (the stretch `lend`) in the kernel's build:
scheduler/whole4_jh.lean's `lender_checked_call_bounded`, the call
from its entry to its return in steps of the lender and of those it
waits on with the checker's source steps at them, its own lent
admission among them; and the bracket's count beside it. -/
theorem lend_call {n : Nat} {x : Scheduler.Whole4.Joint n n} (hn : n ≤ Scheduler.Loop.NCPU)
    (j : Fin n) (hr : Scheduler.Whole4.JReach x) (hp : (x.ag j).pc = 3)
    {σ : List ((Fin n ⊕ Fin n) × Nat)} {base extra : Nat}
    (h : Scheduler.Whole4.JChecked (fun y => Scheduler.Whole4.inCall (y.ag j))
      (Scheduler.Whole4.LAw j) x σ base extra) :
    LEND_BRACKET_MAX + (base + extra) ≤ (Alone.lend).cost Build.checked n := by
  have h0 : n ≠ 0 := fun e => by subst e; exact j.elim0
  have hb := Scheduler.Whole4.lender_checked_call_bounded hn j hr hp h
  show _ ≤ LEND_MAX_OF Build.checked n
  unfold LEND_MAX_OF
  rw [ite_eq_right (show ¬ Build.checked.lenders n = 0 from h0)]
  exact Nat.add_le_add_left hb _

/-- The kernel's build's costs are ones the ranking admits, a
lender's tenure within them. -/
theorem checked_build_core :
    Scheduler.Whole4.LENDER_TENURE_MAX ≤ Build.checked.sched.core := Nat.le_refl _

/-- The kernel build's costs are ones the ranking admits. -/
theorem checked_build_ok : Build.checked.sched.OK :=
  Scheduler.Whole4.checked_l_ok

/-- The address-space switch's masked stretch, a stretch of its own
where the switch is entered unmasked (the copy's, hal/user.c's
uaccess_enter, and the initiator's own run of the eviction's
handler): vm/space_switch_masked.lean's `switch_bounded`, of the
emitted text (vm/space_switch.c), in the CPU's own steps, whatever
the other CPUs do. -/
theorem space_switch {n m : Nat} {s0 s : Sys m} (k : Fin m) (hr : Reach VM.Switch.prog s0 s)
    (hin : InWin 28 36 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited VM.Switch.prog (InWin 28 36 k) (fun _ j => j = k) s σ c) :
    c ≤ (Alone.switch).cost Build.checked n :=
  VM.Switch.switch_bounded k hr hin ha

/-- The switch is no longer than a short mask: it is not the longest
stretch with no pass, and no figure moves. -/
theorem space_switch_le_short : VM.Switch.SPACE_SWITCH_MAX ≤ SHORT_MAX := by decide

/-- The five handlers' stubs (rows 10, 11, 13, 14). -/
theorem stubs_le (n : Nat) : Arch.Stub.STUB_MAX ≤ STUB_ANY_MAX n := Nat.le_max_left _ _
/-- The cross-call's stub (row 12). -/
theorem xcall_stub_le (n : Nat) : Concurrency.XCall2.XCALL_STUB_MAX n ≤ STUB_ANY_MAX n :=
  Nat.le_max_right _ _

/-- The callout's sections (row 20), each to its unmask. -/
theorem callout_set {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 100)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Nat.le_trans (Time.Callout.set_bounded k hr hp ha) Time.Callout.set_le_section

theorem callout_cancel {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 143)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Nat.le_trans (Time.Callout.cancel_bounded k hr hp ha) Time.Callout.cancel_le_section

/-- The callout lock's wait (row 20's other half): a CPU with a
ticket, from its spin's first instruction to inside the section, in
steps of the CPUs whose tickets are served before then. -/
theorem callout_wait {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.Waiting k) (Time.Callout.AwL k) s σ c) :
    c ≤ Time.Callout.CALLOUT_WAIT_MAX n :=
  Time.Callout.lock_wait_bounded k hr ha

/-- The same wait with a build's record and drop charged
(time/callout_wait_c.lean): each tenure ahead its record and its
drop, the waiter's own record at its entry. -/
theorem callout_wait_of (B : Build) {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Time.Callout.ChargedW B.callout k s σ c) :
    c ≤ Time.Callout.CALLOUT_WAIT_OF B.callout n :=
  Time.Callout.lock_wait_charged B.callout k hr ha

/-- A callout segment is its way to the ticket, the wrapper's
admission, its wait, its section and its own drop: the bounds add up
to the constant the chain uses. -/
theorem callout_seg_eq (B : Build) (n : Nat) (hn : 1 ≤ n) :
    CALLOUT_SEG_OF B n =
      CALLOUT_ENTER_MAX + B.calloutAdm +
        (Time.Callout.CALLOUT_WAIT_OF B.callout n + Time.Callout.CALLOUT_SECTION_MAX +
          B.callout.drop) := by
  rw [Time.Callout.wait_and_section_of B.callout hn]
  unfold CALLOUT_SEG_OF CALLOUT_TENURE_MAX
  simp only [Nat.add_assoc]

/-- The callout lock's admission, by the checker's model: over a record
its acquires and drops reach, with the order check passed
(concurrency/lockorder_cost.lean, `callout_admission_bounded`;
lockorder_held.lean, `callout_under`). Constant in ADAPTIVE_NCLASS. -/
theorem callout_admission {cls : Nat → Concurrency.LockOrder.CoreClass} {h : List Nat}
    {l : Nat} (reach : Concurrency.LockOrder.HeldReach cls h)
    (callout : cls l = .callout)
    (ok : ∀ e ∈ h, Concurrency.LockOrder.refuses cls e l = false) :
    Concurrency.LockOrder.calloutAdmissionCost h.length ≤ Build.checked.calloutAdm :=
  Concurrency.LockOrder.callout_admission_bounded reach callout ok

theorem callout_run {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 27)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Time.Callout.run_bounded k hr hp ha

/-- The gate's asm (rows 1, 2): the run of `ENTRY_ASM_MAX`
instructions from an interrupt taken in kernel mode ends at its
`iretq`. -/
theorem entry_kernel (E : Arch.Entry.Env) (v e : Nat) (x y : Arch.Entry.Ctx) (top : Nat)
    (rest : List Nat) (v' e' : Nat) (hx : x.cs % 4 = 0) (hy : y.cs % 4 = 0)
    (hd : E.disp (Arch.Entry.frame x v (Arch.Entry.errOf v e)) = Arch.Entry.frame y v' e') :
    (Arch.Entry.run E (Arch.Entry.code v) ENTRY_ASM_MAX
      (Arch.Entry.deliver v e x top rest)).out = some y :=
  (Arch.Entry.kernel_path E v e x y top rest v' e' hx hy hd).1

end Arch.IntrOff

/-! The links' theorems that are long to restate, by name: the
stubs (`Arch.Stub.stubs_bounded`), the cross-call's stub, push
window and poll (`Concurrency.XCall2.stub_bounded`, `push_bounded`,
`poll_bounded`), fpu_sync and thread_self
(`Arch.FpuDefer.sync_bounded`, `self_bounded`), the ends around a
pass (`Arch.Masked.ends_bounded`, `exit_bounded`),
make_runnable_here's enqueue (`runnable_work`, above), the
gate from ring 3 (`Arch.Entry.user_path`). -/

namespace Arch.IntrOff
export Arch.Stub (stubs_bounded)
export Concurrency.XCall2 (stub_bounded push_bounded poll_bounded)
export Arch.FpuDefer (sync_bounded self_bounded)
export Arch.Masked (ends_bounded exit_bounded)
export Arch.Entry (user_path)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Arch.IntrOff.chain_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chain_bounded

/-- info: 'Arch.IntrOff.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pass

/-- info: 'Arch.IntrOff.lend_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lend_call

end Arch.IntrOff
