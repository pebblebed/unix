-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_max
import arch.x86_64.hal.masked_ends
import arch.x86_64.hal.fpu_masked
import arch.x86_64.hal.entry
import concurrency.xcall2_masked
import scheduler.loop_irq2
import time.callout_bound

/-!
# arch/x86_64/hal/intr_off_max.lean

INTR_OFF_MAX, bound (INVARIANTS.md, "Interrupt latency"; PLAN.md,
X11d): one definition, `INTR_OFF_MAX n`, an expression in the
tree's named constants, the number of CPUs and THREADS_MAX, and the
theorem that it is at least the sum of the links' bounds along every
masked stretch the kernel has (`chain_bounded`).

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
  thread_self, the short masks, the lock-order check, user_enter);
* `through h t`: a head (`Head`), from the mask to the scheduler's
  entry; a pass; and a tail (`Tail`), from the pass's return in the
  thread switched to, to its unmask. A head whose pass is not taken
  (need-resched clear) or switches to nobody goes on into its own
  tail and is within the same sum.

The heads: an interrupt (the gate, the entry asm, the router, any
stub, sched_irq_exit); a fault taken to a fix-up or a ring-3
fault's way back; the system call's exit; the plain callers (the
idle loop, the yields and blocks, preempt_enable, the handoff's
block); make_runnable_here; a callout's segment, whose release's
preempt_enable schedules when the callout's function woke a thread;
sleep_ticks, the set's segment and then its block; thread_exit. The
tails: the interrupt's exit (user_return_prepare for ring 3, the
pops, iretq); the system call's; the plain callers' (the unmask
after `schedule` returns, and the restore that follows it in a
callout segment or make_runnable_here, two instructions at most);
thread_start's.

## What the theorem is of

No one program has a whole chain: scheduler/whole2.lean has the pass
and no interrupt; hal/intr.lean and time/handoff.lean have the flag
as state and no scheduler; scheduler/wakelist_irq.lean and
concurrency/xcall2_irq.lean have masked pcs by a discipline;
hal/entry.lean has the gate's asm with its C callees one step each.
So the theorem is in two parts, and the index (Guarantees.lean,
"Interrupt latency") tells them apart:

1. Each link ends within its constant: a theorem of the link's own
   program, in its own unit, cited below under "The links" (`pass`,
   `stubs`, `callout_set`, ... and the theorems this module
   exports); or a count by reading, an axiom line of
   arch/x86_64/INVARIANTS.md, where no model has the link; or owed,
   where a model has it and no theorem bounds it yet (the sleep
   queue's sections, the callout lock's wait).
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

## The two exceptions

Two masked loops have no bound in the cap or in anything else, and
are hypotheses of the theorem by name until their own grains land
(PLAN.md, X11c's (3) and (4); the owner is asked to rule on each):

* `kick_rounds`: on the schedule, a masked `sleepq_kick` goes round
  its loop at most `KICK_ROUNDS_MAX` times. Refuted as a theorem of
  scheduler/sleepq.lean: a requeue by another CPU moves the kicked
  thread once a round (scheduler/sleepq_kick_sim.py).
* `exit_losses`: on the schedule, a `thread_exit`'s push loses its
  compare-and-swap at most `EXIT_LOSSES_MAX` times. Not true in the
  cap: records are recycled (threads/INVARIANTS.md, "The exit's
  push").

`KICK_ROUNDS_MAX` and `EXIT_LOSSES_MAX` are named constants whose
values are the ones the recommended remedies would make theorems (a
requeue that leaves a marked thread: a kick goes round at most once
after its mark, two in all; a push that cannot lose: none). They are
the owner's to change, and no proof reads either number:
`chain_bounded_at` is the theorem for any two. Striking an exception
is deleting its hypothesis here once its theorem exists.

Not in the theorem at all: a stretch that never unmasks (panic, the
stop stub, boot.S's halt); boot, before a CPU's first unmask; and
the one stretch that waits on a device, the message for an
unexpected vector (hal/trap.c: a printk, masked, behind the console
lock and the UART), which no constant here bounds: that no vector
arrives but those with handlers is a line of arch/x86_64/
INVARIANTS.md.

The pass's theorem is of at most NCPU = 4 CPUs (whole2_live.lean);
the definition is written for any `n`.
-/

set_option warningAsError true

namespace Arch.IntrOff
open Model

/-! ## The links' constants

Proved, in their own modules: `Arch.Stub.STUB_MAX`,
`Concurrency.XCall2.XCALL_STUB_MAX`, `XCALL_PUSH_MAX`,
`XCALL_POLL_MAX`, `Scheduler.Whole2.SCHED_MAX`, `WORK`,
`Arch.FpuDefer.FPU_SYNC_MAX`, `THREAD_SELF_MAX`,
`Time.Callout.CALLOUT_SECTION_MAX`, `Arch.Masked.ENDS_MAX` and its
parts, `EXIT_ONCE_MAX`. Here: the entry's, the counts by reading,
and the expressions with no theorem yet. -/

/-- The gate's entry and exit asm around one interrupt or fault,
each C callee one step (hal/entry.lean, `kernel_path`, `user_path`:
the run of 64 ends at the `iretq`). -/
def ENTRY_ASM_MAX : Nat := 64

/-- `intr_dispatch`, to its handler's call and back (hal/trap.c,
emitted from trap.lean; read: three loads, a mask, a test, the call,
the return). -/
def DISPATCH_MAX : Nat := 7

/-- `user_return_prepare` with one masked pass of
`proc_return_to_user` (hal/user.c, proc/signal.c; read: at most
forty loads, tests, stores and calls, `space_switch`,
`fpu_user_return`, `tss_set_rsp0` and the `wrmsr` one each; a pass
that takes a signal, parks or exits unmasks first). -/
def USER_RETURN_MAX : Nat := 40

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

/-- The most core locks a CPU holds (concurrency/lockorder.c). -/
def CORE_DEPTH : Nat := 16

/-- A masked part of the lock-order check: a trip a held lock
(concurrency/lockorder.c; read: at most twelve operations a trip). -/
def LOCKORDER_MAX : Nat := 8 + 12 * CORE_DEPTH

/-- The short masks: preempt_disable, thread_may_block, the
sleeper's reads: the flag's two helpers around at most three loads
and a store (PLAN.md, X11b's axiom lines). -/
def SHORT_MAX : Nat := 9

/-- Any stub: the five handlers', or the cross-call's. -/
def STUB_ANY_MAX (n : Nat) : Nat := max Arch.Stub.STUB_MAX (Concurrency.XCall2.XCALL_STUB_MAX n)

/-- A pass: `schedule` to `sched_finish`'s return in the thread
switched to, with fpu_sync's body where the pass's program has one
step for it. -/
def PASS_MAX (n : Nat) : Nat := Scheduler.Whole2.SCHED_MAX n + Arch.FpuDefer.FPU_SYNC_MAX

/-! ### The sleep queue's lock, behind which a masked kick waits

No theorem bounds these (owed: a ranking over scheduler/sleepq.lean).
The expressions are read off its program. -/

/-- The most wakes and moves under one hold (syscall/syscall.h). -/
def FUTEX_BATCH : Nat := 64
/-- `next_on`'s scan: a trip a waiter of the list. -/
def SQ_SCAN : Nat := 6
/-- A wake's or a move's trip beside its scan: the unlink, the
enqueue, the exchange, the stores. -/
def SQ_TRIP : Nat := 40
/-- A section of the sleep-queue lock: the requeue's is the longest,
a trip a wake or a move and one more for each of its two loops, each
trip a scan of a list of at most THREADS_MAX waiters
(scheduler/sleepq_cap.lean, `queue_capped`). -/
def SLEEPQ_SECTION_MAX : Nat :=
  30 + (FUTEX_BATCH + 2) * (SQ_TRIP + SQ_SCAN * Threads.THREADS_MAX)
/-- A tenure of the sleep-queue lock: a section, or a waiter's hold
across its block's pass (`sched_finish` serves the lock). -/
def SLEEPQ_TENURE_MAX (n : Nat) : Nat := SLEEPQ_SECTION_MAX + PASS_MAX n

/-! ### The two exceptions' constants -/

/-- The most rounds of a masked `sleepq_kick`: a hypothesis
(`kick_rounds`), no theorem. -/
def KICK_ROUNDS_MAX : Nat := 2
/-- The most compare-and-swaps a `thread_exit`'s push loses: a
hypothesis (`exit_losses`), no theorem. -/
def EXIT_LOSSES_MAX : Nat := 0

/-- A round of the kick: the lock, the wait behind at most n - 1
tenures of it, the two reads, the release. -/
def KICK_ROUND_MAX (n : Nat) : Nat := 12 + (n - 1) * SLEEPQ_TENURE_MAX n
/-- A masked kick of `rounds` rounds: the mark, the unlink, the
exchange and the wake beside them. -/
def KICK_MAX (n rounds : Nat) : Nat := 64 + rounds * KICK_ROUND_MAX n

/-! ### The callout lock -/

/-- From a callout segment's mask to its section: six instructions
to the spin's test, five more to leave the spin once served
(time/callout.lean, pcs 56 to 64; read). -/
def CALLOUT_ENTER_MAX : Nat := 11
/-- A tenure of the callout lock, as those behind it see it: the
section to its unmask (callout_bound.lean) and, in the pass's round,
the function's run, a wake or a kick. -/
def CALLOUT_TENURE_MAX (n rounds : Nat) : Nat :=
  CALLOUT_ENTER_MAX + Time.Callout.CALLOUT_SECTION_MAX + KICK_MAX n rounds
/-- A callout segment, mask to unmask: at most n - 1 tenures ahead
of its own (a cancel takes the arming CPU's lock from any CPU). The
wait is not a theorem of this lock (callout_bound.lean). -/
def CALLOUT_SEG_MAX (n rounds : Nat) : Nat := n * CALLOUT_TENURE_MAX n rounds

/-- `thread_exit`, mask to its switch, its push losing `losses`
times. -/
def EXIT_MAX (losses : Nat) : Nat := Arch.Masked.EXIT_ONCE_MAX + losses * Arch.Masked.EXIT_TRIP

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
  | sysentry | userfault | push | poll | fpu | self | short | lockorder | userenter
  deriving DecidableEq

def Head.cost (n rounds losses : Nat) : Head → Nat
  | .interrupt => ENTRY_ASM_MAX + DISPATCH_MAX + STUB_ANY_MAX n + Arch.Masked.IRQ_EXIT_MAX
  | .fault => ENTRY_ASM_MAX + DISPATCH_MAX + (UACCESS_FIX_MAX + USER_FAULT_MAX) +
      Arch.Masked.IRQ_EXIT_MAX
  | .sysexit => SYSCALL_EDGE_MAX + Arch.Masked.IRQ_EXIT_MAX
  | .plain => Arch.Masked.ENDS_MAX
  | .runnable => Arch.Masked.MAKE_RUNNABLE_MAX + Scheduler.Whole2.WORK n +
      Arch.Masked.PREEMPT_ENABLE_MAX
  | .callout => CALLOUT_SEG_MAX n rounds + Arch.Masked.PREEMPT_ENABLE_MAX
  | .sleep => Arch.Masked.SLEEP_TICKS_MAX + CALLOUT_SEG_MAX n rounds +
      Arch.Masked.PREEMPT_ENABLE_MAX
  | .exit => EXIT_MAX losses

def Tail.cost : Tail → Nat
  | .interrupt => ENTRY_ASM_MAX + USER_RETURN_MAX
  | .syscall => SYSCALL_EDGE_MAX + USER_RETURN_MAX + ENTRY_ASM_MAX
  | .plain => Arch.Masked.ENDS_MAX + 2
  | .start => Arch.Masked.THREAD_START_MAX

def Alone.cost (n : Nat) : Alone → Nat
  | .sysentry => SYSCALL_EDGE_MAX
  | .userfault => ENTRY_ASM_MAX + DISPATCH_MAX + USER_FAULT_MAX
  | .push => Concurrency.XCall2.XCALL_PUSH_MAX
  | .poll => Concurrency.XCall2.XCALL_POLL_MAX n
  | .fpu => Arch.FpuDefer.FPU_SYNC_MAX
  | .self => Arch.FpuDefer.THREAD_SELF_MAX
  | .short => SHORT_MAX
  | .lockorder => LOCKORDER_MAX
  | .userenter => SYSCALL_EDGE_MAX + USER_RETURN_MAX + ENTRY_ASM_MAX

def Head.all : List Head :=
  [.interrupt, .fault, .sysexit, .plain, .runnable, .callout, .sleep, .exit]
def Tail.all : List Tail := [.interrupt, .syscall, .plain, .start]
def Alone.all : List Alone :=
  [.sysentry, .userfault, .push, .poll, .fpu, .self, .short, .lockorder, .userenter]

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
def HEAD_MAX (n rounds losses : Nat) : Nat := maxOf (Head.all.map (Head.cost n rounds losses))
/-- The longest tail. -/
def TAIL_MAX : Nat := maxOf (Tail.all.map Tail.cost)
/-- The longest stretch with no pass. -/
def ALONE_MAX (n : Nat) : Nat := maxOf (Alone.all.map (Alone.cost n))

/-- A masked stretch, as PLAN.md's X10 (row 16 and item 1) has them. -/
inductive Shape where
  | alone (a : Alone)
  | through (h : Head) (t : Tail)

/-- The sum of a stretch's links' bounds, its kick going round
`rounds` times and its exit's push losing `losses` times. -/
def Shape.cost (n rounds losses : Nat) : Shape → Nat
  | .alone a => a.cost n
  | .through h t => h.cost n rounds losses + PASS_MAX n + t.cost

/-! ## The definition -/

/-- The bound with the two exceptions' constants as given. -/
def INTR_OFF_AT (n kick exit : Nat) : Nat :=
  max (ALONE_MAX n) (HEAD_MAX n kick exit + PASS_MAX n + TAIL_MAX)

/-- **INTR_OFF_MAX**: the longest a CPU runs masked, from its first
unmask after boot, panic and halt excepted, in model steps of the
CPU and of the CPUs it waits on, on `n` CPUs: the longest head, a
pass, the longest tail. -/
def INTR_OFF_MAX (n : Nat) : Nat := INTR_OFF_AT n KICK_ROUNDS_MAX EXIT_LOSSES_MAX

/-! ## The chain's theorem -/

theorem callout_seg_mono (n : Nat) {r K : Nat} (h : r ≤ K) :
    CALLOUT_SEG_MAX n r ≤ CALLOUT_SEG_MAX n K := by
  unfold CALLOUT_SEG_MAX CALLOUT_TENURE_MAX KICK_MAX
  exact Nat.mul_le_mul_left n (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _)

theorem exit_mono {l L : Nat} (h : l ≤ L) : EXIT_MAX l ≤ EXIT_MAX L := by
  unfold EXIT_MAX
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- A head costs no more with more rounds and more losses. -/
theorem Head.cost_mono (n : Nat) {r K l L : Nat} (hk : r ≤ K) (hl : l ≤ L) (h : Head) :
    h.cost n r l ≤ h.cost n K L := by
  have h1 := callout_seg_mono n hk
  have h2 := exit_mono hl
  cases h <;> simp only [Head.cost] <;> omega

/-- **The chain's theorem, for any two constants.** On a schedule on
which a masked kick goes round at most `K` times and an exit's push
loses at most `L` times, the links' bounds along every masked
stretch sum to at most `INTR_OFF_AT n K L`. -/
theorem chain_bounded_at (n : Nat) {rounds losses K L : Nat}
    (kick_rounds : rounds ≤ K) (exit_losses : losses ≤ L) (c : Shape) :
    c.cost n rounds losses ≤ INTR_OFF_AT n K L := by
  unfold INTR_OFF_AT
  cases c with
  | alone a =>
    have : a.cost n ≤ ALONE_MAX n :=
      le_maxOf (List.mem_map.2 ⟨a, a.mem_all, rfl⟩)
    exact Nat.le_trans this (Nat.le_max_left _ _)
  | through h t =>
    have h1 : h.cost n K L ≤ HEAD_MAX n K L :=
      le_maxOf (List.mem_map.2 ⟨h, h.mem_all, rfl⟩)
    have h2 : t.cost ≤ TAIL_MAX := le_maxOf (List.mem_map.2 ⟨t, t.mem_all, rfl⟩)
    have h3 := Head.cost_mono n kick_rounds exit_losses h
    have : h.cost n rounds losses + PASS_MAX n + t.cost ≤
        HEAD_MAX n K L + PASS_MAX n + TAIL_MAX := by omega
    exact Nat.le_trans this (Nat.le_max_right _ _)

/-- **The chain's theorem.** With the two exceptions as hypotheses
(`kick_rounds`: the stretch's kick goes round at most
`KICK_ROUNDS_MAX` times; `exit_losses`: its exit's push loses at
most `EXIT_LOSSES_MAX` times), the links' bounds along every masked
stretch sum to at most `INTR_OFF_MAX n`. -/
theorem chain_bounded (n : Nat) {rounds losses : Nat}
    (kick_rounds : rounds ≤ KICK_ROUNDS_MAX) (exit_losses : losses ≤ EXIT_LOSSES_MAX)
    (c : Shape) : c.cost n rounds losses ≤ INTR_OFF_MAX n :=
  chain_bounded_at n kick_rounds exit_losses c

/-- A stretch in which no kick runs and no exit's push loses needs
neither hypothesis: every stretch but a round of the callouts' pass
whose function kicks, a wait behind one, and an exit that loses. -/
theorem chain_bounded_free (n : Nat) (c : Shape) : c.cost n 0 0 ≤ INTR_OFF_MAX n :=
  chain_bounded_at n (Nat.zero_le _) (Nat.zero_le _) c

/-! ## The links, each with its theorem

The constants above that are theorems elsewhere, restated or
exported here so that this module fails to build if one is renamed
or its constant changes. -/

/-- The pass (X10's row 15): whole2_live.lean's `schedule_bounded`,
in steps of the CPUs awaited, for at most NCPU CPUs. -/
theorem pass {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach Scheduler.Whole2.prog (init n) s)
    (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited Scheduler.Whole2.prog (Scheduler.Whole2.InSched d) (Scheduler.Whole2.Aw d) s σ c) :
    c ≤ PASS_MAX n :=
  Nat.le_trans (Scheduler.Whole2.schedule_bounded hn d hr hp ha) (Nat.le_add_right _ _)

/-- The pass's bound is an expression in `n` and THREADS_MAX. -/
theorem pass_eq (n : Nat) : PASS_MAX n =
    Threads.THREADS_MAX * Scheduler.Whole2.TB n + 2 + Scheduler.Whole2.B108 n +
      Arch.FpuDefer.FPU_SYNC_MAX := rfl

/-- The five handlers' stubs (rows 10, 11, 13, 14). -/
theorem stubs_le (n : Nat) : Arch.Stub.STUB_MAX ≤ STUB_ANY_MAX n := Nat.le_max_left _ _
/-- The cross-call's stub (row 12). -/
theorem xcall_stub_le (n : Nat) : Concurrency.XCall2.XCALL_STUB_MAX n ≤ STUB_ANY_MAX n :=
  Nat.le_max_right _ _

/-- The callout's sections (row 20), each to its unmask. -/
theorem callout_set {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 73)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Time.Callout.set_bounded k hr hp ha

theorem callout_cancel {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 121)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Nat.le_trans (Time.Callout.cancel_bounded k hr hp ha) Time.Callout.cancel_le_section

theorem callout_run {n : Nat} {s : Sys n} (k : Fin n)
    (hr : Reach Time.Callout.prog (init n) s) (hp : (s.cpu k).pc = 29)
    {σ : Trace n} {c : Nat}
    (ha : Awaited Time.Callout.prog (Time.Callout.InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ Time.Callout.CALLOUT_SECTION_MAX :=
  Nat.le_trans (Time.Callout.run_bounded k hr hp ha) Time.Callout.run_le_section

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
make_runnable_here's enqueue (`Scheduler.Whole2.work_bounded`), the
gate from ring 3 (`Arch.Entry.user_path`). -/

namespace Arch.IntrOff
export Arch.Stub (stubs_bounded)
export Concurrency.XCall2 (stub_bounded push_bounded poll_bounded)
export Arch.FpuDefer (sync_bounded self_bounded)
export Arch.Masked (ends_bounded exit_bounded)
export Scheduler.Whole2 (work_bounded)
export Arch.Entry (user_path)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Arch.IntrOff.chain_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chain_bounded

/-- info: 'Arch.IntrOff.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pass

end Arch.IntrOff
