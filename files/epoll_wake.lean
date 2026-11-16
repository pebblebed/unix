-- Copyright 2026 Pebblebed Management Company, LLC.
import files.epoll_wake_step

/-!
# files/epoll_wake.lean

No lost wakeup for an epoll waiter (PLAN.md, e1: n1d's owed
theorem), of files/epoll.lean's program as it is. The proof is
files/epoll_wake_step.lean's invariant `J`; this file is the
statement and what follows from it.

## The statement

`no_lost_wakeup`: in every reachable state, a thread blocked in the
epoll's wait (epoll_block's loop, pcs 215 to 225) whose poll
sequence is still the one it read before its last scan has no slot
of its epoll that is in use, its descriptor naming the file it was
registered with, that file ready, and the slot level-triggered or
armed (`Rep`), unless some CPU owes a notify (`OweP`: it made such
a change, or may have, and has not yet counted the sequence; and
`owe_paid`: at its next step it still owes or has counted).
Equivalently: between the waiter's last look at a slot and its
block, a change that makes the slot reportable is seen by that look
or is followed by a count of the sequence, which ends the block.

## Against the simulator's check

files/epoll_sim.py's `wakeup` checks a stronger property: its
reportable slot is also one edge-triggered, disarmed, whose file's
generation is not the one recorded at its last report. That
property is false of this program. The directed schedule `stale_gen`
there fails it on two CPUs. A scan probes an edge-triggered slot at
generation 1 and stops before its second look. Another CPU makes an
event (generation 2, the sequence counted), reports the slot (it
records 2) and waits again, finding the slot disarmed at 2. The
first scan then takes its second look: 2 is not its probe's 1, so
it reports again and records 1. The waiter blocks with the slot
behind its file's generation and no notify owed. No event of the
file is lost: generation 2 was reported, twice. What the waiter
misses is a second report of it. The cause is that a report records
its probe's generation even when the slot already records a later
one (epoll.lean's `take`, the exchange of `sgen`). The theorem here
is `wakeup` with the generation clause left out, and is stronger
than `wakeup` in one way: it holds at every pc of the block, not
only while the block's answer is still WOKEN. The generation clause
would also need a history (which generation each report saw), which
the state does not keep.

## What it assumes

Of the files (poll_one's contract, here the test's other
operations, epoll.lean "The test"): a file's readiness is the word
the probe reads (`frdy`), its generation read first (epoll_probe,
files/epoll_prims.h, trusted); every store that makes a file ready
is followed by the same CPU, before anything else of its own, by
the count of the file's generation and of the poll sequence (pcs 14
to 16); a drain only clears readiness; a close only clears a
descriptor; an open names a serial never handed out before. The
real files' halves of this contract are their own theorems, not
joined to this program: files/eventfd_inv.lean's
`no_lost_wakeup_reader`, `no_lost_wakeup_writer` and `owe_paid`,
files/pipe_wakeup.lean's, devices/tty/ldisc_wait.lean's
`no_lost_wakeup`; that every one of them counts its generation
before its poll_notify is files/INVARIANTS.md's "Relied on" line
for epoll.

Of the sleep queue: epoll_block (files/calls.c, trusted) is the
program's `blockBody`, which returns on a signal, at the deadline,
or once the sequence is not the one it was given, and no other way.
What makes that true of the real wait is poll_wait's compare of the
sequence under the channel's sleep-queue lock after its enrolment
(scheduler/pollwait.c, trusted) and the queue's own theorems,
scheduler/sleepq_inv.lean's `wake_blocked` (every wake's exchange
finds its thread BLOCKED, so poll_notify's wake of the channel makes
the sleeper runnable) and `wait_reason` (a wait returns a reason).
No theorem joins the sleep queue's program to this one; these are
the hypotheses, by name.

Memory model: the program has no plain store, so every theorem here
holds of x86-TSO runs (`no_lost_wakeup_tso`, by
files/epoll_inv.lean's `epoll_tso`).
-/

set_option warningAsError true

namespace Files.Epoll
open Model

variable {n : Nat}

/-- A waiter blocked in the epoll's wait, its sequence still the one
it read, with a slot of its epoll reportable, level-triggered or
armed: some CPU owes a notify. -/
theorem no_lost_wakeup {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 215 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 225)
    (hq : s.g "pseq" 0 = (s.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : Rep s.g ((s.cpu k).l "ep") j) : ∃ c, OweP (s.cpu c) := by
  have hJ := J_reach hr
  have hc : Cov (s.cpu k) j := by
    unfold Cov; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hj⟩))))
  rcases hJ.cov k j hc with h | h | h
  · omega
  · exact h
  · exact absurd hrep h

set_option maxRecDepth 100000 in
/-- The debt is paid: a CPU that owes a notify, at its next step,
still owes or has counted the poll sequence. -/
theorem owe_paid (s : Sys n) (k : Fin n) (v : Nat) (ho : OweP (s.cpu k)) :
    OweP ((step prog s k v).cpu k) ∨ s.g "pseq" 0 < (step prog s k v).g "pseq" 0 := by
  have hp : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87 ∨
      (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 90 ∨ (s.cpu k).pc = 91 ∨
      (s.cpu k).pc = 92 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 100 ∨
      (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 104 ∨
      (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 108 ∨
      (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 200 ∨ (s.cpu k).pc = 201 := by
    unfold OweP at ho; omega
  have hr : ((s.cpu k).pc = 94 ∨ (107 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 109)) →
      (s.cpu k).l "r" = 0 := by
    unfold OweP at ho; omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp <;>
    (step_simp hp prog_eq
     first
     | (right; simp [Store.set_def]; done)
     | (left; have := hr (by omega); simp [OweP, this]; done)
     | (left; simp [OweP]; done))

/-- `no_lost_wakeup` of x86-TSO runs. -/
theorem no_lost_wakeup_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 215 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 225)
    (hq : T.g "pseq" 0 = (T.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : Rep T.g ((T.cpu k).l "ep") j) : ∃ c, OweP (T.cpu c) :=
  no_lost_wakeup (epoll_tso h).1 k hp hq j hj hrep

/-- info: 'Files.Epoll.no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup
/-- info: 'Files.Epoll.no_lost_wakeup_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_tso

end Files.Epoll
