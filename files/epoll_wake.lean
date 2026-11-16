-- Copyright 2026 Pebblebed Management Company, LLC.
import files.epoll_wake_step
import model.Lag

/-!
# files/epoll_wake.lean

No lost wakeup for an epoll waiter (PLAN.md, e1: n1d's owed
theorem; e2: every slot, the generation's clause included), of
files/epoll.lean's program. The proof is files/epoll_wake_step.lean's
invariant `J`; this file is the statements and what follows from
them.

## The statements

`no_lost_wakeup_all`: in every reachable state, a thread blocked in
the epoll's wait (epoll_block's loop, pcs 218 to 228) whose poll
sequence is still the one it read before its last scan has no slot
of its epoll that is in use, its descriptor naming the file it was
registered with, that file ready, and the slot level-triggered,
armed, or at a recorded generation other than its file's (`Rep`:
edge-triggered and disarmed, an event since its last report), unless
some CPU owes a notify (`OweP`: it made such a change, or may have,
and has not yet counted the sequence; and `owe_paid`: at its next
step it still owes or has counted). Equivalently: between the
waiter's last look at a slot and its block, a change that makes the
slot reportable is seen by that look or is followed by a count of
the sequence, which ends the block. That is files/epoll_sim.py's
whole `wakeup`, at every pc of the block rather than only while the
block's answer is still WOKEN. `no_lost_wakeup` is e1's theorem,
kept: the same of a slot level-triggered or armed (`RepLA`).

`sgen_le` and `sgen_mono`: a slot in use records a generation at
most its file's, and no step lowers it (an ADD records 0, in a slot
not yet in use). These are what make the generation's clause true:
before e2 a report from a probe made before another CPU's report
recorded the older generation (e1's `stale_gen`, in the simulator;
PLAN.md, e1), so a waiter could block with a slot behind its file's
generation and nobody owing. A report now records its probe's
generation only if it is newer than the one recorded (epoll.lean's
`take`). A report from a stale probe may still be made (a second
report of an event already reported: the trigger rule is "not the
recorded generation"), and records nothing.

## What it assumes

Of the files (poll_one's contract, here the test's other
operations, epoll.lean "The test"): a file's readiness is the word
the probe reads (`frdy`), its generation read first (epoll_probe,
files/epoll_prims.h, trusted); every store that makes a file ready
is followed by the same CPU, before anything else of its own, by
the count of the file's generation and of the poll sequence (pcs 14
to 16); a file's generation is only ever counted up (a 64-bit
sequence word that does not wrap); a drain only clears readiness;
a close only clears a descriptor; an open names a serial never
handed out before. The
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
holds of x86-TSO runs (`no_lost_wakeup_all_tso`, `no_lost_wakeup_tso`,
`sgen_le_tso`, by files/epoll_inv.lean's `epoll_tso`: every state an
x86-TSO run reaches is one a sequentially consistent run reaches).
`sgen_mono` is of a step of the sequentially consistent semantics.
-/

set_option warningAsError true

namespace Files.Epoll
open Model

variable {n : Nat}

/-- e1's reportable slot: in use, its descriptor naming the file it
was registered with, that file ready, the slot level-triggered or
armed. `Rep` (epoll_wake_step.lean) is this or edge-triggered,
disarmed and at a recorded generation other than its file's. -/
def RepLA (g : Store) (ep j : Nat) : Prop :=
  g "used" (ep * 64 + j) ≠ 0 ∧ g "sid" (ep * 64 + j) ≠ 0 ∧
    g "ftab" (g "sfd" (ep * 64 + j)) = g "sid" (ep * 64 + j) ∧
    g "frdy" (g "sid" (ep * 64 + j)) ≠ 0 ∧
    (g "set" (ep * 64 + j) = 0 ∨ g "sarm" (ep * 64 + j) ≠ 0)

theorem RepLA.rep {g : Store} {ep j : Nat} (h : RepLA g ep j) : Rep g ep j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, by rcases h5 with h5 | h5 <;> simp [h5]⟩

/-- A waiter blocked in the epoll's wait, its sequence still the one
it read, with a slot of its epoll reportable (level-triggered, armed,
or edge-triggered and behind its file's generation): some CPU owes a
notify. -/
theorem no_lost_wakeup_all {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 228)
    (hq : s.g "pseq" 0 = (s.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : Rep s.g ((s.cpu k).l "ep") j) : ∃ c, OweP (s.cpu c) := by
  have hJ := J_reach hr
  have hc : Cov (s.cpu k) j := by
    unfold Cov; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hj⟩))))
  rcases hJ.cov k j hc with h | h | h
  · omega
  · exact h
  · exact absurd hrep h

/-- e1's theorem, level-triggered or armed, kept: a case of
`no_lost_wakeup_all`. -/
theorem no_lost_wakeup {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 228)
    (hq : s.g "pseq" 0 = (s.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : RepLA s.g ((s.cpu k).l "ep") j) : ∃ c, OweP (s.cpu c) :=
  no_lost_wakeup_all hr k hp hq j hj hrep.rep

set_option maxRecDepth 100000 in
/-- The debt is paid: a CPU that owes a notify, at its next step,
still owes or has counted the poll sequence. -/
theorem owe_paid (s : Sys n) (k : Fin n) (v : Nat) (ho : OweP (s.cpu k)) :
    OweP ((step prog s k v).cpu k) ∨ s.g "pseq" 0 < (step prog s k v).g "pseq" 0 := by
  have hp : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87 ∨
      (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 90 ∨ (s.cpu k).pc = 91 ∨
      (s.cpu k).pc = 92 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 95 ∨ (s.cpu k).pc = 101 ∨
      (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 105 ∨
      (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 109 ∨
      (s.cpu k).pc = 110 ∨ (s.cpu k).pc = 203 ∨ (s.cpu k).pc = 204 := by
    unfold OweP at ho; omega
  have hr : ((s.cpu k).pc = 95 ∨ (108 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 110)) →
      (s.cpu k).l "r" = 0 := by
    unfold OweP at ho; omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    (step_simp hp prog_eq
     first
     | (right; simp [Store.set_def]; done)
     | (left; have := hr (by omega); simp [OweP, this]; done)
     | (left; simp [OweP]; done))

/-- The recorded generation of a slot in use is at most its file's. -/
theorem sgen_le {s : Sys n} (hr : Reach prog (init n) s) (a : Nat) (hu : s.g "used" a ≠ 0) :
    s.g "sgen" a ≤ s.g "fgen" (s.g "sid" a) :=
  (J_reach hr).sg a hu

theorem prog_length : prog.length = 240 := by rw [prog_eq]; rfl

set_option maxRecDepth 100000 in
/-- The instructions that write a slot's recorded generation: ADD's
store of 0 (pc 92) and a report's of a newer one (pc 174). -/
theorem sgen_writers : ∀ pc, pc < 240 → pc ≠ 92 → pc ≠ 174 →
    ((prog[pc]?).bind Instr.wref?).map Ref.name ≠ some "sgen" := by
  rw [prog_eq]; decide

/-- A step whose instruction writes no word named `w` leaves `w`. -/
theorem step_g_keep (s : Sys n) (k : Fin n) (v : Nat) (w : String) (x : Nat)
    (h : ((prog[(s.cpu k).pc]?).bind Instr.wref?).map Ref.name ≠ some w) :
    (step prog s k v).g w x = s.g w x := by
  cases hins : prog[(s.cpu k).pc]? with
  | none => simp only [step, hins]
  | some ins =>
    refine step_g_frame prog s k v hins (fun r hr he => ?_)
    rw [hins] at h
    simp [hr, he.1] at h

set_option maxRecDepth 100000 in
/-- The recorded generation of a slot in use never decreases: no step
lowers it. (ADD's store of 0 is to a slot not in use.) -/
theorem sgen_mono {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (a : Nat)
    (hu : s.g "used" a ≠ 0) : s.g "sgen" a ≤ (step prog s k v).g "sgen" a := by
  have hI := Inv_reach hr
  have hJ := J_reach hr
  by_cases h92 : (s.cpu k).pc = 92
  · have hjf := (hI.cpu k).jf (by omega)
    have hfr := (hI.cpu k).frv (by omega) (by omega)
    have hne : a ≠ (s.cpu k).l "ep" * 64 + (s.cpu k).l "j" := by
      intro e; rw [e] at hu; rw [hjf.1] at hu; exact hu hfr.2
    step_simp h92 prog_eq
    simp [Store.set_def, hne]
  by_cases h174 : (s.cpu k).pc = 174
  · have hg := (hJ.wk k).g170 (by omega)
    have hlt := (hJ.wk k).lt174 h174
    step_simp h174 prog_eq
    simp only [Store.set_def, true_and]
    split
    · rename_i e; subst e; simp only [sa] at hg; omega
    · exact Nat.le_refl _
  by_cases hlt : (s.cpu k).pc < 240
  · exact Nat.le_of_eq (step_g_keep s k v "sgen" a (sgen_writers _ hlt h92 h174)).symm
  · exact Nat.le_of_eq (step_g_keep s k v "sgen" a (by
      rw [List.getElem?_eq_none (by rw [prog_length]; omega)]; simp)).symm

/-- `no_lost_wakeup_all` of x86-TSO runs. -/
theorem no_lost_wakeup_all_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 218 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 228)
    (hq : T.g "pseq" 0 = (T.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : Rep T.g ((T.cpu k).l "ep") j) : ∃ c, OweP (T.cpu c) :=
  no_lost_wakeup_all (epoll_tso h).1 k hp hq j hj hrep

/-- `sgen_le` of x86-TSO runs. -/
theorem sgen_le_tso {T : SysT n} (h : ReachT prog (initT n) T) (a : Nat)
    (hu : T.g "used" a ≠ 0) : T.g "sgen" a ≤ T.g "fgen" (T.g "sid" a) :=
  sgen_le (epoll_tso h).1 a hu

/-- `no_lost_wakeup` of x86-TSO runs. -/
theorem no_lost_wakeup_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 218 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 228)
    (hq : T.g "pseq" 0 = (T.cpu k).l "sq") (j : Nat) (hj : j < 64)
    (hrep : RepLA T.g ((T.cpu k).l "ep") j) : ∃ c, OweP (T.cpu c) :=
  no_lost_wakeup (epoll_tso h).1 k hp hq j hj hrep

/-- info: 'Files.Epoll.no_lost_wakeup_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_all
/-- info: 'Files.Epoll.no_lost_wakeup_all_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_all_tso
/-- info: 'Files.Epoll.sgen_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sgen_mono
/-- info: 'Files.Epoll.sgen_le_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sgen_le_tso
/-- info: 'Files.Epoll.no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup
/-- info: 'Files.Epoll.no_lost_wakeup_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup_tso

end Files.Epoll
