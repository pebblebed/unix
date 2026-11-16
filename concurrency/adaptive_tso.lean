-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_progress
import model.TSORun

/-!
# concurrency/adaptive_tso.lean

The adaptive lock's bounds as counts over x86-TSO executions (PLAN.md,
proof backlog, "the trace form under x86-TSO"). Proof-only, over
concurrency/adaptive.lean's program; nothing here is printed.

adaptive_bound.lean and adaptive_progress.lean bound, along a run of
the sequentially consistent semantics, the steps of the CPUs waited
on. Their state theorems had `_tso` forms already, since the program
has no plain store and every state x86-TSO reaches is an SC state
with empty buffers (model/TSO.lean, `ReachT_storeFree`). A bound is a
count over a run, and a TSO run has one more kind of step, the flush
of a buffer's oldest entry, so the count had to be said again.

A TSO run is a list of events (model/TSORun.lean, `EvT`): a CPU
executes its next instruction, or a CPU's buffer flushes one entry.
`AwaitedT` counts along it as model/Progress.lean's `Awaited` does: an instruction of a
CPU awaited at the time is counted, any other instruction is not, and
a flush is never counted and needs nothing pending. For a program
free of plain stores, started with the buffers empty, the buffers
stay empty, a flush changes nothing and an instruction is the SC
step: the TSO run's count is the count of the SC run made of its
instructions (`awaitedT_sc`). So every bound carries over with the
number unchanged.

What is proved, of every state x86-TSO reaches from the initial one
on up to the model's eight threads (NTHREADS):

* `wake_bounded_tso`: while a wake of lock `l` is pending the CPUs
  awaited execute at most `WAKE_MAX n S D` instructions between them,
  whatever flushes are interleaved.
* `acquire_bounded_tso`: while `l` is wanted, at most `ACQ_MAX n S D`
  before a compare-and-swap takes it.
* `chain_tenure_bounded_tso`: a chain lock's ticket is served within
  `(n + 1) * CHAIN`.
* `wake_awaited_tso`, `acq_awaited_tso`: someone is awaited, so the
  counts are not met by standing still.
* `block_reached_tso`: the state with a thread asleep on a held lock
  (adaptive_progress.lean, `block_reached`) is reached under TSO too,
  by the same schedule.

The parameters and their assumptions are adaptive_bound.lean's: good
picks, `S` the holder's section, `D` its stretch off its CPU, assumed
of the scheduler.

What this does not say. That flushes are prompt: there are none to
wait for here, no instruction of this program buffering anything. A
program with plain stores needs a different argument (model/DRF.lean,
model/Lag.lean, model/Wait.lean relate its states; a count over its
runs is not carried by any of them yet).
-/

set_option warningAsError true

namespace Concurrency.Adaptive
open Model

variable {n : Nat}

/-! ## The bounds -/

/-- **A wake owed is made within the bound, under x86-TSO.** Along any
TSO run from a reached state, while a wake of lock `l` is pending the
CPUs awaited for it execute at most `WAKE_MAX n S D` instructions
between them. -/
theorem wake_bounded_tso {S D : Nat} (hn : n ≤ NTHREADS) (hS : 0 < S) (hD : 0 < D) (l : Nat)
    {s : SysT n} {τ : TraceT n} {c : Nat} (hr : ReachT prog (initT n) s)
    (ha : AwaitedT prog (fun s => Pend s l) (Aw S D l) s τ c) : c ≤ WAKE_MAX n S D :=
  have h := ReachT_storeFree prog_storeFree hr
  wake_bounded hn hS hD l h.1 (awaitedT_sc prog_storeFree ha h.2)

/-- **A wanted lock is taken within the bound, under x86-TSO.** -/
theorem acquire_bounded_tso {S D : Nat} (hn : n ≤ NTHREADS) (hS : 0 < S) (hD : 0 < D) (l : Nat)
    {s : SysT n} {τ : TraceT n} {c : Nat} (hr : ReachT prog (initT n) s)
    (ha : AwaitedT prog (fun s => Want s l) (AAw S D l) s τ c) : c ≤ ACQ_MAX n S D :=
  have h := ReachT_storeFree prog_storeFree hr
  acquire_bounded_from (sound_init hn) hS hD l h.1 (awaitedT_sc prog_storeFree ha h.2)

/-- **A chain lock's ticket is served in turn, under x86-TSO.** -/
theorem chain_tenure_bounded_tso (hn : n ≤ NTHREADS) (d : Fin n) {s : SysT n} {τ : TraceT n}
    {c : Nat} (hr : ReachT prog (initT n) s)
    (ha : AwaitedT prog (fun s => holding (s.cpu d) ∧ GoodPick s) (fun s k => aw s d k) s τ c) :
    c ≤ (n + 1) * CHAIN :=
  have h := ReachT_storeFree prog_storeFree hr
  chain_tenure_bounded (sound_init hn) d h.1 (awaitedT_sc prog_storeFree ha h.2)

/-- Someone is awaited while a wake is pending, under x86-TSO. -/
theorem wake_awaited_tso {S D : Nat} (hn : n ≤ NTHREADS) {s : SysT n}
    (hr : ReachT prog (initT n) s) {l : Nat} (hP : Pend s.toSC l) : ∃ k, Aw S D l s.toSC k :=
  awaited_some (sound_reach (sound_init hn) (ReachT_storeFree prog_storeFree hr).1) hP

/-- Someone is awaited while a lock is wanted, under x86-TSO. -/
theorem acq_awaited_tso {S D : Nat} (hn : n ≤ NTHREADS) {s : SysT n}
    (hr : ReachT prog (initT n) s) {l : Nat} (hP : Want s.toSC l) : ∃ k, AAw S D l s.toSC k :=
  acq_awaited (sound_reach (sound_init hn) (ReachT_storeFree prog_storeFree hr).1) hP

/-! ## The test blocks under TSO too -/

/-- **A thread blocks on a held lock, under x86-TSO**: the schedule of
adaptive_progress.lean's `block_reached`, run on the TSO machine,
ends in the same state, with a wake pending there. -/
theorem block_reached_tso :
    ∃ s : SysT 2, ReachT prog (initT 2) s ∧ s.toSC = sAsleep ∧ Asleep s.toSC ∧ Pend s.toSC 1 := by
  refine ⟨runT prog (initT 2) (execs (holderOff ++ sleeps)),
    reachT_runT (ReachT.refl : ReachT prog (initT 2) (initT 2)) _, ?_⟩
  have h := (runT_sc prog_storeFree (initT 2) (execs (holderOff ++ sleeps)) (fun _ => rfl)).1
  rw [instrs_execs] at h
  have e : (runT prog (initT 2) (execs (holderOff ++ sleeps))).toSC = sAsleep := h
  exact ⟨e, e ▸ block_reached.2, e ▸ asleep_pend.2⟩

/-- info: 'Concurrency.Adaptive.wake_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded_tso
/-- info: 'Concurrency.Adaptive.acquire_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_bounded_tso
/-- info: 'Concurrency.Adaptive.chain_tenure_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_tenure_bounded_tso
/-- info: 'Concurrency.Adaptive.block_reached_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_reached_tso

end Concurrency.Adaptive
