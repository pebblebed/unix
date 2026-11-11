-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_progress
import model.TSO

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

A TSO run is a list of events (`EvT`): a CPU executes its next
instruction, or a CPU's buffer flushes one entry. `AwaitedT` counts
along it as model/Progress.lean's `Awaited` does: an instruction of a
CPU awaited at the time is counted, any other instruction is not, and
a flush is never counted and needs nothing pending. For a program
free of plain stores, started with the buffers empty, the buffers
stay empty, a flush changes nothing and an instruction is the SC
step: the TSO run's count is the count of the SC run made of its
instructions (`awaitedT_sc`). So every bound carries over with the
number unchanged.

What is proved, of every state x86-TSO reaches from the initial one
on up to the model's four threads:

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

/-! ## Runs of the TSO machine -/

/-- One event of an x86-TSO run: CPU `i` executes its next instruction
with the environment's value `v`, or the oldest entry of CPU `i`'s
buffer becomes visible. -/
inductive EvT (n : Nat) where
  | exec (i : Fin n) (v : Nat)
  | flush (i : Fin n)

/-- A TSO run. -/
abbrev TraceT (n : Nat) := List (EvT n)

/-- The state after one event. -/
def stepEv (prog : List Instr) (s : SysT n) : EvT n → SysT n
  | .exec i v => stepT prog s i v
  | .flush i => flushT s i

/-- The state after a run. -/
def runT (prog : List Instr) (s : SysT n) : TraceT n → SysT n
  | [] => s
  | e :: τ => runT prog (stepEv prog s e) τ

/-- The instructions of a TSO run, in order: the SC run it is when
nothing is ever buffered. -/
def instrs : TraceT n → Trace n
  | [] => []
  | .exec i v :: τ => (i, v) :: instrs τ
  | .flush _ :: τ => instrs τ

/-- `AwaitedT prog P Aw s τ c`: along the TSO run `τ` from `s`, with
the goal pending at every state an instruction is executed from, `c`
of the instructions are by the CPU awaited at the time. The goal and
the awaited CPU are read off memory and the CPUs (`toSC`); a flush is
not counted. -/
inductive AwaitedT (prog : List Instr) (P : Sys n → Prop) (Aw : Sys n → Fin n → Prop) :
    SysT n → TraceT n → Nat → Prop
  | nil (s : SysT n) : AwaitedT prog P Aw s [] 0
  | hit {s : SysT n} {k : Fin n} {v : Nat} {τ : TraceT n} {c : Nat} :
      P s.toSC → Aw s.toSC k → AwaitedT prog P Aw (stepT prog s k v) τ c →
      AwaitedT prog P Aw s (.exec k v :: τ) (c + 1)
  | miss {s : SysT n} {k : Fin n} {v : Nat} {τ : TraceT n} {c : Nat} :
      P s.toSC → ¬ Aw s.toSC k → AwaitedT prog P Aw (stepT prog s k v) τ c →
      AwaitedT prog P Aw s (.exec k v :: τ) c
  | flush {s : SysT n} {i : Fin n} {τ : TraceT n} {c : Nat} :
      AwaitedT prog P Aw (flushT s i) τ c → AwaitedT prog P Aw s (.flush i :: τ) c

/-- **A store-free program's TSO count is its SC count.** From a state
with empty buffers, the awaited instructions of a TSO run are the
awaited steps of the SC run made of its instructions. -/
theorem awaitedT_sc {prog : List Instr} (hp : storeFree prog = true) {P : Sys n → Prop}
    {Aw : Sys n → Fin n → Prop} {s : SysT n} {τ : TraceT n} {c : Nat}
    (h : AwaitedT prog P Aw s τ c) (hb : ∀ j, s.buf j = []) :
    Awaited prog P Aw s.toSC (instrs τ) c := by
  induction h with
  | nil s => exact Awaited.nil _
  | @hit s k v τ c hP hA _ ih =>
    obtain ⟨he, hb'⟩ := stepT_nil hp s k v hb
    exact Awaited.hit hP hA (he ▸ ih hb')
  | @miss s k v τ c hP hA _ ih =>
    obtain ⟨he, hb'⟩ := stepT_nil hp s k v hb
    exact Awaited.miss hP hA (he ▸ ih hb')
  | @flush s i τ c _ ih =>
    have e := flushT_nil s i (hb i)
    have := ih (by rw [e]; exact hb)
    rw [e] at this
    exact this

/-- And the states agree: the TSO run ends where the SC run of its
instructions ends, its buffers empty. -/
theorem runT_sc {prog : List Instr} (hp : storeFree prog = true) (s : SysT n) (τ : TraceT n)
    (hb : ∀ j, s.buf j = []) :
    (runT prog s τ).toSC = runTrace prog s.toSC (instrs τ) ∧ ∀ j, (runT prog s τ).buf j = [] := by
  induction τ generalizing s with
  | nil => exact ⟨rfl, hb⟩
  | cons e τ ih =>
    cases e with
    | exec i v =>
      obtain ⟨he, hb'⟩ := stepT_nil hp s i v hb
      have := ih (stepT prog s i v) hb'
      simp only [runT, stepEv, instrs, runTrace_cons]
      rw [← he]; exact this
    | flush i =>
      simp only [runT, stepEv, instrs]
      rw [flushT_nil s i (hb i)]; exact ih s hb

theorem reachT_runT {prog : List Instr} {s0 s : SysT n} (h : ReachT prog s0 s) (τ : TraceT n) :
    ReachT prog s0 (runT prog s τ) := by
  induction τ generalizing s with
  | nil => exact h
  | cons e τ ih =>
    cases e with
    | exec i v => exact ih (h.exec i v)
    | flush i => exact ih (h.flush i)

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

/-- A schedule as a TSO run with no flush in it. -/
def execs : Trace n → TraceT n
  | [] => []
  | x :: σ => .exec x.1 x.2 :: execs σ

theorem instrs_execs : ∀ σ : Trace n, instrs (execs σ) = σ
  | [] => rfl
  | x :: σ => by simp only [execs, instrs, instrs_execs σ]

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

/-- info: 'Concurrency.Adaptive.awaitedT_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms awaitedT_sc
/-- info: 'Concurrency.Adaptive.wake_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded_tso
/-- info: 'Concurrency.Adaptive.acquire_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_bounded_tso
/-- info: 'Concurrency.Adaptive.chain_tenure_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_tenure_bounded_tso
/-- info: 'Concurrency.Adaptive.block_reached_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_reached_tso

end Concurrency.Adaptive
