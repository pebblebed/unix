-- Copyright 2026 Pebblebed Management Company, LLC.
import model.TSO
import model.Progress

/-!
# model/TSORun.lean

Runs of the x86-TSO machine, and what a run of a program with no
plain store is: the SC run of its instructions.

model/TSO.lean has the TSO step, the flush, reachability, and the
reduction of reachability for a program free of plain stores
(`ReachT_storeFree`). A theorem about a run (a count of steps, a
state at some instant between two others) needs the run itself. Here
a TSO run is a list of events (`EvT`): a CPU executes its next
instruction, or a CPU's buffer flushes its oldest entry. For a
store-free program started with empty buffers the buffers stay empty,
a flush changes nothing and an instruction is the SC step, so the
run ends where the SC run of its instructions ends (`runT_sc`), and
a count of awaited instructions along it (`AwaitedT`, after
model/Progress.lean's `Awaited`; a flush is never counted) is that
SC run's count (`awaitedT_sc`).

Used by concurrency/adaptive_tso.lean (the lock's bounds) and
concurrency/lend_scan.lean (the scan between two of its reads).
Nothing here is for a program with plain stores: its runs are not SC
runs, and model/DRF.lean, Lag.lean and Wait.lean relate its states
only.
-/

set_option warningAsError true

namespace Model

variable {n : Nat}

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

/-- A schedule as a TSO run with no flush in it. -/
def execs : Trace n → TraceT n
  | [] => []
  | x :: σ => .exec x.1 x.2 :: execs σ

theorem instrs_execs : ∀ σ : Trace n, instrs (execs σ) = σ
  | [] => rfl
  | x :: σ => by simp only [execs, instrs, instrs_execs σ]

/-- info: 'Model.awaitedT_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms awaitedT_sc
/-- info: 'Model.runT_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runT_sc

end Model
