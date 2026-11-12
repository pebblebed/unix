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

The runs and the count are generic in the machine (`runM`,
`AwaitedM`: a state type, a step and a flush), so a machine whose
buffer holds more than stores can use them; `runT` and `AwaitedT`
are model/TSO.lean's instance.

Used by concurrency/adaptive_tso.lean (the lock's bounds) and
concurrency/lend_scan.lean (the scan between two of its reads).
Nothing here is for a program with plain stores: its runs are not SC
runs, and model/DRF.lean, Lag.lean and Wait.lean relate its states
only.
-/

set_option warningAsError true

namespace Model

variable {n : Nat}

/-- One event of a run of a store-buffer machine: CPU `i` executes
its next instruction with the environment's value `v`, or the oldest
entry of CPU `i`'s buffer becomes visible. -/
inductive EvT (n : Nat) where
  | exec (i : Fin n) (v : Nat)
  | flush (i : Fin n)

/-- A run. -/
abbrev TraceT (n : Nat) := List (EvT n)

/-- The instructions of a run, in order: the SC run it is when
nothing is ever buffered. -/
def instrs : TraceT n → Trace n
  | [] => []
  | .exec i v :: τ => (i, v) :: instrs τ
  | .flush _ :: τ => instrs τ

/-- A schedule as a run with no flush in it. -/
def execs : Trace n → TraceT n
  | [] => []
  | x :: σ => .exec x.1 x.2 :: execs σ

theorem instrs_execs : ∀ σ : Trace n, instrs (execs σ) = σ
  | [] => rfl
  | x :: σ => by simp only [execs, instrs, instrs_execs σ]

/-! ## Any machine with a step and a flush

The state type, the step and the flush are parameters, so the same
runs and counts serve model/TSO.lean's machine (`stepT`, `flushT`)
and one whose buffer holds more than stores (model/Switch.lean's
`stepF`, `flushF`). -/

section Generic

variable {α : Type} (stp : α → Fin n → Nat → α) (fl : α → Fin n → α)

/-- The state after one event. -/
def stepEvM (s : α) : EvT n → α
  | .exec i v => stp s i v
  | .flush i => fl s i

/-- The state after a run. -/
def runM (s : α) : TraceT n → α
  | [] => s
  | e :: τ => runM (stepEvM stp fl s e) τ

/-- `AwaitedM stp fl view P Aw s τ c`: along the run `τ` from `s`,
with the goal pending at every state an instruction is executed from,
`c` of the instructions are by the CPU awaited at the time. The goal
and the awaited CPU are read off the machine's SC view; a flush is
not counted. -/
inductive AwaitedM (view : α → Sys n) (P : Sys n → Prop) (Aw : Sys n → Fin n → Prop) :
    α → TraceT n → Nat → Prop
  | nil (s : α) : AwaitedM view P Aw s [] 0
  | hit {s : α} {k : Fin n} {v : Nat} {τ : TraceT n} {c : Nat} :
      P (view s) → Aw (view s) k → AwaitedM view P Aw (stp s k v) τ c →
      AwaitedM view P Aw s (.exec k v :: τ) (c + 1)
  | miss {s : α} {k : Fin n} {v : Nat} {τ : TraceT n} {c : Nat} :
      P (view s) → ¬ Aw (view s) k → AwaitedM view P Aw (stp s k v) τ c →
      AwaitedM view P Aw s (.exec k v :: τ) c
  | flush {s : α} {i : Fin n} {τ : TraceT n} {c : Nat} :
      AwaitedM view P Aw (fl s i) τ c → AwaitedM view P Aw s (.flush i :: τ) c

variable {stp fl}

/-- While a property `Q` of the machine's state makes every
instruction the SC step of the view and every flush nothing (for a
store-free program: the buffers are empty), a run's count is the
count of the SC run of its instructions. -/
theorem awaitedM_sc {prog : List Instr} {view : α → Sys n} {Q : α → Prop}
    (hstep : ∀ s k v, Q s → view (stp s k v) = step prog (view s) k v ∧ Q (stp s k v))
    (hfl : ∀ s i, Q s → fl s i = s) {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {s : α}
    {τ : TraceT n} {c : Nat} (h : AwaitedM stp fl view P Aw s τ c) (hq : Q s) :
    Awaited prog P Aw (view s) (instrs τ) c := by
  induction h with
  | nil s => exact Awaited.nil _
  | @hit s k v τ c hP hA _ ih =>
    obtain ⟨he, hq'⟩ := hstep s k v hq
    exact Awaited.hit hP hA (he ▸ ih hq')
  | @miss s k v τ c hP hA _ ih =>
    obtain ⟨he, hq'⟩ := hstep s k v hq
    exact Awaited.miss hP hA (he ▸ ih hq')
  | @flush s i τ c _ ih =>
    have e := hfl s i hq
    have := ih (by rw [e]; exact hq)
    rw [e] at this
    exact this

/-- And the run ends where the SC run of its instructions ends. -/
theorem runM_sc {prog : List Instr} {view : α → Sys n} {Q : α → Prop}
    (hstep : ∀ s k v, Q s → view (stp s k v) = step prog (view s) k v ∧ Q (stp s k v))
    (hfl : ∀ s i, Q s → fl s i = s) (τ : TraceT n) :
    ∀ s : α, Q s → view (runM stp fl s τ) = runTrace prog (view s) (instrs τ) ∧
      Q (runM stp fl s τ) := by
  induction τ with
  | nil => intro s hq; exact ⟨rfl, hq⟩
  | cons e τ ih =>
    intro s hq
    cases e with
    | exec i v =>
      obtain ⟨he, hq'⟩ := hstep s i v hq
      have := ih (stp s i v) hq'
      simp only [runM, stepEvM, instrs, runTrace_cons]
      rw [← he]; exact this
    | flush i =>
      simp only [runM, stepEvM, instrs]
      rw [hfl s i hq]; exact ih s hq

end Generic

/-! ## model/TSO.lean's machine -/

/-- The state after a TSO run. -/
abbrev runT (prog : List Instr) (s : SysT n) (τ : TraceT n) : SysT n :=
  runM (stepT prog) flushT s τ

/-- `AwaitedT prog P Aw s τ c`: the count along a TSO run, the goal
and the awaited CPU read off memory and the CPUs (`toSC`). -/
abbrev AwaitedT (prog : List Instr) (P : Sys n → Prop) (Aw : Sys n → Fin n → Prop) :
    SysT n → TraceT n → Nat → Prop :=
  AwaitedM (stepT prog) flushT SysT.toSC P Aw

/-- **A store-free program's TSO count is its SC count.** From a state
with empty buffers, the awaited instructions of a TSO run are the
awaited steps of the SC run made of its instructions. -/
theorem awaitedT_sc {prog : List Instr} (hp : storeFree prog = true) {P : Sys n → Prop}
    {Aw : Sys n → Fin n → Prop} {s : SysT n} {τ : TraceT n} {c : Nat}
    (h : AwaitedT prog P Aw s τ c) (hb : ∀ j, s.buf j = []) :
    Awaited prog P Aw s.toSC (instrs τ) c :=
  awaitedM_sc (Q := fun s : SysT n => ∀ j, s.buf j = [])
    (fun s k v hq => stepT_nil hp s k v hq) (fun s i hq => flushT_nil s i (hq i)) h hb

/-- And the states agree: the TSO run ends where the SC run of its
instructions ends, its buffers empty. -/
theorem runT_sc {prog : List Instr} (hp : storeFree prog = true) (s : SysT n) (τ : TraceT n)
    (hb : ∀ j, s.buf j = []) :
    (runT prog s τ).toSC = runTrace prog s.toSC (instrs τ) ∧ ∀ j, (runT prog s τ).buf j = [] :=
  runM_sc (Q := fun s : SysT n => ∀ j, s.buf j = [])
    (fun s k v hq => stepT_nil hp s k v hq) (fun s i hq => flushT_nil s i (hq i)) τ s hb

theorem reachT_runT {prog : List Instr} {s0 s : SysT n} (h : ReachT prog s0 s) (τ : TraceT n) :
    ReachT prog s0 (runT prog s τ) := by
  induction τ generalizing s with
  | nil => exact h
  | cons e τ ih =>
    cases e with
    | exec i v => exact ih (h.exec i v)
    | flush i => exact ih (h.flush i)

/-- info: 'Model.awaitedT_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms awaitedT_sc
/-- info: 'Model.runT_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runT_sc

end Model
