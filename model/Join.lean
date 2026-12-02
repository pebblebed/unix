-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Pace

/-!
# model/Join.lean

Two programs joined at one step, and the sum of their bounds.

model/Progress.lean and model/Pace.lean bound a wait in the steps of
the CPUs waited on, of ONE program. Some waits cross two: a lock's
model in which a thread is a CPU says "the holder runs again" as a
step the holder takes by itself, and a scheduler's model says "the
thread is popped" of a queue the lock's model does not have. Neither
program contains the other, and no refinement relates them where the
switch between them is trusted text. What can be said in one
statement is their run side by side, joined at the one step they
share.

`Sides` names the two. The first side (`progL`, on `n` CPUs; here
called the lock's) has a goal pending `P`, the CPUs it waits on `AwL`,
and one kind of step it GIVES UP: `Ret s k`, CPU `k`'s step from `s`
is the one the other side owns. The second side (`progS`, on `p`
CPUs, under a discipline `D`; the scheduler's) has its own pending
goal `Q` and awaited CPUs `AwS`, and `Ent`, what is known of it when
`Q` is first found to hold.

A joint run (`Run`) interleaves the two, with three kinds of move.

* A step of the first side that is not the one given up. It counts
  when its CPU is awaited there.
* A step of the second side, allowed by `D`, that does not end `Q`
  (`Pop`). It counts when the first side is waiting for the step it
  gave up (`Handed`), `Q` is pending and the CPU is awaited there.
* THE JOINED STEP: the first side's given-up step and a step of the
  second that ends `Q`, taken together, and never apart. It ends the
  run that is counted.

So the given-up step happens exactly when the second side's goal is
reached: that is the hypothesis a joint run carries, and it is
carried in the run's definition, where it can be read, not in a
proof. `Run J sL m sS σ a b`: along `σ` from the pair `(sL, sS)`,
monitor `m`, with `P` pending at every state a move is made from,
`a` counted steps of the first side and `b` of the second.

`Run.bound`: if the first side's awaited steps are within `BL`
(a theorem of `progL` alone, in `Awaited`'s form) and the second
side's within `BS` from any state at which `Ent` holds (a theorem of
`progS` alone, on the schedules `D` allows), then `a + b ≤ BL + BS`.
The proof projects the run onto each side (`Run.lock`, `Run.sched`):
the first projection is an `Awaited` run of `progL` with the same
count, the second, from the first state at which `Q` holds, a paced
`Awaited` run of `progS` with at least the count.

`awaited_some`: someone is awaited in every joint state at which the
first side awaits someone, PROVIDED that when the first side waits
for the step it gave up the second side's goal is pending (`hrel`).
Without that the pair can stand with nobody awaited, and the bound
would hold of an empty wait; `hrel` is the relation between the two
models' states that a use of this module must name.
-/

set_option warningAsError true

namespace Model.Join
open Model

variable {n p : Nat} {μ : Type}

/-- The two programs and what is joined of them. -/
structure Sides (n p : Nat) (μ : Type) where
  /-- The first side's program, on `n` CPUs. -/
  progL : List Instr
  /-- The second side's program, on `p` CPUs. -/
  progS : List Instr
  /-- The discipline on the second side's schedules. -/
  D : Pace p μ
  /-- The first side's goal is pending. -/
  P : Sys n → Prop
  /-- The CPUs the first side waits on. -/
  AwL : Sys n → Fin n → Prop
  /-- The step the first side gives up: CPU `k`'s step from `s` is
  the second side's to grant. -/
  Ret : Sys n → Fin n → Prop
  /-- The second side's goal is pending. -/
  Q : Sys p → Prop
  /-- The CPUs the second side waits on. -/
  AwS : Sys p → Fin p → Prop
  /-- What holds of the second side when `Q` is first found. -/
  Ent : μ → Sys p → Prop

/-- A move of the joint run. -/
inductive Ev (n p : Nat) where
  | lock (k : Fin n) (v : Nat)
  | sched (k : Fin p) (v : Nat)
  | both (kL : Fin n) (vL : Nat) (kS : Fin p) (vS : Nat)

/-- The first side is waiting for the step it gave up. -/
def Handed (J : Sides n p μ) (sL : Sys n) : Prop := ∃ h, J.Ret sL h ∧ J.AwL sL h

/-- A step of the second side that ends its goal. -/
def Pop (J : Sides n p μ) (sS : Sys p) (k : Fin p) (v : Nat) : Prop :=
  J.Q sS ∧ ¬ J.Q (step J.progS sS k v)

/-- `Run J sL m sS σ a b`: the joint run `σ` from `(sL, sS)` and
monitor `m`, the first side's goal pending at every state a move is
made from; `a` counted steps of the first side, `b` of the second.
The joined step is the last. -/
inductive Run (J : Sides n p μ) : Sys n → μ → Sys p → List (Ev n p) → Nat → Nat → Prop
  | nil (sL : Sys n) (m : μ) (sS : Sys p) : Run J sL m sS [] 0 0
  | lockHit {sL : Sys n} {m : μ} {sS : Sys p} {k : Fin n} {v : Nat} {σ : List (Ev n p)}
      {a b : Nat} :
      J.P sL → ¬ J.Ret sL k → J.AwL sL k → Run J (step J.progL sL k v) m sS σ a b →
      Run J sL m sS (.lock k v :: σ) (a + 1) b
  | lockMiss {sL : Sys n} {m : μ} {sS : Sys p} {k : Fin n} {v : Nat} {σ : List (Ev n p)}
      {a b : Nat} :
      J.P sL → ¬ J.Ret sL k → ¬ J.AwL sL k → Run J (step J.progL sL k v) m sS σ a b →
      Run J sL m sS (.lock k v :: σ) a b
  | schedHit {sL : Sys n} {m m' : μ} {sS : Sys p} {k : Fin p} {v : Nat} {σ : List (Ev n p)}
      {a b : Nat} :
      J.P sL → ¬ Pop J sS k v → J.D.ok m sS k v → J.D.next m sS k v m' →
      Handed J sL → J.Q sS → J.AwS sS k →
      Run J sL m' (step J.progS sS k v) σ a b →
      Run J sL m sS (.sched k v :: σ) a (b + 1)
  | schedMiss {sL : Sys n} {m m' : μ} {sS : Sys p} {k : Fin p} {v : Nat} {σ : List (Ev n p)}
      {a b : Nat} :
      J.P sL → ¬ Pop J sS k v → J.D.ok m sS k v → J.D.next m sS k v m' →
      ¬ (Handed J sL ∧ J.Q sS ∧ J.AwS sS k) →
      (¬ J.Q sS → J.Q (step J.progS sS k v) → J.Ent m' (step J.progS sS k v)) →
      Run J sL m' (step J.progS sS k v) σ a b →
      Run J sL m sS (.sched k v :: σ) a b
  | syncHit {sL : Sys n} {m : μ} {sS : Sys p} {kL : Fin n} {vL : Nat} {kS : Fin p} {vS : Nat} :
      J.P sL → J.Ret sL kL → Pop J sS kS vS → J.D.ok m sS kS vS → J.AwL sL kL →
      Run J sL m sS [.both kL vL kS vS] 1 0
  | syncMiss {sL : Sys n} {m : μ} {sS : Sys p} {kL : Fin n} {vL : Nat} {kS : Fin p} {vS : Nat} :
      J.P sL → J.Ret sL kL → Pop J sS kS vS → J.D.ok m sS kS vS → ¬ J.AwL sL kL →
      Run J sL m sS [.both kL vL kS vS] 0 0

variable {J : Sides n p μ}

/-- The first side's part of a joint run is a run of its program
with the same count of awaited steps: the joined step is its given-up
step, taken. -/
theorem Run.lock {sL : Sys n} {m : μ} {sS : Sys p} {σ : List (Ev n p)} {a b : Nat}
    (h : Run J sL m sS σ a b) : ∃ σL, Awaited J.progL J.P J.AwL sL σL a := by
  induction h with
  | nil sL _ _ => exact ⟨[], .nil sL⟩
  | @lockHit _ _ _ k v _ _ _ hP _ hA _ ih =>
    obtain ⟨σL, hl⟩ := ih
    exact ⟨(k, v) :: σL, .hit hP hA hl⟩
  | @lockMiss _ _ _ k v _ _ _ hP _ hA _ ih =>
    obtain ⟨σL, hl⟩ := ih
    exact ⟨(k, v) :: σL, .miss hP hA hl⟩
  | schedHit _ _ _ _ _ _ _ _ ih => exact ih
  | schedMiss _ _ _ _ _ _ _ ih => exact ih
  | @syncHit _ _ _ kL vL _ _ hP _ _ _ hA =>
    exact ⟨[(kL, vL)], .hit hP hA (.nil _)⟩
  | @syncMiss _ _ _ kL vL _ _ hP _ _ _ hA =>
    exact ⟨[(kL, vL)], .miss hP hA (.nil _)⟩

/-- The second side's part of a joint run that starts with its goal
pending is a paced run of its program, the goal pending throughout,
with at least the count of awaited steps. -/
theorem Run.sched {sL : Sys n} {m : μ} {sS : Sys p} {σ : List (Ev n p)} {a b : Nat}
    (h : Run J sL m sS σ a b) (hq : J.Q sS) :
    ∃ σS c, Paced J.progS J.D m sS σS ∧ Awaited J.progS J.Q J.AwS sS σS c ∧ b ≤ c := by
  induction h with
  | nil _ m sS => exact ⟨[], 0, .nil m sS, .nil sS, Nat.le_refl 0⟩
  | lockHit _ _ _ _ ih => exact ih hq
  | lockMiss _ _ _ _ ih => exact ih hq
  | @schedHit _ _ _ sS k v _ _ _ _ hnp hok hnx _ _ hA _ ih =>
    have hq' : J.Q (step J.progS sS k v) := Classical.byContradiction fun hn => hnp ⟨hq, hn⟩
    obtain ⟨σS, c, hpc, haw, hle⟩ := ih hq'
    exact ⟨(k, v) :: σS, c + 1, .cons hok hnx hpc, .hit hq hA haw, Nat.succ_le_succ hle⟩
  | @schedMiss _ _ _ sS k v _ _ _ _ hnp hok hnx _ _ _ ih =>
    have hq' : J.Q (step J.progS sS k v) := Classical.byContradiction fun hn => hnp ⟨hq, hn⟩
    obtain ⟨σS, c, hpc, haw, hle⟩ := ih hq'
    by_cases hA : J.AwS sS k
    · exact ⟨(k, v) :: σS, c + 1, .cons hok hnx hpc, .hit hq hA haw, Nat.le_succ_of_le hle⟩
    · exact ⟨(k, v) :: σS, c, .cons hok hnx hpc, .miss hq hA haw, hle⟩
  | @syncHit _ m sS _ _ _ _ _ _ _ _ _ => exact ⟨[], 0, .nil m sS, .nil sS, Nat.le_refl 0⟩
  | @syncMiss _ m sS _ _ _ _ _ _ _ _ _ => exact ⟨[], 0, .nil m sS, .nil sS, Nat.le_refl 0⟩

/-- The second side's counted steps are within its own bound: none is
counted before its goal is first pending, and from there `Run.sched`
applies. -/
theorem Run.sched_bound {m0 : μ} {s0 : Sys p} {BS : Nat}
    (hS : ∀ {m : μ} {s : Sys p} {σ : Trace p} {c : Nat}, PReach J.progS J.D m0 s0 m s →
      J.Ent m s → Paced J.progS J.D m s σ → Awaited J.progS J.Q J.AwS s σ c → c ≤ BS)
    {sL : Sys n} {m : μ} {sS : Sys p} {σ : List (Ev n p)} {a b : Nat}
    (h : Run J sL m sS σ a b) (hr : PReach J.progS J.D m0 s0 m sS)
    (he : J.Q sS → J.Ent m sS) : b ≤ BS := by
  induction h with
  | nil _ _ _ => exact Nat.zero_le _
  | lockHit _ _ _ _ ih => exact ih hr he
  | lockMiss _ _ _ _ ih => exact ih hr he
  | schedHit hP hnp hok hnx hH hQ hA hrest _ =>
    obtain ⟨σS, c, hpc, haw, hle⟩ := (Run.schedHit hP hnp hok hnx hH hQ hA hrest).sched hQ
    exact Nat.le_trans hle (hS hr (he hQ) hpc haw)
  | @schedMiss _ _ _ sS k v _ _ _ hP hnp hok hnx hno hent hrest ih =>
    by_cases hq : J.Q sS
    · obtain ⟨σS, c, hpc, haw, hle⟩ := (Run.schedMiss hP hnp hok hnx hno hent hrest).sched hq
      exact Nat.le_trans hle (hS hr (he hq) hpc haw)
    · exact ih (hr.next k v hok hnx) (fun hq' => hent hq hq')
  | syncHit _ _ _ _ _ => exact Nat.zero_le _
  | syncMiss _ _ _ _ _ => exact Nat.zero_le _

/-- **The joined bound.** Along a joint run, the counted steps of the
two sides are within the sum of the two sides' own bounds: `BL`, of
the first side's awaited steps while its goal is pending, and `BS`,
of the second side's from any state at which `Ent` holds, on the
schedules its discipline allows. -/
theorem Run.bound {m0 : μ} {s0 : Sys p} {BL BS : Nat} {sL : Sys n}
    (hL : ∀ {σ : Trace n} {c : Nat}, Awaited J.progL J.P J.AwL sL σ c → c ≤ BL)
    (hS : ∀ {m : μ} {s : Sys p} {σ : Trace p} {c : Nat}, PReach J.progS J.D m0 s0 m s →
      J.Ent m s → Paced J.progS J.D m s σ → Awaited J.progS J.Q J.AwS s σ c → c ≤ BS)
    {m : μ} {sS : Sys p} (hr : PReach J.progS J.D m0 s0 m sS) (he : J.Q sS → J.Ent m sS)
    {σ : List (Ev n p)} {a b : Nat} (h : Run J sL m sS σ a b) : a + b ≤ BL + BS := by
  obtain ⟨σL, hl⟩ := h.lock
  exact Nat.add_le_add (hL hl) (h.sched_bound hS hr he)

/-- **Someone is awaited.** In a joint state at which the first side
awaits someone: a CPU of the first side whose step is its own to
take, or, the first side waiting for the step it gave up, a CPU of
the second side with its goal pending. `hrel` is the relation
between the two sides' states that makes it so: when the first side
waits for the given-up step, the second side's goal is pending. -/
theorem awaited_some (J : Sides n p μ) {sL : Sys n} {sS : Sys p}
    (hL : ∃ k, J.AwL sL k) (hrel : Handed J sL → J.Q sS) (hS : J.Q sS → ∃ k, J.AwS sS k) :
    (∃ k, J.AwL sL k ∧ ¬ J.Ret sL k) ∨ (Handed J sL ∧ J.Q sS ∧ ∃ k, J.AwS sS k) := by
  obtain ⟨k, hk⟩ := hL
  by_cases hR : J.Ret sL k
  · have hH : Handed J sL := ⟨k, hR, hk⟩
    exact Or.inr ⟨hH, hrel hH, hS (hrel hH)⟩
  · exact Or.inl ⟨k, hk, hR⟩

/-- A counted move exists for an awaited CPU of the first side whose
step is its own. -/
theorem Run.of_lock {sL : Sys n} {k : Fin n} (hP : J.P sL) (hA : J.AwL sL k)
    (hR : ¬ J.Ret sL k) (v : Nat) (m : μ) (sS : Sys p) :
    Run J sL m sS [.lock k v] 1 0 :=
  .lockHit hP hR hA (.nil _ m sS)

/-- A counted move exists for an awaited CPU of the second side while
the first waits for the step it gave up: its step, where the
discipline allows it, is a counted step of the second side, or the
joined step. -/
theorem Run.of_sched {sL : Sys n} {m m' : μ} {sS : Sys p} {k : Fin p} {v : Nat}
    (hP : J.P sL) (hH : Handed J sL) (hQ : J.Q sS) (hA : J.AwS sS k)
    (hok : J.D.ok m sS k v) (hnx : J.D.next m sS k v m') :
    Run J sL m sS [.sched k v] 0 1 ∨ ∃ kL, Run J sL m sS [.both kL 0 k v] 1 0 := by
  by_cases hp : Pop J sS k v
  · obtain ⟨h, hR, hAL⟩ := hH
    exact Or.inr ⟨h, .syncHit hP hR hp hok hAL⟩
  · exact Or.inl (.schedHit hP hp hok hnx hH hQ hA (.nil _ m' _))

/-- info: 'Model.Join.Run.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Run.bound

/-- info: 'Model.Join.awaited_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awaited_some

end Model.Join
