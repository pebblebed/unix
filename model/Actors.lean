-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Pace

/-!
# model/Actors.lean

model/Progress.lean and model/Pace.lean over any transition system.

Those two modules are of one program on `n` CPUs: a state is a
`Sys n`, a step is `step prog s k v`, and who is waited on is a CPU.
Where two programs run on one store (scheduler/whole2_qa.lean: the
scheduler's loop, and beside it agents each calling the requeue) a
state is a pair, a step is a step of either, and a CPU of the one may
wait on an agent of the other. So here the state is any type `σ`, who
steps is any type `ι` (the actors), and the system is its step
function `st : σ → ι → Nat → σ`. The definitions and the proofs are
those modules', read at that generality; nothing of a program is used
in them.

`Awaited st P Aw s σ c`: along the schedule `σ` from `s`, the goal `P`
pending, `c` of the steps are by the actor awaited at the time.
`Paced st D m s σ`: the schedule is one the discipline `D` allows from
monitor state `m`; `PReach`: the pairs so reached; `PRanked`: a
ranking no allowed step raises and every allowed step of an awaited
actor lowers. `PRanked.bound`: the awaited steps taken while the goal
is pending are within the ranking. `PRanked.fair_exit`: where every
actor moves in every `F` steps (`Fair`) and whoever is awaited stays
so until it moves (`Waits`), the goal is reached within `F` times the
ranking, of all steps. `Pace.free` is no discipline: every schedule is
paced by it, so a bound proved of it is of every schedule.
-/

namespace Model.Actors

variable {σ ι μ : Type}

/-- A schedule: at each step, the actor that moves and the
environment's value. -/
abbrev Trace (ι : Type) := List (ι × Nat)

/-- The state after a schedule. -/
def runTrace (st : σ → ι → Nat → σ) (s : σ) : Trace ι → σ
  | [] => s
  | x :: τ => runTrace st (st s x.1 x.2) τ

@[simp] theorem runTrace_nil (st : σ → ι → Nat → σ) (s : σ) : runTrace st s [] = s := rfl
@[simp] theorem runTrace_cons (st : σ → ι → Nat → σ) (s : σ) (x : ι × Nat) (τ : Trace ι) :
    runTrace st s (x :: τ) = runTrace st (st s x.1 x.2) τ := rfl

theorem runTrace_append (st : σ → ι → Nat → σ) (s : σ) (τ ρ : Trace ι) :
    runTrace st s (τ ++ ρ) = runTrace st (runTrace st s τ) ρ := by
  induction τ generalizing s with
  | nil => rfl
  | cons x τ ih => simp only [List.cons_append, runTrace_cons, ih]

/-- The states the system reaches from `s0`. -/
inductive Reach (st : σ → ι → Nat → σ) (s0 : σ) : σ → Prop
  | refl : Reach st s0 s0
  | next {s : σ} (a : ι) (v : Nat) : Reach st s0 s → Reach st s0 (st s a v)

/-- `Awaited st P Aw s τ c`: along `τ` from `s`, with the goal pending
at every state a step is taken from, `c` of the steps are by the actor
awaited at the time. -/
inductive Awaited (st : σ → ι → Nat → σ) (P : σ → Prop) (Aw : σ → ι → Prop) :
    σ → Trace ι → Nat → Prop
  | nil (s : σ) : Awaited st P Aw s [] 0
  | hit {s : σ} {a : ι} {v : Nat} {τ : Trace ι} {c : Nat} :
      P s → Aw s a → Awaited st P Aw (st s a v) τ c → Awaited st P Aw s ((a, v) :: τ) (c + 1)
  | miss {s : σ} {a : ι} {v : Nat} {τ : Trace ι} {c : Nat} :
      P s → ¬ Aw s a → Awaited st P Aw (st s a v) τ c → Awaited st P Aw s ((a, v) :: τ) c

/-- A discipline on schedules with a monitor: whether actor `a` may
take a step with value `v` when the monitor reads `m`, and what the
monitor may read after it. -/
structure Pace (σ ι μ : Type) where
  ok : μ → σ → ι → Nat → Prop
  next : μ → σ → ι → Nat → μ → Prop

/-- No discipline. -/
def Pace.free : Pace σ ι Unit where
  ok _ _ _ _ := True
  next _ _ _ _ _ := True

/-- The schedule is one the discipline allows. -/
inductive Paced (st : σ → ι → Nat → σ) (D : Pace σ ι μ) : μ → σ → Trace ι → Prop
  | nil (m : μ) (s : σ) : Paced st D m s []
  | cons {m m' : μ} {s : σ} {a : ι} {v : Nat} {τ : Trace ι} :
      D.ok m s a v → D.next m s a v m' → Paced st D m' (st s a v) τ →
      Paced st D m s ((a, v) :: τ)

/-- Every schedule is paced by no discipline. -/
theorem Paced.free (st : σ → ι → Nat → σ) : ∀ (s : σ) (τ : Trace ι),
    Paced st (Pace.free : Pace σ ι Unit) () s τ
  | s, [] => .nil () s
  | s, (a, v) :: τ => .cons trivial trivial (Paced.free st (st s a v) τ)

/-- Reachable under the discipline, the monitor beside the system. -/
inductive PReach (st : σ → ι → Nat → σ) (D : Pace σ ι μ) (m0 : μ) (s0 : σ) : μ → σ → Prop
  | refl : PReach st D m0 s0 m0 s0
  | next {m m' : μ} {s : σ} (a : ι) (v : Nat) :
      PReach st D m0 s0 m s → D.ok m s a v → D.next m s a v m' → PReach st D m0 s0 m' (st s a v)

variable {st : σ → ι → Nat → σ} {D : Pace σ ι μ} {m0 : μ} {s0 : σ}

/-- A paced run is a run. -/
theorem PReach.reach {m : μ} {s : σ} (h : PReach st D m0 s0 m s) : Reach st s0 s := by
  induction h with
  | refl => exact .refl
  | next a v _ _ _ ih => exact .next a v ih

/-- Every run is a run under no discipline. -/
theorem Reach.free {s : σ} (h : Reach st s0 s) :
    PReach st (Pace.free : Pace σ ι Unit) () s0 () s := by
  induction h with
  | refl => exact .refl
  | next a v _ ih => exact ih.next a v trivial trivial

/-- A paced schedule's first part leads to a pair from which the rest
is paced. -/
theorem PReach.paced : ∀ (τ : Trace ι) {r : Trace ι} {m : μ} {s : σ},
    PReach st D m0 s0 m s → Paced st D m s (τ ++ r) →
    ∃ m', PReach st D m0 s0 m' (runTrace st s τ) ∧ Paced st D m' (runTrace st s τ) r
  | [], _, m, _, hr, hd => ⟨m, hr, hd⟩
  | (a, v) :: τ, _, _, _, hr, hd => by
    cases hd with
    | cons hok hnx hrest => exact PReach.paced τ (hr.next a v hok hnx) hrest

/-- A ranking for the goal on the schedules the discipline allows:
positive while the goal is pending, raised by no allowed step, lowered
by every allowed step of an awaited actor. -/
structure PRanked (st : σ → ι → Nat → σ) (D : Pace σ ι μ) (m0 : μ) (s0 : σ) (P : σ → Prop)
    (Aw : σ → ι → Prop) (M : μ → σ → Nat → Prop) : Prop where
  pos : ∀ {m : μ} {s : σ} {r : Nat}, PReach st D m0 s0 m s → P s → M m s r → 0 < r
  step : ∀ {m m' : μ} {s : σ} {r : Nat} (a : ι) (v : Nat), PReach st D m0 s0 m s →
    P s → M m s r → D.ok m s a v → D.next m s a v m' → P (st s a v) →
    ∃ r', M m' (st s a v) r' ∧ r' ≤ r ∧ (Aw s a → r' < r)

variable {P : σ → Prop} {Aw : σ → ι → Prop} {M : μ → σ → Nat → Prop}

theorem Awaited.zero_of_done {s : σ} {τ : Trace ι} {c : Nat} (h : Awaited st P Aw s τ c)
    (hP : ¬ P s) : c = 0 := by
  cases h with
  | nil => rfl
  | hit h1 _ _ => exact absurd h1 hP
  | miss h1 _ _ => exact absurd h1 hP

/-- The bound: along a schedule the discipline allows, while the goal
is pending the awaited actors take at most the ranking's steps between
them. -/
theorem PRanked.bound (h : PRanked st D m0 s0 P Aw M) {m : μ} {s : σ} {τ : Trace ι}
    {c r : Nat} (hr : PReach st D m0 s0 m s) (hm : M m s r) (hd : Paced st D m s τ)
    (ha : Awaited st P Aw s τ c) : c ≤ r := by
  induction ha generalizing m r with
  | nil => exact Nat.zero_le _
  | @hit s a v τ c hP hA hrest ih =>
    cases hd with
    | cons hok hnx hd' =>
      by_cases hP' : P (st s a v)
      · obtain ⟨r', hm', -, hlt⟩ := h.step a v hr hP hm hok hnx hP'
        have := ih (hr.next a v hok hnx) hm' hd'
        have := hlt hA
        omega
      · have := hrest.zero_of_done hP'
        have := h.pos hr hP hm
        omega
  | @miss s a v τ c hP _ hrest ih =>
    cases hd with
    | cons hok hnx hd' =>
      by_cases hP' : P (st s a v)
      · obtain ⟨r', hm', hle, -⟩ := h.step a v hr hP hm hok hnx hP'
        have := ih (hr.next a v hok hnx) hm' hd'
        omega
      · have := hrest.zero_of_done hP'
        omega

/-- The bound for a part of the way: while a narrower goal `P'` is
pending the ranking stays above `lo`, so the awaited steps taken
meanwhile are within what the ranking has above it.
model/Progress.lean's `Ranked.bound_above`, of actors and a
discipline. -/
theorem PRanked.bound_above (h : PRanked st D m0 s0 P Aw M) {P' : σ → Prop}
    (hsub : ∀ s, P' s → P s) {lo : Nat}
    (hlo : ∀ {m : μ} {s : σ} {r : Nat}, PReach st D m0 s0 m s → P' s → M m s r → lo < r)
    {m : μ} {s : σ} {τ : Trace ι} {c r : Nat} (hr : PReach st D m0 s0 m s) (hP' : P' s)
    (hm : M m s r) (hd : Paced st D m s τ) (ha : Awaited st P' Aw s τ c) : c + lo ≤ r := by
  induction ha generalizing m r with
  | nil => have := hlo hr hP' hm; omega
  | @hit s a v τ c hP hA hrest ih =>
    have hfl := hlo hr hP hm
    cases hd with
    | cons hok hnx hd' =>
      by_cases hQ : P' (st s a v)
      · obtain ⟨r', hm', -, hlt⟩ := h.step a v hr (hsub _ hP) hm hok hnx (hsub _ hQ)
        have := ih (hr.next a v hok hnx) hQ hm' hd'
        have := hlt hA
        omega
      · have := hrest.zero_of_done hQ
        omega
  | @miss s a v τ c hP _ hrest ih =>
    have hfl := hlo hr hP hm
    cases hd with
    | cons hok hnx hd' =>
      by_cases hQ : P' (st s a v)
      · obtain ⟨r', hm', hle, -⟩ := h.step a v hr (hsub _ hP) hm hok hnx (hsub _ hQ)
        have := ih (hr.next a v hok hnx) hQ hm' hd'
        omega
      · have := hrest.zero_of_done hQ
        omega

/-! ## Under a scheduler -/

/-- Someone is awaited while the goal is pending, and stays awaited
until it moves. -/
structure Waits (st : σ → ι → Nat → σ) (s0 : σ) (P : σ → Prop) (Aw : σ → ι → Prop) : Prop where
  some : ∀ {s : σ}, Reach st s0 s → P s → ∃ a, Aw s a
  stable : ∀ {s : σ} {a : ι} (b : ι) (v : Nat), Reach st s0 s → P s → Aw s a →
    b ≠ a → P (st s b v) → Aw (st s b v) a

/-- Every actor moves in every `F` consecutive steps. -/
def Fair (F : Nat) (τ : Trace ι) : Prop :=
  ∀ a b : Trace ι, τ = a ++ b → F ≤ b.length → ∀ k : ι, ∃ v, (k, v) ∈ b.take F

theorem Fair.drop {F : Nat} {a b : Trace ι} (h : Fair F (a ++ b)) : Fair F b :=
  fun a' b' e => h (a ++ a') b' (by rw [e, List.append_assoc])

/-- Up to the awaited actor's next step, which comes within the first
`n` of the schedule: the goal is reached on the way, or that step
lowers the ranking. -/
theorem PRanked.await (h : PRanked st D m0 s0 P Aw M) (w : Waits st s0 P Aw) (j : ι) :
    ∀ (τ : Trace ι) (n : Nat) (m : μ) (s : σ) (r : Nat), PReach st D m0 s0 m s → P s →
      M m s r → Aw s j → Paced st D m s τ → (∃ v, (j, v) ∈ τ.take n) →
      (∃ τ1 ρ, τ = τ1 ++ ρ ∧ ¬ P (runTrace st s τ1)) ∨
      (∃ τ1 ρ m' r', τ = τ1 ++ ρ ∧ τ1 ≠ [] ∧ τ1.length ≤ n ∧
        PReach st D m0 s0 m' (runTrace st s τ1) ∧ Paced st D m' (runTrace st s τ1) ρ ∧
        P (runTrace st s τ1) ∧ M m' (runTrace st s τ1) r' ∧ r' < r)
  | [], _, _, _, _, _, _, _, _, _, hmem => by obtain ⟨v, hv⟩ := hmem; simp at hv
  | _ :: _, 0, _, _, _, _, _, _, _, _, hmem => by obtain ⟨v, hv⟩ := hmem; simp at hv
  | (k, u) :: τ, n + 1, m, s, r, hr, hP, hm, hA, hd, hmem => by
    cases hd with
    | @cons _ m1 _ _ _ _ hok hnx hd' =>
      by_cases hP' : P (st s k u)
      · obtain ⟨r1, hm1, hle, hlt⟩ := h.step k u hr hP hm hok hnx hP'
        by_cases hkj : k = j
        · subst hkj
          exact Or.inr ⟨[(k, u)], τ, m1, r1, rfl, by simp, by simp, hr.next k u hok hnx, hd', hP',
            hm1, hlt hA⟩
        · have hmem' : ∃ v, (j, v) ∈ τ.take n := by
            obtain ⟨v, hv⟩ := hmem
            rw [List.take_succ_cons] at hv
            rcases List.mem_cons.1 hv with e | e
            · exact absurd (congrArg Prod.fst e).symm hkj
            · exact ⟨v, e⟩
          rcases h.await w j τ n m1 (st s k u) r1 (hr.next k u hok hnx) hP' hm1
              (w.stable k u hr.reach hP hA hkj hP') hd' hmem' with
            ⟨τ1, ρ, e, hd⟩ | ⟨τ1, ρ, m2, r2, e, -, hlen, hr2, hd2, hp, hm2, hl⟩
          · exact Or.inl ⟨(k, u) :: τ1, ρ, by rw [e]; rfl, hd⟩
          · exact Or.inr ⟨(k, u) :: τ1, ρ, m2, r2, by rw [e]; rfl, by simp,
              by simp only [List.length_cons]; omega, hr2, hd2, hp, hm2, by omega⟩
      · exact Or.inl ⟨[(k, u)], τ, rfl, hP'⟩

/-- Under a scheduler that moves every actor in every `F` steps, on a
schedule the discipline allows, the goal is reached within `F * r`
steps. -/
theorem PRanked.fair_exit (h : PRanked st D m0 s0 P Aw M) (w : Waits st s0 P Aw) {F : Nat} :
    ∀ (r : Nat) (m : μ) (s : σ) (τ : Trace ι), PReach st D m0 s0 m s → P s → M m s r →
      Paced st D m s τ → Fair F τ → F * r ≤ τ.length →
      ∃ τ1 ρ, τ = τ1 ++ ρ ∧ ¬ P (runTrace st s τ1) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro m s τ hr hP hm hd hF hlen
    have hpos := h.pos hr hP hm
    obtain ⟨j, hA⟩ := w.some hr.reach hP
    have hFl : F ≤ τ.length := Nat.le_trans (Nat.le_mul_of_pos_right F hpos) hlen
    obtain ⟨v, hv⟩ := hF [] τ rfl hFl j
    rcases h.await w j τ F m s r hr hP hm hA hd ⟨v, hv⟩ with
      ⟨τ1, ρ, e, hdone⟩ | ⟨τ1, ρ, m', r', e, -, hτ, hr', hd', hp, hm', hl⟩
    · exact ⟨τ1, ρ, e, hdone⟩
    · have hlen2 : F * r' ≤ ρ.length := by
        have h1 := congrArg List.length e
        simp only [List.length_append] at h1
        have h2 : F * r' + F ≤ F * r := by
          have : F * (r' + 1) ≤ F * r := Nat.mul_le_mul_left F (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        omega
      obtain ⟨τ2, ρ2, e2, hd3⟩ := ih r' hl m' (runTrace st s τ1) ρ hr' hp hm' hd'
        (Fair.drop (e ▸ hF)) hlen2
      exact ⟨τ1 ++ τ2, ρ2, by rw [e, e2, List.append_assoc], by rw [runTrace_append]; exact hd3⟩

/-- info: 'Model.Actors.PRanked.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PRanked.bound

/-- info: 'Model.Actors.PRanked.fair_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PRanked.fair_exit

end Model.Actors
