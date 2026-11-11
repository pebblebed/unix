-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Progress

/-!
# model/Pace.lean

Bounded progress on the schedules a discipline allows.

model/Progress.lean bounds a wait in the steps of the CPU waited on,
over every schedule. Some waits end only because of something the
program does not contain: a timer's interrupt, the arrival of an
interrupt another CPU sent. Such a thing is a discipline on the
schedules (HACKING.md, recipe 12), and where it has a clock or a latch
of its own the discipline has state: a monitor `μ` beside the system,
moved by every step (`next`, a relation, so a clock may be any clock
that runs at least as fast as the one stated), and a condition on the
step taken (`ok`: the choice an interrupt forces).

`Paced D m s σ`: the schedule `σ` from `s` is one the discipline
allows, from monitor state `m`. `PReach`: the pairs so reached. A
paced run is a run (`PReach.reach`), so every invariant of the program
holds along it. `PRanked` is Progress.lean's `Ranked` with the monitor
in the ranking and the discipline a hypothesis of its step, and
`PRanked.bound` the theorem: along a paced schedule, the awaited steps
taken while the goal is pending are within the ranking. Under a
scheduler that moves every CPU in every `F` steps the goal is reached
within `F` times the ranking of all steps (`PRanked.fair_exit`).

The goal and who is awaited are the program's own, and `Awaited` and
`Waits` are Progress.lean's, so a bound proved here composes with one
proved there.
-/

namespace Model

variable {n : Nat} {μ : Type}

/-- A discipline on schedules with a monitor: whether CPU `k` may take
a step with value `v` when the monitor reads `m`, and what the monitor
may read after it. -/
structure Pace (n : Nat) (μ : Type) where
  ok : μ → Sys n → Fin n → Nat → Prop
  next : μ → Sys n → Fin n → Nat → μ → Prop

/-- The schedule is one the discipline allows. -/
inductive Paced (prog : List Instr) (D : Pace n μ) : μ → Sys n → Trace n → Prop
  | nil (m : μ) (s : Sys n) : Paced prog D m s []
  | cons {m m' : μ} {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} :
      D.ok m s k v → D.next m s k v m' → Paced prog D m' (step prog s k v) σ →
      Paced prog D m s ((k, v) :: σ)

/-- Reachable under the discipline, the monitor beside the system. -/
inductive PReach (prog : List Instr) (D : Pace n μ) (m0 : μ) (s0 : Sys n) : μ → Sys n → Prop
  | refl : PReach prog D m0 s0 m0 s0
  | next {m m' : μ} {s : Sys n} (k : Fin n) (v : Nat) :
      PReach prog D m0 s0 m s → D.ok m s k v → D.next m s k v m' →
      PReach prog D m0 s0 m' (Model.step prog s k v)

variable {prog : List Instr} {D : Pace n μ} {m0 : μ} {s0 : Sys n}

/-- A paced run is a run. -/
theorem PReach.reach {m : μ} {s : Sys n} (h : PReach prog D m0 s0 m s) : Reach prog s0 s := by
  induction h with
  | refl => exact .refl
  | next k v _ _ _ ih => exact .next k v ih

/-- A paced schedule's first part leads to a pair from which the rest
is paced. -/
theorem PReach.paced : ∀ (τ : Trace n) {r : Trace n} {m : μ} {s : Sys n},
    PReach prog D m0 s0 m s → Paced prog D m s (τ ++ r) →
    ∃ m', PReach prog D m0 s0 m' (runTrace prog s τ) ∧ Paced prog D m' (runTrace prog s τ) r
  | [], _, m, _, hr, hd => ⟨m, hr, hd⟩
  | (k, v) :: τ, _, _, _, hr, hd => by
    cases hd with
    | cons hok hnx hrest => exact PReach.paced τ (hr.next k v hok hnx) hrest

/-- A ranking for the goal on the schedules the discipline allows:
positive while the goal is pending, raised by no allowed step, lowered
by every allowed step of the awaited CPU. -/
structure PRanked (prog : List Instr) (D : Pace n μ) (m0 : μ) (s0 : Sys n) (P : Sys n → Prop)
    (Aw : Sys n → Fin n → Prop) (M : μ → Sys n → Nat → Prop) : Prop where
  pos : ∀ {m : μ} {s : Sys n} {r : Nat}, PReach prog D m0 s0 m s → P s → M m s r → 0 < r
  step : ∀ {m m' : μ} {s : Sys n} {r : Nat} (k : Fin n) (v : Nat), PReach prog D m0 s0 m s →
    P s → M m s r → D.ok m s k v → D.next m s k v m' → P (Model.step prog s k v) →
    ∃ r', M m' (Model.step prog s k v) r' ∧ r' ≤ r ∧ (Aw s k → r' < r)

variable {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {M : μ → Sys n → Nat → Prop}

/-- The bound: along a schedule the discipline allows, while the goal
is pending the awaited CPUs take at most the ranking's steps between
them. -/
theorem PRanked.bound (h : PRanked prog D m0 s0 P Aw M) {m : μ} {s : Sys n} {σ : Trace n}
    {c r : Nat} (hr : PReach prog D m0 s0 m s) (hm : M m s r) (hd : Paced prog D m s σ)
    (ha : Awaited prog P Aw s σ c) : c ≤ r := by
  induction ha generalizing m r with
  | nil => exact Nat.zero_le _
  | @hit s k v σ c hP hA hrest ih =>
    cases hd with
    | cons hok hnx hd' =>
      by_cases hP' : P (Model.step prog s k v)
      · obtain ⟨r', hm', -, hlt⟩ := h.step k v hr hP hm hok hnx hP'
        have := ih (hr.next k v hok hnx) hm' hd'
        have := hlt hA
        omega
      · have := hrest.zero_of_done hP'
        have := h.pos hr hP hm
        omega
  | @miss s k v σ c hP _ hrest ih =>
    cases hd with
    | cons hok hnx hd' =>
      by_cases hP' : P (Model.step prog s k v)
      · obtain ⟨r', hm', hle, -⟩ := h.step k v hr hP hm hok hnx hP'
        have := ih (hr.next k v hok hnx) hm' hd'
        omega
      · have := hrest.zero_of_done hP'
        omega

/-! ## Under a scheduler -/

/-- Up to the awaited CPU's next step, which comes within the first `a`
of the schedule: the goal is reached on the way, or that step lowers
the ranking. -/
theorem PRanked.await (h : PRanked prog D m0 s0 P Aw M) (w : Waits prog s0 P Aw) (j : Fin n) :
    ∀ (σ : Trace n) (a : Nat) (m : μ) (s : Sys n) (r : Nat), PReach prog D m0 s0 m s → P s →
      M m s r → Aw s j → Paced prog D m s σ → (∃ v, (j, v) ∈ σ.take a) →
      (∃ τ ρ, σ = τ ++ ρ ∧ ¬ P (runTrace prog s τ)) ∨
      (∃ τ ρ m' r', σ = τ ++ ρ ∧ τ ≠ [] ∧ τ.length ≤ a ∧
        PReach prog D m0 s0 m' (runTrace prog s τ) ∧ Paced prog D m' (runTrace prog s τ) ρ ∧
        P (runTrace prog s τ) ∧ M m' (runTrace prog s τ) r' ∧ r' < r)
  | [], _, _, _, _, _, _, _, _, _, hmem => by obtain ⟨v, hv⟩ := hmem; simp at hv
  | _ :: _, 0, _, _, _, _, _, _, _, _, hmem => by obtain ⟨v, hv⟩ := hmem; simp at hv
  | (k, u) :: σ, a + 1, m, s, r, hr, hP, hm, hA, hd, hmem => by
    cases hd with
    | @cons _ m1 _ _ _ _ hok hnx hd' =>
      by_cases hP' : P (Model.step prog s k u)
      · obtain ⟨r1, hm1, hle, hlt⟩ := h.step k u hr hP hm hok hnx hP'
        by_cases hkj : k = j
        · subst hkj
          exact Or.inr ⟨[(k, u)], σ, m1, r1, rfl, by simp, by simp, hr.next k u hok hnx, hd', hP',
            hm1, hlt hA⟩
        · have hmem' : ∃ v, (j, v) ∈ σ.take a := by
            obtain ⟨v, hv⟩ := hmem
            rw [List.take_succ_cons] at hv
            rcases List.mem_cons.1 hv with e | e
            · exact absurd (congrArg Prod.fst e).symm hkj
            · exact ⟨v, e⟩
          rcases h.await w j σ a m1 (Model.step prog s k u) r1 (hr.next k u hok hnx) hP' hm1
              (w.stable k u hr.reach hP hA hkj hP') hd' hmem' with
            ⟨τ, ρ, e, hd⟩ | ⟨τ, ρ, m2, r2, e, -, hlen, hr2, hd2, hp, hm2, hl⟩
          · exact Or.inl ⟨(k, u) :: τ, ρ, by rw [e]; rfl, hd⟩
          · exact Or.inr ⟨(k, u) :: τ, ρ, m2, r2, by rw [e]; rfl, by simp,
              by simp only [List.length_cons]; omega, hr2, hd2, hp, hm2, by omega⟩
      · exact Or.inl ⟨[(k, u)], σ, rfl, hP'⟩

/-- Under a scheduler that moves every CPU in every `F` steps, on a
schedule the discipline allows, the goal is reached within `F * r`
steps. -/
theorem PRanked.fair_exit (h : PRanked prog D m0 s0 P Aw M) (w : Waits prog s0 P Aw) {F : Nat} :
    ∀ (r : Nat) (m : μ) (s : Sys n) (σ : Trace n), PReach prog D m0 s0 m s → P s → M m s r →
      Paced prog D m s σ → Fair F σ → F * r ≤ σ.length →
      ∃ τ ρ, σ = τ ++ ρ ∧ ¬ P (runTrace prog s τ) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro m s σ hr hP hm hd hF hlen
    have hpos := h.pos hr hP hm
    obtain ⟨j, hA⟩ := w.some hr.reach hP
    have hFl : F ≤ σ.length := Nat.le_trans (Nat.le_mul_of_pos_right F hpos) hlen
    obtain ⟨v, hv⟩ := hF [] σ rfl hFl j
    rcases h.await w j σ F m s r hr hP hm hA hd ⟨v, hv⟩ with
      ⟨τ, ρ, e, hdone⟩ | ⟨τ, ρ, m', r', e, -, hτ, hr', hd', hp, hm', hl⟩
    · exact ⟨τ, ρ, e, hdone⟩
    · have hlen2 : F * r' ≤ ρ.length := by
        have h1 := congrArg List.length e
        simp only [List.length_append] at h1
        have h2 : F * r' + F ≤ F * r := by
          have : F * (r' + 1) ≤ F * r := Nat.mul_le_mul_left F (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        omega
      obtain ⟨τ2, ρ2, e2, hd3⟩ := ih r' hl m' (runTrace prog s τ) ρ hr' hp hm' hd'
        (Fair.drop (e ▸ hF)) hlen2
      exact ⟨τ ++ τ2, ρ2, by rw [e, e2, List.append_assoc], by rw [runTrace_append]; exact hd3⟩

end Model
