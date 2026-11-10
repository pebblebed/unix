-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Count

/-!
# model/Progress.lean

Bounded progress under interleaving, for programs in which a CPU
waits on another (a ticket lock's spin, a link another CPU is about
to write).

The semantics has no scheduler: any CPU may take any step, so no CPU
does anything within a bound of *all* steps, and "eventually" is not a
bound (INVARIANTS.md). What can be bounded is the work. At every
state in which a goal is pending (`P`), some CPU is *awaited* (`Aw`):
the pending CPU itself, or the one it is waiting on. A ranking `M`
that no step raises and every step of the awaited CPU lowers bounds
the number of awaited steps taken while the goal is pending
(`Ranked.bound`): the goal is reached before the CPUs waited on have
taken `m` steps between them, whatever the others do meanwhile.

That is the form a section bound has on a trace. Where the awaited
CPU is fixed until it moves (`Waits`), a scheduler that gives every
CPU a step in every `F` turns this into a bound on all steps: the
goal is reached within `F * m` of them (`Ranked.fair_exit`).

The ranking is a relation `M s m`, not a function, so it may be
stated with a witness (a list's length) that the state determines but
does not compute.
-/

namespace Model

variable {n : Nat}

/-- An execution: at each step, the CPU that moves and the
environment's value. -/
abbrev Trace (n : Nat) := List (Fin n × Nat)

/-- The state after a trace. -/
def runTrace (prog : List Instr) (s : Sys n) : Trace n → Sys n
  | [] => s
  | x :: σ => runTrace prog (step prog s x.1 x.2) σ

@[simp] theorem runTrace_nil (prog : List Instr) (s : Sys n) : runTrace prog s [] = s := rfl
@[simp] theorem runTrace_cons (prog : List Instr) (s : Sys n) (x : Fin n × Nat) (σ : Trace n) :
    runTrace prog s (x :: σ) = runTrace prog (step prog s x.1 x.2) σ := rfl

theorem runTrace_append (prog : List Instr) (s : Sys n) (σ τ : Trace n) :
    runTrace prog s (σ ++ τ) = runTrace prog (runTrace prog s σ) τ := by
  induction σ generalizing s with
  | nil => rfl
  | cons x σ ih => simp only [List.cons_append, runTrace_cons, ih]

theorem Reach.runTrace {prog : List Instr} {s0 s : Sys n} (h : Reach prog s0 s) (σ : Trace n) :
    Reach prog s0 (Model.runTrace prog s σ) := by
  induction σ generalizing s with
  | nil => exact h
  | cons x σ ih => exact ih (h.next x.1 x.2)

/-- `Awaited prog P Aw s σ c`: along `σ` from `s`, with the goal
pending at every state a step is taken from, `c` of the steps are by
the CPU awaited at the time. -/
inductive Awaited (prog : List Instr) (P : Sys n → Prop) (Aw : Sys n → Fin n → Prop) :
    Sys n → Trace n → Nat → Prop
  | nil (s : Sys n) : Awaited prog P Aw s [] 0
  | hit {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      P s → Aw s k → Awaited prog P Aw (step prog s k v) σ c →
      Awaited prog P Aw s ((k, v) :: σ) (c + 1)
  | miss {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      P s → ¬ Aw s k → Awaited prog P Aw (step prog s k v) σ c →
      Awaited prog P Aw s ((k, v) :: σ) c

/-- A ranking for the goal: positive while it is pending, raised by no
step, lowered by every step of the awaited CPU. -/
structure Ranked (prog : List Instr) (s0 : Sys n) (P : Sys n → Prop)
    (Aw : Sys n → Fin n → Prop) (M : Sys n → Nat → Prop) : Prop where
  pos : ∀ {s : Sys n} {m : Nat}, Reach prog s0 s → P s → M s m → 0 < m
  step : ∀ {s : Sys n} {m : Nat} (k : Fin n) (v : Nat), Reach prog s0 s → P s → M s m →
    P (Model.step prog s k v) →
    ∃ m', M (Model.step prog s k v) m' ∧ m' ≤ m ∧ (Aw s k → m' < m)

variable {prog : List Instr} {s0 : Sys n} {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop}
  {M : Sys n → Nat → Prop}

theorem Awaited.zero_of_done {s : Sys n} {σ : Trace n} {c : Nat} (h : Awaited prog P Aw s σ c)
    (hP : ¬ P s) : c = 0 := by
  cases h with
  | nil => rfl
  | hit h1 _ _ => exact absurd h1 hP
  | miss h1 _ _ => exact absurd h1 hP

theorem Awaited.pending {s : Sys n} {σ : Trace n} {c : Nat} (h : Awaited prog P Aw s σ c)
    (hP : P (runTrace prog s σ)) : P s := by
  cases h with
  | nil => exact hP
  | hit h1 _ _ => exact h1
  | miss h1 _ _ => exact h1

/-- The bound: while the goal is pending, the awaited CPUs take at
most `m` steps between them. -/
theorem Ranked.bound (h : Ranked prog s0 P Aw M) {s : Sys n} {σ : Trace n} {c m : Nat}
    (hr : Reach prog s0 s) (hm : M s m) (ha : Awaited prog P Aw s σ c) : c ≤ m := by
  induction ha generalizing m with
  | nil => exact Nat.zero_le _
  | @hit s k v σ c hP hA hrest ih =>
    by_cases hP' : P (Model.step prog s k v)
    · obtain ⟨m', hm', -, hlt⟩ := h.step k v hr hP hm hP'
      have := ih (hr.next k v) hm'
      have := hlt hA
      omega
    · have := hrest.zero_of_done hP'
      have := h.pos hr hP hm
      omega
  | @miss s k v σ c hP _ hrest ih =>
    by_cases hP' : P (Model.step prog s k v)
    · obtain ⟨m', hm', hle, -⟩ := h.step k v hr hP hm hP'
      have := ih (hr.next k v) hm'
      omega
    · have := hrest.zero_of_done hP'
      omega

/-- The same, with what is left: if the goal is still pending at the
end, the awaited steps and the ranking there are within the ranking
at the start. -/
theorem Ranked.bound_at (h : Ranked prog s0 P Aw M) {s : Sys n} {σ : Trace n} {c m : Nat}
    (hr : Reach prog s0 s) (hm : M s m) (ha : Awaited prog P Aw s σ c)
    (hP : P (runTrace prog s σ)) : ∃ m', M (runTrace prog s σ) m' ∧ c + m' ≤ m := by
  induction ha generalizing m with
  | nil => exact ⟨m, hm, by omega⟩
  | @hit s k v σ c hs hA hrest ih =>
    have hP' : P (Model.step prog s k v) := hrest.pending hP
    obtain ⟨m', hm', -, hlt⟩ := h.step k v hr hs hm hP'
    obtain ⟨m'', hm'', hle⟩ := ih (hr.next k v) hm' hP
    have := hlt hA
    exact ⟨m'', hm'', by omega⟩
  | @miss s k v σ c hs _ hrest ih =>
    have hP' : P (Model.step prog s k v) := hrest.pending hP
    obtain ⟨m', hm', hle', -⟩ := h.step k v hr hs hm hP'
    obtain ⟨m'', hm'', hle⟩ := ih (hr.next k v) hm' hP
    exact ⟨m'', hm'', by omega⟩

/-- The bound for a part of the way: while a narrower goal `P'` is
pending the ranking stays above `lo`, so the awaited steps taken
meanwhile are within what the ranking has above it. -/
theorem Ranked.bound_above (h : Ranked prog s0 P Aw M) {P' : Sys n → Prop}
    (hsub : ∀ s, P' s → P s) {lo : Nat}
    (hlo : ∀ {s : Sys n} {m : Nat}, Reach prog s0 s → P' s → M s m → lo < m)
    {s : Sys n} {σ : Trace n} {c m : Nat} (hr : Reach prog s0 s) (hP' : P' s) (hm : M s m)
    (ha : Awaited prog P' Aw s σ c) : c + lo ≤ m := by
  induction ha generalizing m with
  | nil => have := hlo hr hP' hm; omega
  | @hit s k v σ c hP hA hrest ih =>
    have hfl := hlo hr hP hm
    by_cases hQ : P' (Model.step prog s k v)
    · obtain ⟨m', hm', -, hlt⟩ := h.step k v hr (hsub _ hP) hm (hsub _ hQ)
      have := ih (hr.next k v) hQ hm'
      have := hlt hA
      omega
    · have := hrest.zero_of_done hQ
      omega
  | @miss s k v σ c hP _ hrest ih =>
    have hfl := hlo hr hP hm
    by_cases hQ : P' (Model.step prog s k v)
    · obtain ⟨m', hm', hle, -⟩ := h.step k v hr (hsub _ hP) hm (hsub _ hQ)
      have := ih (hr.next k v) hQ hm'
      omega
    · have := hrest.zero_of_done hQ
      omega

/-! ## Under a scheduler -/

/-- Someone is awaited while the goal is pending, and stays awaited
until it moves. -/
structure Waits (prog : List Instr) (s0 : Sys n) (P : Sys n → Prop)
    (Aw : Sys n → Fin n → Prop) : Prop where
  some : ∀ {s : Sys n}, Reach prog s0 s → P s → ∃ k, Aw s k
  stable : ∀ {s : Sys n} {k : Fin n} (j : Fin n) (v : Nat), Reach prog s0 s → P s → Aw s k →
    j ≠ k → P (Model.step prog s j v) → Aw (Model.step prog s j v) k

/-- Every CPU moves in every `F` consecutive steps. -/
def Fair (F : Nat) (σ : Trace n) : Prop :=
  ∀ a b : Trace n, σ = a ++ b → F ≤ b.length → ∀ k : Fin n, ∃ v, (k, v) ∈ b.take F

theorem Fair.drop {F : Nat} {a b : Trace n} (h : Fair F (a ++ b)) : Fair F b :=
  fun a' b' e => h (a ++ a') b' (by rw [e, List.append_assoc])

/-- Up to the awaited CPU's next step: the goal is reached on the way,
or that step lowers the ranking. -/
theorem Ranked.await (h : Ranked prog s0 P Aw M) (w : Waits prog s0 P Aw) (j : Fin n) :
    ∀ (σ : Trace n) (s : Sys n) (m : Nat), Reach prog s0 s → P s → M s m → Aw s j →
      (∃ v, (j, v) ∈ σ) →
      (∃ τ r, σ = τ ++ r ∧ ¬ P (runTrace prog s τ)) ∨
      (∃ τ r m', σ = τ ++ r ∧ τ ≠ [] ∧ P (runTrace prog s τ) ∧ M (runTrace prog s τ) m' ∧
        m' < m)
  | [], _, _, _, _, _, _, hmem => by obtain ⟨v, hv⟩ := hmem; simp at hv
  | (k, u) :: σ, s, m, hr, hP, hm, hA, hmem => by
    by_cases hP' : P (Model.step prog s k u)
    · obtain ⟨m', hm', hle, hlt⟩ := h.step k u hr hP hm hP'
      by_cases hkj : k = j
      · subst hkj
        exact Or.inr ⟨[(k, u)], σ, m', rfl, by simp, hP', hm', hlt hA⟩
      · have hmem' : ∃ v, (j, v) ∈ σ := by
          obtain ⟨v, hv⟩ := hmem
          rcases List.mem_cons.1 hv with e | e
          · exact absurd (congrArg Prod.fst e).symm hkj
          · exact ⟨v, e⟩
        rcases h.await w j σ (Model.step prog s k u) m' (hr.next k u) hP' hm'
            (w.stable k u hr hP hA hkj hP') hmem' with ⟨τ, r, e, hd⟩ | ⟨τ, r, m'', e, -, hp, hm'', hl⟩
        · exact Or.inl ⟨(k, u) :: τ, r, by rw [e]; rfl, hd⟩
        · exact Or.inr ⟨(k, u) :: τ, r, m'', by rw [e]; rfl, by simp, hp, hm'', by omega⟩
    · exact Or.inl ⟨[(k, u)], σ, rfl, hP'⟩

/-- Under a scheduler that moves every CPU in every `F` steps, the
goal is reached within `F * m` steps. -/
theorem Ranked.fair_exit (h : Ranked prog s0 P Aw M) (w : Waits prog s0 P Aw) {F : Nat} :
    ∀ (m : Nat) (s : Sys n) (σ : Trace n), Reach prog s0 s → P s → M s m → Fair F σ →
      F * m ≤ σ.length → ∃ τ r, σ = τ ++ r ∧ ¬ P (runTrace prog s τ) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s σ hr hP hm hF hlen
    have hpos := h.pos hr hP hm
    obtain ⟨j, hA⟩ := w.some hr hP
    have hFl : F ≤ σ.length := Nat.le_trans (Nat.le_mul_of_pos_right F hpos) hlen
    obtain ⟨v, hv⟩ := hF [] σ rfl hFl j
    rcases h.await w j (σ.take F) s m hr hP hm hA ⟨v, hv⟩ with
      ⟨τ, r, e, hd⟩ | ⟨τ, r, m', e, hne, hp, hm', hl⟩
    · exact ⟨τ, r ++ σ.drop F, by rw [← List.append_assoc, ← e, List.take_append_drop], hd⟩
    · have hσ : σ = τ ++ (r ++ σ.drop F) := by
        rw [← List.append_assoc, ← e, List.take_append_drop]
      have hτ : τ.length ≤ F := by
        have := congrArg List.length e
        simp only [List.length_take, List.length_append] at this
        omega
      have hlen2 : F * m' ≤ (r ++ σ.drop F).length := by
        have h1 := congrArg List.length hσ
        simp only [List.length_append] at h1 ⊢
        have h2 : F * m' + F ≤ F * m := by
          have : F * (m' + 1) ≤ F * m := Nat.mul_le_mul_left F (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        omega
      obtain ⟨τ2, r2, e2, hd2⟩ := ih m' hl (runTrace prog s τ) (r ++ σ.drop F) (hr.runTrace τ) hp
        hm' (Fair.drop (hσ ▸ hF)) hlen2
      exact ⟨τ ++ τ2, r2, by rw [hσ, e2, List.append_assoc], by rw [runTrace_append]; exact hd2⟩

/-! ## Sums of ranks

A CPU behind several others in a queue waits for each: its ranking is
a sum over the CPUs (`cpuSum`, model/Count.lean), compared term by
term. -/

theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (L : List α), (∀ a ∈ L, f a ≤ g a) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl _
  | a :: L, h => by
    have h1 := h a (List.mem_cons.2 (Or.inl rfl))
    have h2 := sum_map_le f g L (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_lt {α : Type} (f g : α → Nat) :
    ∀ (L : List α), (∀ a ∈ L, f a ≤ g a) → ∀ k, k ∈ L → f k < g k →
      (L.map f).sum < (L.map g).sum
  | [], _, _, hk, _ => by simp at hk
  | a :: L, h, k, hk, hlt => by
    have h1 := h a (List.mem_cons.2 (Or.inl rfl))
    have h2 := sum_map_le f g L (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hk with e | e
    · subst e; omega
    · have := sum_map_lt f g L (fun b hb => h b (List.mem_cons.2 (Or.inr hb))) k e hlt
      omega

theorem sum_map_le_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (L : List α), (∀ a ∈ L, f a ≤ B) → (L.map f).sum ≤ L.length * B
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a (List.mem_cons.2 (Or.inl rfl))
    have h2 := sum_map_le_mul f B L (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- A sum no term of which grew did not grow. -/
theorem cpuSum_mono {cpu cpu' : Fin n → Cpu} {h h' : Cpu → Nat}
    (hle : ∀ c, h' (cpu' c) ≤ h (cpu c)) : cpuSum cpu' h' ≤ cpuSum cpu h :=
  sum_map_le _ _ (List.finRange n) (fun c _ => hle c)

/-- And shrank if one term did. -/
theorem cpuSum_lt {cpu cpu' : Fin n → Cpu} {h h' : Cpu → Nat}
    (hle : ∀ c, h' (cpu' c) ≤ h (cpu c)) (k : Fin n) (hlt : h' (cpu' k) < h (cpu k)) :
    cpuSum cpu' h' < cpuSum cpu h :=
  sum_map_lt _ _ (List.finRange n) (fun c _ => hle c) k (List.mem_finRange k) hlt

theorem cpuSum_le_mul {cpu : Fin n → Cpu} {h : Cpu → Nat} {B : Nat} (hb : ∀ c, h (cpu c) ≤ B) :
    cpuSum cpu h ≤ n * B := by
  have := sum_map_le_mul (fun c => h (cpu c)) B (List.finRange n) (fun c _ => hb c)
  rwa [List.length_finRange] at this

end Model
