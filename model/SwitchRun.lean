-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Switch
import model.TSORun

/-!
# model/SwitchRun.lean

Runs of the store-buffer machine of model/Switch.lean, and what a
bound in awaited steps (model/Progress.lean) says of them.

model/Switch.lean relates states: every state the machine reaches has
a lagging SC state, and an instruction or a flush of CPU `i` moves it
by SC steps of `i` (`StepsBy`). A bound is about a run. Here a run of
the machine is a list of events (model/TSORun.lean's `EvT`: a CPU
executes its next instruction, or its buffer flushes its oldest
entry), and:

* `lag_run`: along a run the lagging states are an SC run, `σ`, each
  of whose steps is a step of the CPU of one of the run's events. So a
  ranking's bound holds of it as it stands (`lag_bound`): while the
  goal is pending in the lagging state, the CPUs awaited there take at
  most `m` SC steps between them, however the machine buffers.

* `lag_fair_exit`: a count of SC steps is not yet a count of what the
  machine does, because an instruction executed with a store pending
  moves the lagging state by nothing until a flush. What a machine
  owes is that every CPU executes and every buffer flushes (`FairF`:
  in every `Fq` consecutive events each CPU has an instruction and a
  flush). Then the goal is reached in the lagging state within
  `2 * Fq * m` events (`Gone`): the awaited CPU's next instruction
  either moves the lagging state, lowering the ranking, or leaves a
  store pending, and then its next flush moves it.

"Reached in the lagging state" is the right end: the lagging CPU has
executed everything up to there and every store before it is in
memory; the machine's own CPU is there or ahead.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model.Switch

variable {n : Nat}

/-- The machine after one event. -/
def stepEvF (prog : List Instr) (F : SysF n) : EvT n → SysF n
  | .exec i v => stepF prog F i v
  | .flush i => flushF F i

/-- The machine after a run. -/
def runF (prog : List Instr) (F : SysF n) : TraceT n → SysF n
  | [] => F
  | e :: τ => runF prog (stepEvF prog F e) τ

/-- The CPU of an event. -/
def evCpu : EvT n → Fin n
  | .exec i _ => i
  | .flush i => i

theorem runF_append (prog : List Instr) (F : SysF n) (a b : TraceT n) :
    runF prog F (a ++ b) = runF prog (runF prog F a) b := by
  induction a generalizing F with
  | nil => rfl
  | cons e a ih => simp only [List.cons_append, runF, ih]

/-- SC steps of one CPU, as a trace. -/
theorem StepsBy.trace {prog : List Instr} {i : Fin n} {s s' : Sys n} (h : StepsBy prog i s s') :
    ∃ σ : Trace n, s' = runTrace prog s σ ∧ ∀ x ∈ σ, x.1 = i := by
  induction h with
  | refl s => exact ⟨[], rfl, fun _ hx => by simp at hx⟩
  | cons v _ ih =>
    obtain ⟨σ, e, hσ⟩ := ih
    refine ⟨(i, v) :: σ, e, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact hσ x hx

theorem StepsBy.of_trace {prog : List Instr} {i : Fin n} :
    ∀ {σ : Trace n} {s : Sys n}, (∀ x ∈ σ, x.1 = i) → StepsBy prog i s (runTrace prog s σ)
  | [], s, _ => StepsBy.refl s
  | x :: σ, s, h => by
    have hx : x.1 = i := h x List.mem_cons_self
    obtain ⟨k, u⟩ := x
    have hk : k = i := hx
    subst hk
    exact StepsBy.cons u (StepsBy.of_trace (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem Moves.trace {prog : List Instr} {i : Fin n} {s s' : Sys n} (h : Moves prog i s s') :
    ∃ (v : Nat) (σ : Trace n), s' = runTrace prog s ((i, v) :: σ) ∧ ∀ x ∈ σ, x.1 = i := by
  obtain ⟨v, h⟩ := h
  obtain ⟨σ, e, hσ⟩ := h.trace
  exact ⟨v, σ, e, hσ⟩

section run
variable {prog : List Instr} {W : Nat → Prop}
  {Stab : Sys n → Fin n → String → Nat → Prop} {CStab : Sys n → Fin n → Nat → Prop}

/-- One event moves the lagging state by a trace of its CPU's steps. -/
theorem LagInv.event (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n} {s : Sys n}
    (h : LagInv prog W F s) (e : EvT n) :
    ∃ σ : Trace n, LagInv prog W (stepEvF prog F e) (runTrace prog s σ) ∧ ∀ x ∈ σ, x.1 = evCpu e := by
  cases e with
  | exec i v =>
    obtain ⟨s', hL, hsb⟩ := h.exec hw hS i v
    obtain ⟨σ, rfl, hσ⟩ := hsb.trace
    exact ⟨σ, hL, hσ⟩
  | flush i =>
    obtain ⟨s', hL, hsb⟩ := h.flush hS i
    obtain ⟨σ, rfl, hσ⟩ := hsb.trace
    exact ⟨σ, hL, hσ⟩

/-- Along a run of the machine the lagging states are an SC run, made
of steps of the CPUs whose events they are. -/
theorem lag_run (hw : Windows prog W) (hS : Stable prog W Stab CStab) :
    ∀ (τ : TraceT n) {F : SysF n} {s : Sys n}, LagInv prog W F s →
      ∃ σ : Trace n, LagInv prog W (runF prog F τ) (runTrace prog s σ) ∧
        ∀ x ∈ σ, ∃ e ∈ τ, evCpu e = x.1
  | [], _, _, h => ⟨[], h, fun _ hx => by simp at hx⟩
  | e :: τ, F, s, h => by
    obtain ⟨σ1, hL1, h1⟩ := h.event hw hS e
    obtain ⟨σ2, hL2, h2⟩ := lag_run hw hS τ hL1
    refine ⟨σ1 ++ σ2, by rw [runTrace_append]; exact hL2, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨e, List.mem_cons_self, (h1 x hx).symm⟩
    · obtain ⟨e', he', hc⟩ := h2 x hx
      exact ⟨e', List.mem_cons_of_mem _ he', hc⟩

/-- A ranking's bound, of the lagging run: while the goal is pending
there, the CPUs awaited there take at most `m` SC steps between them. -/
theorem lag_bound {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {M : Sys n → Nat → Prop}
    (hR : Ranked prog (init n) P Aw M) {F : SysF n} {s : Sys n} (h : LagInv prog W F s)
    {σ : Trace n} {c m : Nat} (hm : M s m) (ha : Awaited prog P Aw s σ c) : c ≤ m :=
  hR.bound h.reach hm ha

end run

/-! ## A machine that keeps moving -/

/-- Every CPU executes an instruction, and every buffer flushes, in
every `Fq` consecutive events. -/
def FairF (Fq : Nat) (τ : TraceT n) : Prop :=
  ∀ a b : TraceT n, τ = a ++ b → Fq ≤ b.length →
    ∀ k : Fin n, EvT.flush k ∈ b.take Fq ∧ ∃ v, EvT.exec k v ∈ b.take Fq

theorem FairF.drop {Fq : Nat} {a b : TraceT n} (h : FairF Fq (a ++ b)) : FairF Fq b :=
  fun a' b' e => h (a ++ a') b' (by rw [e, List.append_assoc])

section fair
variable {prog : List Instr} {W : Nat → Prop}
  {Stab : Sys n → Fin n → String → Nat → Prop} {CStab : Sys n → Fin n → Nat → Prop}
  {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {M : Sys n → Nat → Prop}

/-- The goal is reached in the lagging state somewhere along the run:
after a prefix `τ1` of the machine's run the lagging run is `σ1`, and
`σ1` passes a state where the goal no longer holds. -/
def Gone (prog : List Instr) (W : Nat → Prop) (P : Sys n → Prop) (F : SysF n) (s : Sys n)
    (τ : TraceT n) : Prop :=
  ∃ (τ1 r : TraceT n) (σ0 σr : Trace n), τ = τ1 ++ r ∧
    LagInv prog W (runF prog F τ1) (runTrace prog s (σ0 ++ σr)) ∧ ¬ P (runTrace prog s σ0)

/-- The ranking has dropped: after a nonempty prefix the goal is still
pending in the lagging state and the ranking is lower. -/
def Lower (prog : List Instr) (W : Nat → Prop) (P : Sys n → Prop) (M : Sys n → Nat → Prop)
    (F : SysF n) (s : Sys n) (m : Nat) (τ : TraceT n) : Prop :=
  ∃ (τ1 r : TraceT n) (σ1 : Trace n) (m' : Nat), τ = τ1 ++ r ∧ τ1 ≠ [] ∧
    LagInv prog W (runF prog F τ1) (runTrace prog s σ1) ∧ P (runTrace prog s σ1) ∧
    M (runTrace prog s σ1) m' ∧ m' < m

theorem Gone.cons {F : SysF n} {s : Sys n} {e : EvT n} {τ : TraceT n} {σ : Trace n}
    (h : Gone prog W P (stepEvF prog F e) (runTrace prog s σ) τ) : Gone prog W P F s (e :: τ) := by
  obtain ⟨τ1, r, σ0, σr, rfl, hL, hP⟩ := h
  refine ⟨e :: τ1, r, σ ++ σ0, σr, rfl, ?_, ?_⟩
  · rw [List.append_assoc, runTrace_append]; exact hL
  · rw [runTrace_append]; exact hP

theorem Lower.cons {F : SysF n} {s : Sys n} {e : EvT n} {τ : TraceT n} {σ : Trace n} {m m1 : Nat}
    (h : Lower prog W P M (stepEvF prog F e) (runTrace prog s σ) m1 τ) (hle : m1 ≤ m) :
    Lower prog W P M F s m (e :: τ) := by
  obtain ⟨τ1, r, σ1, m', rfl, -, hL, hP, hM, hlt⟩ := h
  refine ⟨e :: τ1, r, σ ++ σ1, m', rfl, by simp, ?_, ?_, ?_, by omega⟩
  · rw [runTrace_append]; exact hL
  · rw [runTrace_append]; exact hP
  · rw [runTrace_append]; exact hM

/-- A trace none of whose steps is the awaited CPU's: the goal is left
on the way, or it is still awaited after it and the ranking is no
higher. -/
theorem tr_other (hR : Ranked prog (init n) P Aw M) (hWt : Waits prog (init n) P Aw) (j : Fin n) :
    ∀ (σ : Trace n) (s : Sys n) (m : Nat), Reach prog (init n) s → P s → M s m → Aw s j →
      (∀ x ∈ σ, x.1 ≠ j) →
      (∃ σ0 σr, σ = σ0 ++ σr ∧ ¬ P (runTrace prog s σ0)) ∨
      (P (runTrace prog s σ) ∧ Aw (runTrace prog s σ) j ∧ ∃ m', M (runTrace prog s σ) m' ∧ m' ≤ m)
  | [], s, m, _, hP, hm, hA, _ => Or.inr ⟨hP, hA, m, hm, Nat.le_refl _⟩
  | (k, u) :: σ, s, m, hr, hP, hm, hA, hne => by
    have hkj : k ≠ j := hne (k, u) List.mem_cons_self
    by_cases hP' : P (step prog s k u)
    · obtain ⟨m1, hm1, hle, -⟩ := hR.step k u hr hP hm hP'
      rcases tr_other hR hWt j σ (step prog s k u) m1 (hr.next k u) hP' hm1
          (hWt.stable k u hr hP hA hkj hP') (fun x hx => hne x (List.mem_cons_of_mem _ hx)) with
        ⟨σ0, σr, e, hd⟩ | ⟨h1, h2, m', h3, h4⟩
      · exact Or.inl ⟨(k, u) :: σ0, σr, by rw [e]; rfl, hd⟩
      · exact Or.inr ⟨h1, h2, m', h3, by omega⟩
    · exact Or.inl ⟨[(k, u)], σ, rfl, hP'⟩

/-- Any trace: the goal is left on the way, or the ranking is no
higher after it. -/
theorem tr_any (hR : Ranked prog (init n) P Aw M) :
    ∀ (σ : Trace n) (s : Sys n) (m : Nat), Reach prog (init n) s → P s → M s m →
      (∃ σ0 σr, σ = σ0 ++ σr ∧ ¬ P (runTrace prog s σ0)) ∨
      (P (runTrace prog s σ) ∧ ∃ m', M (runTrace prog s σ) m' ∧ m' ≤ m)
  | [], s, m, _, hP, hm => Or.inr ⟨hP, m, hm, Nat.le_refl _⟩
  | (k, u) :: σ, s, m, hr, hP, hm => by
    by_cases hP' : P (step prog s k u)
    · obtain ⟨m1, hm1, hle, -⟩ := hR.step k u hr hP hm hP'
      rcases tr_any hR σ (step prog s k u) m1 (hr.next k u) hP' hm1 with
        ⟨σ0, σr, e, hd⟩ | ⟨h1, m', h3, h4⟩
      · exact Or.inl ⟨(k, u) :: σ0, σr, by rw [e]; rfl, hd⟩
      · exact Or.inr ⟨h1, m', h3, by omega⟩
    · exact Or.inl ⟨[(k, u)], σ, rfl, hP'⟩

/-- A trace that begins with a step of the awaited CPU: the goal is
left on the way, or the ranking is lower after it. -/
theorem tr_own (hR : Ranked prog (init n) P Aw M) (j : Fin n) (u : Nat) (σ : Trace n) (s : Sys n)
    (m : Nat) (hr : Reach prog (init n) s) (hP : P s) (hm : M s m) (hA : Aw s j) :
    (∃ σ0 σr, (j, u) :: σ = σ0 ++ σr ∧ ¬ P (runTrace prog s σ0)) ∨
    (P (runTrace prog s ((j, u) :: σ)) ∧ ∃ m', M (runTrace prog s ((j, u) :: σ)) m' ∧ m' < m) := by
  by_cases hP' : P (step prog s j u)
  · obtain ⟨m1, hm1, -, hlt⟩ := hR.step j u hr hP hm hP'
    rcases tr_any hR σ (step prog s j u) m1 (hr.next j u) hP' hm1 with
      ⟨σ0, σr, e, hd⟩ | ⟨h1, m', h3, h4⟩
    · exact Or.inl ⟨(j, u) :: σ0, σr, by rw [e]; rfl, hd⟩
    · exact Or.inr ⟨h1, m', h3, by have := hlt hA; omega⟩
  · exact Or.inl ⟨[(j, u)], σ, rfl, hP'⟩

end fair

theorem stepF_buf_other (prog : List Instr) (F : SysF n) (i j : Fin n) (v : Nat) (hj : j ≠ i) :
    (stepF prog F i v).buf j = F.buf j := by
  unfold stepF
  split
  · rfl
  · simp [upd_ne _ _ _ _ hj]
  · simp [upd_ne _ _ _ _ hj]
  · simp [upd_ne _ _ _ _ hj]
  · split <;> simp [upd_ne _ _ _ _ hj]

theorem flushF_buf_other (F : SysF n) (i j : Fin n) (hj : j ≠ i) : (flushF F i).buf j = F.buf j := by
  unfold flushF
  split
  · rfl
  · simp [upd_ne _ _ _ _ hj]

theorem stepEvF_buf_other (prog : List Instr) (F : SysF n) (e : EvT n) (j : Fin n) (hj : evCpu e ≠ j) :
    (stepEvF prog F e).buf j = F.buf j := by
  cases e with
  | exec i v => exact stepF_buf_other prog F i j v (fun h => hj h.symm)
  | flush i => exact flushF_buf_other F i j (fun h => hj h.symm)

section fairexit
variable {prog : List Instr} {W : Nat → Prop}
  {Stab : Sys n → Fin n → String → Nat → Prop} {CStab : Sys n → Fin n → Nat → Prop}
  {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {M : Sys n → Nat → Prop}

theorem Gone.append {F : SysF n} {s : Sys n} {x : TraceT n} (h : Gone prog W P F s x) (y : TraceT n) :
    Gone prog W P F s (x ++ y) := by
  obtain ⟨τ1, r, σ0, σr, rfl, hL, hP⟩ := h
  exact ⟨τ1, r ++ y, σ0, σr, by rw [List.append_assoc], hL, hP⟩

theorem Gone.after {F : SysF n} {s : Sys n} {τ1 τ2 : TraceT n} {σ1 : Trace n}
    (h : Gone prog W P (runF prog F τ1) (runTrace prog s σ1) τ2) : Gone prog W P F s (τ1 ++ τ2) := by
  obtain ⟨τ, r, σ0, σr, rfl, hL, hP⟩ := h
  refine ⟨τ1 ++ τ, r, σ1 ++ σ0, σr, by rw [List.append_assoc], ?_, ?_⟩
  · rw [runF_append, List.append_assoc, runTrace_append]; exact hL
  · rw [runTrace_append]; exact hP

/-- Up to the awaited CPU's next SC step. With a store of its own
pending, that is at its next flush at the latest; with none, its next
instruction moves the lagging state or leaves one pending. -/
theorem await_F (hw : Windows prog W) (hS : Stable prog W Stab CStab)
    (hR : Ranked prog (init n) P Aw M) (hWt : Waits prog (init n) P Aw) (j : Fin n) :
    ∀ (τ : TraceT n) (F : SysF n) (s : Sys n) (m : Nat), LagInv prog W F s → P s → M s m → Aw s j →
      ((F.buf j ≠ [] ∧ EvT.flush j ∈ τ) ∨
       (∃ a b, τ = a ++ b ∧ (∃ v, EvT.exec j v ∈ a) ∧ EvT.flush j ∈ b)) →
      Gone prog W P F s τ ∨ Lower prog W P M F s m τ
  | [], F, s, m, _, _, _, _, hpre => by
    rcases hpre with ⟨-, h⟩ | ⟨a, b, e, ⟨v, hv⟩, -⟩
    · simp at h
    · have : a = [] := (List.append_eq_nil_iff.1 e.symm).1
      rw [this] at hv; simp at hv
  | e :: τ, F, s, m, hL, hP, hm, hA, hpre => by
    -- the flush is still ahead once `e` is not it
    have hfl : e ≠ EvT.flush j → EvT.flush j ∈ τ := by
      intro hne
      rcases hpre with ⟨-, h⟩ | ⟨a, b, e1, ⟨v, hv⟩, hb⟩
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hne
        · exact h
      · cases a with
        | nil => simp at hv
        | cons x a' =>
          have : τ = a' ++ b := by simpa using (List.cons.inj e1).2
          rw [this]; exact List.mem_append_right _ hb
    -- and the instruction, once `e` is not it and nothing is pending
    have hex : (∀ v, e ≠ EvT.exec j v) → F.buf j = [] →
        ∃ a b, τ = a ++ b ∧ (∃ v, EvT.exec j v ∈ a) ∧ EvT.flush j ∈ b := by
      intro hne hb
      rcases hpre with ⟨h, -⟩ | ⟨a, b, e1, ⟨v, hv⟩, hbm⟩
      · exact absurd hb h
      · cases a with
        | nil => simp at hv
        | cons x a' =>
          have hx : e = x := (List.cons.inj e1).1
          have ht : τ = a' ++ b := by simpa using (List.cons.inj e1).2
          refine ⟨a', b, ht, ⟨v, ?_⟩, hbm⟩
          rcases List.mem_cons.1 hv with h | h
          · exact absurd (hx.trans h.symm) (hne v)
          · exact h
    have own : ∀ {s' : Sys n}, LagInv prog W (stepEvF prog F e) s' → Moves prog j s s' →
        Gone prog W P F s (e :: τ) ∨ Lower prog W P M F s m (e :: τ) := by
      intro s' hL' hmv
      obtain ⟨u, σ, rfl, -⟩ := hmv.trace
      rcases tr_own hR j u σ s m hL.reach hP hm hA with ⟨σ0, σr, eq, hd⟩ | ⟨h1, m', h3, h4⟩
      · exact Or.inl ⟨[e], τ, σ0, σr, rfl, by rw [← eq]; exact hL', hd⟩
      · exact Or.inr ⟨[e], τ, (j, u) :: σ, m', rfl, by simp, hL', h1, h3, h4⟩
    have go : ∀ {σe : Trace n} {m1 : Nat}, LagInv prog W (stepEvF prog F e) (runTrace prog s σe) →
        P (runTrace prog s σe) → M (runTrace prog s σe) m1 → m1 ≤ m → Aw (runTrace prog s σe) j →
        (((stepEvF prog F e).buf j ≠ [] ∧ EvT.flush j ∈ τ) ∨
          (∃ a b, τ = a ++ b ∧ (∃ v, EvT.exec j v ∈ a) ∧ EvT.flush j ∈ b)) →
        Gone prog W P F s (e :: τ) ∨ Lower prog W P M F s m (e :: τ) := by
      intro σe m1 hL1 hP1 hm1 hle hA1 hpre1
      rcases await_F hw hS hR hWt j τ _ _ m1 hL1 hP1 hm1 hA1 hpre1 with hg | hl
      · exact Or.inl hg.cons
      · exact Or.inr (hl.cons hle)
    by_cases hej : evCpu e = j
    · cases e with
      | flush i =>
        have hij : i = j := hej
        subst hij
        obtain ⟨s', hL', hsb, hmv⟩ := hL.flush_moves hS i
        by_cases hb : F.buf i = []
        · obtain ⟨σe, rfl, hσe⟩ := hsb.trace
          cases σe with
          | nil =>
            exact go (σe := []) hL' hP hm (Nat.le_refl _) hA
              (Or.inr (hex (fun v h => by cases h) hb))
          | cons x σ' =>
            have hx : x.1 = i := hσe x List.mem_cons_self
            obtain ⟨k, u⟩ := x
            have hk : k = i := hx
            subst hk
            exact own hL' ⟨u, by
              have : StepsBy prog k (step prog s k u) (runTrace prog (step prog s k u) σ') :=
                StepsBy.of_trace (fun y hy => hσe y (List.mem_cons_of_mem _ hy))
              exact this⟩
        · exact own hL' (hmv hb)
      | exec i v =>
        have hij : i = j := hej
        subst hij
        obtain ⟨s', hL', hsb, hcase⟩ := hL.exec_moves hw hS i v
        rcases hcase with hmv | ⟨hbuf, rfl⟩ | ⟨hid, rfl⟩
        · exact own hL' hmv
        · exact go (σe := []) hL' hP hm (Nat.le_refl _) hA
            (Or.inl ⟨hbuf, hfl (fun h => by cases h)⟩)
        · obtain ⟨m', hm', -, hlt⟩ := hR.step i v hL.reach hP hm (by rw [hid]; exact hP)
          rw [hid] at hm'
          exact Or.inr ⟨[EvT.exec i v], τ, [], m', rfl, by simp, hL', hP, hm', hlt hA⟩
    · obtain ⟨σe, hLe, hσe⟩ := hL.event hw hS e
      rcases tr_other hR hWt j σe s m hL.reach hP hm hA (fun x hx => by rw [hσe x hx]; exact hej) with
        ⟨σ0, σr, eq, hd⟩ | ⟨h1, h2, m', h3, h4⟩
      · exact Or.inl ⟨[e], τ, σ0, σr, rfl, by rw [← eq]; exact hLe, hd⟩
      · refine go hLe h1 h3 h4 h2 ?_
        have hne : e ≠ EvT.flush j := fun h => hej (by rw [h]; rfl)
        by_cases hb : F.buf j = []
        · exact Or.inr (hex (fun v h => hej (by rw [h]; rfl)) hb)
        · exact Or.inl ⟨by rw [stepEvF_buf_other prog F e j hej]; exact hb, hfl hne⟩

/-- **Under a machine that keeps moving.** If in every `Fq` consecutive
events every CPU executes an instruction and every buffer flushes, the
goal is reached in the lagging state within `2 * Fq * m` events. -/
theorem lag_fair_exit (hw : Windows prog W) (hS : Stable prog W Stab CStab)
    (hR : Ranked prog (init n) P Aw M) (hWt : Waits prog (init n) P Aw) {Fq : Nat} :
    ∀ (m : Nat) (F : SysF n) (s : Sys n) (τ : TraceT n), LagInv prog W F s → P s → M s m →
      FairF Fq τ → 2 * Fq * m ≤ τ.length → Gone prog W P F s τ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro F s τ hL hP hm hF hlen
    have hpos := hR.pos hL.reach hP hm
    obtain ⟨j, hA⟩ := hWt.some hL.reach hP
    have h2 : 2 * Fq ≤ τ.length := Nat.le_trans (Nat.le_mul_of_pos_right (2 * Fq) hpos) hlen
    have hsplit : τ = τ.take Fq ++ ((τ.drop Fq).take Fq ++ (τ.drop Fq).drop Fq) := by
      rw [List.take_append_drop, List.take_append_drop]
    obtain ⟨v, hv⟩ := (hF [] τ rfl (by omega) j).2
    have hfl := (hF (τ.take Fq) (τ.drop Fq) (List.take_append_drop Fq τ).symm
      (by simp only [List.length_drop]; omega) j).1
    have hx : τ = (τ.take Fq ++ (τ.drop Fq).take Fq) ++ (τ.drop Fq).drop Fq := by
      rw [List.append_assoc]; exact hsplit
    rcases await_F hw hS hR hWt j (τ.take Fq ++ (τ.drop Fq).take Fq) F s m hL hP hm hA
        (Or.inr ⟨_, _, rfl, ⟨v, hv⟩, hfl⟩) with hg | ⟨τ1, r1, σ1, m', e1, -, hL1, hP1, hM1, hlt⟩
    · rw [hx]; exact hg.append _
    · have hτ : τ = τ1 ++ (r1 ++ (τ.drop Fq).drop Fq) := by
        rw [← List.append_assoc, ← e1]; exact hx
      have hlen1 : τ1.length ≤ 2 * Fq := by
        have := congrArg List.length e1
        simp only [List.length_append, List.length_take, List.length_drop] at this
        omega
      have hlen2 : 2 * Fq * m' ≤ (r1 ++ (τ.drop Fq).drop Fq).length := by
        have h1 := congrArg List.length hτ
        simp only [List.length_append] at h1 ⊢
        have h3 : 2 * Fq * m' + 2 * Fq ≤ 2 * Fq * m := by
          have : 2 * Fq * (m' + 1) ≤ 2 * Fq * m := Nat.mul_le_mul_left (2 * Fq) (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        omega
      have hF2 : FairF Fq (r1 ++ (τ.drop Fq).drop Fq) := FairF.drop (hτ ▸ hF)
      have := ih m' hlt (runF prog F τ1) (runTrace prog s σ1) _ hL1 hP1 hM1 hF2 hlen2
      rw [hτ]; exact this.after

end fairexit

end Model.Switch
