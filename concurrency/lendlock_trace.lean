-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_fifo

/-!
# concurrency/lendlock_trace.lean

A run of concurrency/lendlock.lean's listing is a run of
concurrency/turnstile2.lean's program, with the pops in the same
order (PLAN.md, "G8i"). Proof-only; the listing is unchanged.

concurrency/lendlock_view_step.lean proves that a state seen as a
reachable state of that program steps to one that is (`view_step`),
and each of its cases names the agents' steps that get there
(`Reach.next`, `Reach.stepsK`) inside its proof; the statement, an
existence, forgets them. Here they are the statement. `Steps s2 k s'
ps`: from `s2`, a list of steps of CPU `k`'s two agents reaches a
state `s'` is related to, and the pops among them (the wake's head
store, turnstile2.lean's 63: lock, level, thread) are `ps`.

* `view_trace`: a step of the listing, from a state related to a
  reachable `s2`, is `Steps` from `s2`; the agents' steps make one
  pop, of the same lock, level and thread, exactly when the
  listing's step is the wake's head store (272), and none otherwise.
* `view_run`: so a trace of the listing from its initial state has
  a trace of turnstile2.lean's program beside it, on two agents a
  CPU, ending in a related state, whose pops are the listing's in
  the same order (`pops2`, `popsL`).

The steps, by kind of instruction (lendlock_view_step.lean's tables
and cases): none (`tblS`, and some cases by name); one step of the
thread's agent (`tblA`) or of the second agent (`tblM`), the
instruction renamed; several steps of one agent, where
turnstile2.lean's test takes several instructions for one of the
listing's (its choice of a lock, of the block, the wake or the move,
of a level, and its way back to the loop's top). The fifty-three
cases by name are that module's proofs again, word for word but for
the witness, which is here an explicit list (`Steps.none`,
`Steps.one`, `Steps.steps`; written out of that module's text by a
script, the case `v_p` becoming `w_p`): it could not be read out of
statements that are existences, and that module is not this
grain's to edit. That no step of a several-step case is a pop is a
check of turnstile2.lean's listing: no path of that length from the
agent's pc passes 63 (`noPop`, by `decide`).

concurrency/lendlock_fifo.lean does not use this module: its order
theorems are had a step at a time, the lists being a function of the
memory. This is the reading of a whole run, for whoever wants
turnstile2_fifo.lean's theorems of traces applied to the run seen.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat}

/-! ## Runs of one agent, and the pops of a run -/

/-- The trace of CPU `j` taking a step for each value. -/
def runK {N : Nat} (j : Fin N) (vs : List Nat) : Trace N := vs.map fun v => (j, v)

theorem runTrace_runK {N : Nat} (P : List Instr) (j : Fin N) :
    ∀ (vs : List Nat) (t : Sys N), runTrace P t (runK j vs) = stepsK P j t vs
  | [], _ => rfl
  | v :: vs, t => by
    show runTrace P (step P t j v) (runK j vs) = stepsK P j (step P t j v) vs
    exact runTrace_runK P j vs _

/-- The pops a trace of turnstile2.lean's program makes from `t`, in
order: the lock, the level and the thread of each head store (63). -/
def pops2 {N : Nat} : Sys N → Trace N → List (Nat × Nat × Nat)
  | _, [] => []
  | t, x :: τ =>
    (if (t.cpu x.1).pc = 63 then
      [((t.cpu x.1).l "l", (t.cpu x.1).l "q", (t.cpu x.1).l "t")] else []) ++
    pops2 (step Concurrency.Turnstile2.prog t x.1 x.2) τ

/-- The pops a trace of the listing makes from `s`, in order: the
lock, the level and the thread of each head store of the wake (272). -/
def popsL : Sys n → Trace n → List (Nat × Nat × Nat)
  | _, [] => []
  | s, x :: σ =>
    (if (s.cpu x.1).pc = 272 then
      [((s.cpu x.1).l "l", (s.cpu x.1).l "q", (s.cpu x.1).l "t")] else []) ++
    popsL (step prog s x.1 x.2) σ

theorem pops2_append {N : Nat} : ∀ (a b : Trace N) (t : Sys N),
    pops2 t (a ++ b) = pops2 t a ++ pops2 (runTrace Concurrency.Turnstile2.prog t a) b
  | [], _, _ => rfl
  | x :: a, b, t => by
    simp only [List.cons_append, pops2, runTrace_cons, List.append_assoc]
    rw [pops2_append a b]

/-- No path of `m` steps from pc `p` passes the pop. -/
def noPop (P : List Instr) : Nat → Nat → Bool
  | _, 0 => true
  | p, m + 1 => p != 63 && match P[p]? with
    | some ins => ins.plain && (ins.nextPcs p).all fun q => noPop P q m
    | none => noPop P p m

theorem pops2_runK {N : Nat} (j : Fin N) : ∀ (vs : List Nat) (t : Sys N) (p : Nat),
    (t.cpu j).pc = p → noPop t2L.1 p vs.length = true → pops2 t (runK j vs) = []
  | [], _, _, _, _ => rfl
  | v :: vs, t, p, hp, hq => by
    simp only [List.length_cons, noPop, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    obtain ⟨hne, hm⟩ := hq
    have e0 : (t.cpu j).pc ≠ 63 := by rw [hp]; exact hne
    show (if (t.cpu j).pc = 63 then _ else []) ++
      pops2 (step Concurrency.Turnstile2.prog t j v) (runK j vs) = []
    rw [ite_eq_right e0, List.nil_append]
    cases hi : t2L.1[p]? with
    | none =>
      rw [hi] at hm
      have hi' : Concurrency.Turnstile2.prog[(t.cpu j).pc]? = none := by rw [hp, t2L.2]; exact hi
      rw [step_none hi']
      exact pops2_runK j vs t p hp hm
    | some ins =>
      rw [hi] at hm
      simp only [Bool.and_eq_true, List.all_eq_true] at hm
      obtain ⟨hpl, hall⟩ := hm
      have hi' : Concurrency.Turnstile2.prog[(t.cpu j).pc]? = some ins := by
        rw [hp, t2L.2]; exact hi
      have hpc : ((step Concurrency.Turnstile2.prog t j v).cpu j).pc ∈ ins.nextPcs p := by
        rw [step_plain hi' hpl, ← hp]
        show (upd t.cpu j (execInstr t.g (t.cpu j) v ins).2 j).pc ∈ _
        rw [upd_same]
        exact Wait.exec_pc_mem t.g (t.cpu j) v ins
      exact pops2_runK j vs _ _ rfl (hall _ hpc)

/-! ## The agents' steps for a step of the listing -/

/-- From `s2`, steps of CPU `k`'s two agents reach a state `s'` is
related to, and the pops among them are `ps`. -/
def Steps (s2 : Sys (n + n)) (k : Fin n) (s' : Sys n) (ps : List (Nat × Nat × Nat)) : Prop :=
  ∃ τ : Trace (n + n), (∀ x ∈ τ, x.1 = aI k ∨ x.1 = mI k) ∧
    Rel s' (runTrace Concurrency.Turnstile2.prog s2 τ) ∧ pops2 s2 τ = ps

/-- No step of either agent. -/
theorem Steps.none {s2 : Sys (n + n)} {k : Fin n} {s' : Sys n} (h : Rel s' s2) :
    Steps s2 k s' [] :=
  ⟨[], ⟨fun x hx => by simp at hx, h, rfl⟩⟩

/-- One step of an agent, not at the pop. -/
theorem Steps.one {s2 : Sys (n + n)} {k : Fin n} {s' : Sys n} (j : Fin (n + n))
    (hj : j = aI k ∨ j = mI k) (v2 : Nat) {p : Nat} (hp2 : (s2.cpu j).pc = p) (hne : p ≠ 63)
    (h : Rel s' (step Concurrency.Turnstile2.prog s2 j v2)) : Steps s2 k s' [] :=
  ⟨[(j, v2)], ⟨fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact hj, h,
    by simp [pops2, hp2, hne]⟩⟩

/-- Several steps of one agent, none of them the pop. -/
theorem Steps.steps {s2 : Sys (n + n)} {k : Fin n} {s' : Sys n} (j : Fin (n + n))
    (hj : j = aI k ∨ j = mI k) (vs : List Nat) (m : Nat) {p : Nat} (hp2 : (s2.cpu j).pc = p)
    (hm : vs.length = m) (hq : noPop t2L.1 p m = true)
    (h : Rel s' (stepsK Concurrency.Turnstile2.prog j s2 vs)) : Steps s2 k s' [] :=
  ⟨runK j vs, ⟨fun x hx => by
      simp only [runK, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact hj,
    by rw [runTrace_runK]; exact h, pops2_runK j vs s2 p hp2 (by rw [hm]; exact hq)⟩⟩

-- `step_simp` crosses the listing to the pc.
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
-- The cases share one signature; each uses what it needs of it.
set_option linter.unusedVariables false

variable {s : Sys n} {s2 : Sys (n + n)}

set_option hygiene false in
/-- One step of the thread's agent, at turnstile2.lean's pc `hp2`
names: the goal becomes the relation of the two post-states. -/
macro "a_one' " hp:ident hp2:ident : tactic => `(tactic| (
  refine Steps.one (aI k) (Or.inl rfl) 0 $hp2 (by decide) ?_
  step_simp $hp prog_eq
  step_simp $hp2 Concurrency.Turnstile2.prog_eq))

set_option hygiene false in
macro "m_one' " hp:ident hp2:ident : tactic => `(tactic| (
  refine Steps.one (mI k) (Or.inr rfl) 0 $hp2 (by decide) ?_
  step_simp $hp prog_eq
  step_simp $hp2 Concurrency.Turnstile2.prog_eq))

/-! ## The cases by name

concurrency/lendlock_view_step.lean's, the witness an explicit list. -/

/-! ### The prologue -/

theorem w_0 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 0 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.setCur _ _
  · exact hC.stepA (p := 0) (q := 1) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem w_1 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 1) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 1 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.setSt _ _ _ (by decide)
  · exact hC.stepA (p := 1) (q := 2) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem w_2 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 2) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 2 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.set (Or.inr rfl) _ _
  · exact hC.stepA (p := 2) (q := 3) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem w_3 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 0 := by rw [hC.mpc]; pm hp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_prologue hp2
  refine Steps.steps (mI k) (Or.inr rfl) [0, 0, 0] 3 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsM k _ ?_ ?_
  · refine hR.mem.right (fun w a b c _ => e1 w a b c) (fun τ hτ => (e2 τ ?_).1)
      (fun τ hτ => (e2 τ ?_).2) (fun i hi => e3 i ?_)
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
  · exact hC.stepM (p := 3) (q := 4) (d := some "p") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) e6 rfl e5 (by rw [e4]; simp [phiM, phiM0, hopOldP])
      (by decide) (fun _ hx => nomatch hx) (fun hh => by simp [bM, rg] at hh) (fun hh =>
          by simp [hopOldP] at hh)

/-! ### Into a chain section -/

theorem w_23 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l") f_lRange.1 f_lRange.2
  refine Steps.steps (aI k) (Or.inl rfl) [0, ((s.cpu k).l "l") - 1, 0, 0, 0] 5 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "l") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 23) (q := 24) (d := none) (zs := ["l", "b"]) (nw := ["l"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inr (fun _ => e5))
    (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem w_241 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 241) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l") (by have := f_relL; omega)
      (by have := f_relL; have := f_topB; omega)
  refine Steps.steps (aI k) (Or.inl rfl) [0, ((s.cpu k).l "l") - 1, 0, 0, 0] 5 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "l") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 241) (q := 242) (d := none) (zs := ["l", "b"]) (nw := ["l"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inr (fun _ => e5))
    (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem w_169 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 169) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 3 := by rw [hC.mpc]; pm hp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l2") (by omega) f_l2B
  refine Steps.steps (mI k) (Or.inr rfl) [0, ((s.cpu k).l "l2") - 1, 0, 0, 0] 5 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsM k [0, ((s.cpu k).l "l2") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepM (p := 169) (q := 170) (d := none) (zs := ["l", "b"]) (nw := ["l2"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3
    (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
    (fun x hx => ?_) (fun _ => e5) (fun hh => by simp [hopOldP] at hh)
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρm] using e4

/-! ### The chain locks' words -/

theorem w_24 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 8 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lkn _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 24) (q := 25) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_242 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 242) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 8 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lkn _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 242) (q := 243) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_25 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 9 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 25) (q := 26) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_28 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 12 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 28) (q := 29) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_243 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 243) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 9 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 243) (q := 244) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_246 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 246) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 12 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 246) (q := 247) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_33 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 123 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 33) (q := 34) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_343 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 343) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 123 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one' hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 343) (q := 344) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_218 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 218) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 40 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one' hp hp2
  rw [hb, f_chOwn, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 218) (q := 219) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_170 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 170) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 8 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one' hp hp2
  rw [hb, f_chHop, hR.mem.lkn _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 170) (q := 171) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem w_171 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 171) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 9 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one' hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k hR.mem ?_
  exact hC.stepM (p := 171) (q := 172) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem w_174 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 174) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 12 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one' hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k hR.mem ?_
  exact hC.stepM (p := 174) (q := 175) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem w_179 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 179) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one' hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 179) (q := 180) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem w_186 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 186) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one' hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 186) (q := 187) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem w_90 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  have hl1 : 1 ≤ (s.cpu k).l "x" := f_xB.1
  have hl2 : (s.cpu k).l "x" ≤ NLOCKS := f_xB.2
  m_one' hp hp2
  rw [hb, f_chDrop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 90) (q := 91) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun hh => by simp [hopOldP] at hh)

theorem w_162 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 162) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  have hl1 : 1 ≤ (s.cpu k).l "x" := f_xB.1
  have hl2 : (s.cpu k).l "x" ≤ NLOCKS := f_xB.2
  m_one' hp hp2
  rw [hb, f_chDrop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 162) (q := 163) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun hh => by simp [hopOldP] at hh)

theorem w_89 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 122 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  m_one' hp hp2
  refine hR.nextM k hR.mem ?_
  refine hC.stepM (p := 89) (q := 90) (d := some "ch") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl ?_ (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun _ _ => by simpa [upd_apply] using hb)
  simp [phiM, hopOldP, upd_apply, f_xNe]

theorem w_161 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 161) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 122 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  m_one' hp hp2
  refine hR.nextM k hR.mem ?_
  refine hC.stepM (p := 161) (q := 162) (d := some "ch") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl ?_ (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun _ _ => by simpa [upd_apply] using hb)
  simp [phiM, hopOldP, upd_apply, f_xNe]

/-! ### The block -/

theorem w_32 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 14 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hal : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  step_simp hp prog_eq
  split
  · obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hal]; omega)
    refine Steps.steps (aI k) (Or.inl rfl) [2, 0, 0, 0, 0, 0, 0] 7 hp2 rfl
        (by decide +kernel) (hR.stepsA k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_)
    exact hC.stepA (p := 32) (q := 33) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
          (Or.inl (by decide))
  · obtain ⟨e1, e2, e3, e4⟩ := t2_toBlock hp2
    refine Steps.steps (aI k) (Or.inl rfl) [0, 0] 2 hp2 rfl
        (by decide +kernel) (hR.stepsA k [0, 0] (by rw [e1]; exact hR.mem) ?_)
    exact hC.stepA (p := 32) (q := 37) (d := none) (zs := ["op"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
          (Or.inl (by decide))

theorem w_37 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 16 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 37) (q := 38) (d := some "self") (zs := ["self"]) (nw := ["self"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx
  subst hx
  have hlt : (s.cpu k).id < n := by rw [h.ids k]; exact k.isLt
  simp only [ρa, upd_same, hC.aid, hR.mem.cur _ hlt]
  rfl

theorem w_62 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 18 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5⟩ := t2_level hp2 ((s.cpu k).l "r")
    (by simpa [NPRIO, Concurrency.Lend.NPRIO] using f_rB)
  refine Steps.steps (aI k) (Or.inl rfl) [0, ((s.cpu k).l "r")] 2 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "r")] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 62) (q := 63) (d := some "p") (zs := ["p"]) (nw := ["p"]) hp rfl
    (upd_frame _ _ _) e5 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inl (by decide)) (Or.inl
        (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa, upd_apply] using e4

theorem w_65 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 22 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one' hp hp2
  rw [hs, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 65) (q := 66) (d := some "tq") (zs := ["ts"]) (nw := ["tq"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_216 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 216) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 38 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k ((hR.mem.left (set_other (by decide) _ _)).rightO (by decide) _ _) ?_
  exact hC.stepA (p := 216) (q := 217) (d := none) (zs := []) (nw := []) hp rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

theorem w_217 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 217) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 39 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one' hp hp2
  rw [hs]
  refine hR.nextA k (hR.mem.setSt _ _ _ (by decide)) ?_
  exact hC.stepA (p := 217) (q := 218) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
        (Or.inl (by decide)) (Or.inl (by decide))

theorem w_219 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 219) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 41 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one' hp hp2
  rw [hs]
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 219) (q := 220) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr (fun _ => ?_))
  simp only [upd_same]; exact hR.mem.st _ hle

theorem w_222 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 222) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 44 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one' hp hp2
  rw [hs]
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 222) (q := 223) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr (fun _ => ?_))
  simp only [upd_same]; exact hR.mem.st _ hle

theorem w_220 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 220) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 42 := by rw [hC.apc, hp]; rfl
  have hst := hC.st2 (by omega)
  a_one' hp hp2
  rw [hst]
  by_cases hc : (s.cpu k).l "st2" = 0
  · simp only [hc, mask_zero, beq_self_eq_true, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 220) (q := 221) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
          (by decide)) (Or.inl (by decide))
  · have hm : ¬ mask ((s.cpu k).l "st2") = 0 := fun e => hc (mask_eq_zero.1 e)
    simp only [beq_iff_eq, hc, hm, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 220) (q := 224) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
          (by decide)) (Or.inl (by decide))

theorem w_224 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 224) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 46 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  obtain ⟨e1, e2, e3, e4⟩ := t2_awake hp2
  refine Steps.steps (aI k) (Or.inl rfl) [0, 0, 0] 3 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [0, 0, 0] (by rw [e1, hs]; exact hR.mem.setSt _ _ _ (by decide)) ?_
  exact hC.stepA (p := 224) (q := 225) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
        (Or.inl (by decide))

/-! ### The wake -/

theorem w_248 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 248) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 14 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_toWake hp2
  refine Steps.steps (aI k) (Or.inl rfl) [1, 0, 0] 3 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [1, 0, 0] (by rw [e1]; exact hR.mem) ?_
  exact hC.stepA (p := 248) (q := 249) (d := some "self") (zs := ["op"]) (nw := []) hp rfl
    (upd_frame _ _ _) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
        (Or.inl (by decide))

theorem w_279 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 279) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  a_one' hp hp2
  rw [ht]
  refine hR.nextA k (hR.mem.set (Or.inl (by decide)) _ _) ?_
  exact hC.stepA (p := 279) (q := 280) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
        (Or.inl (by decide)) (Or.inl (by decide))

theorem w_287 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 287) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 78 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  a_one' hp hp2
  rw [ht, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 287) (q := 288) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_295 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 295) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 86 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    obtain ⟨_, j, hj, hm⟩ := (hC2 (aI k)).partner (by omega)
    obtain ⟨hts, ht0⟩ := (hC2 (aI k)).tsActive (by omega)
    obtain ⟨c', e, _, hc', _⟩ := hL.mem _ _ (by rw [hts]; exact ht0) ⟨j, hj, by rw [hts]; exact hm⟩
    have := agent_real hR (i := c') (by
      unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hc'; omega)
    rw [← ht]; omega
  a_one' hp hp2
  rw [ht, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 295) (q := 296) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem w_335 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 335) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  a_one' hp hp2
  simp only [ht, hR.mem.st _ hle]
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · simp only [hc, mask_zero, ↓reduceIte]
    refine hR.nextA k (hR.mem.setSt _ _ _ (by decide)) ?_
    exact hC.stepA (p := 335) (q := 336) (d := some "wo") (zs := ["wo"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
          (Or.inl (by decide)) (Or.inl (by decide))
  · have hm : ¬ mask (s.g "state" ((s.cpu k).l "t")) = 0 := fun e => hc (mask_eq_zero.1 e)
    simp only [hc, hm, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 335) (q := 336) (d := some "wo") (zs := ["wo"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
          (Or.inl (by decide)) (Or.inl (by decide))

theorem w_336 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 336) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 93 := by rw [hC.apc, hp]; rfl
  a_one' hp hp2
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 336) (q := 337) (d := some "i") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

theorem w_344 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 344) :
    Steps s2 k (step prog s k v) [] := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 124 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_out hp2
  refine Steps.steps (aI k) (Or.inl rfl) [0, 0] 2 hp2 rfl
        (by decide +kernel) (?_)
  step_simp hp prog_eq
  refine hR.stepsA k [0, 0] (by rw [e1]; exact hR.mem) ?_
  exact hC.stepA (p := 344) (q := 345) (d := none) (zs := []) (nw := []) hp rfl
    (fun _ _ => rfl) (fun z _ => e4 z) rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

/-! ### Off the CPU and back: RUNNABLE is RUNNING to the agent -/

theorem w_348 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 348) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hrun := (hC2 (aI k)).running (Or.inl (by rw [hC.apc, hp]; decide))
  rw [hC.aid] at hrun
  refine Steps.none ?_
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) (hR.mem.setStL _ _ (fun _ => ?_)) ?_
    (fun j _ => ⟨rfl, rfl⟩)
  · rw [f_selfOff, hrun]; decide
  · exact hC.stepA (a' := s2.cpu (aI k)) (p := 348) (q := 349) (d := some "_") (zs := [])
      (nw := []) hp rfl (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl)
      (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

theorem w_349 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 349) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hrun := (hC2 (aI k)).running (Or.inl (by rw [hC.apc, hp]; decide))
  rw [hC.aid] at hrun
  refine Steps.none ?_
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) (hR.mem.setStL _ _ (fun _ => ?_)) ?_
    (fun j _ => ⟨rfl, rfl⟩)
  · rw [f_selfOff, hrun]; decide
  · exact hC.stepA (a' := s2.cpu (aI k)) (p := 349) (q := 350) (d := some "_") (zs := [])
      (nw := []) hp rfl (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl)
      (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

/-! ### The walk: the second agent's pc turns on the lock stood at -/

theorem w_81 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    Steps s2 k (step prog s k v) [] := by
  refine Steps.none ?_
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 81) (q := 82) (d := some "x") hp rfl (upd_frame _ _ _) rfl
      (by decide) ?_
    (fun _ hne => absurd (by simp [upd_apply]) hne)
  simp [phiM, phiM0, hopOldP, hp, upd_apply]

theorem w_82 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82) :
    Steps s2 k (step prog s k v) [] := by
  refine Steps.none ?_
  step_simp hp prog_eq
  simp only [↓reduceIte]
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 82) (q := 83) (d := none) hp rfl (fun _ _ => rfl) rfl
      (by decide) ?_
    (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
  simp [phiM, phiM0, hopOldP, hp]

theorem w_88 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
    Steps s2 k (step prog s k v) [] := by
  refine Steps.none ?_
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 88) (q := 89) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
    simp [phiM, phiM0, hopOldP, hp]
  · have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 88) (q := 93) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp, hx]

theorem w_160 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 160) :
    Steps s2 k (step prog s k v) [] := by
  refine Steps.none ?_
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 160) (q := 161) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
    simp [phiM, phiM0, hopOldP, hp]
  · have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 160) (q := 165) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp, hx]

theorem w_213 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 213) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  refine Steps.none ?_
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 213) (q := 214) (d := some "x") hp rfl (upd_frame _ _ _) rfl
      (by decide) ?_
    (fun _ _ => by simpa [upd_apply] using (hR.cpu k).mb (by rw [hp]; decide))
  simp [phiM, phiM0, hopOldP, hp, upd_apply, f_hopNe]

theorem w_94 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    Steps s2 k (step prog s k v) [] :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem w_182 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 182) :
    Steps s2 k (step prog s k v) [] :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem w_178 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 178) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 14 := by rw [hC.mpc]; pm hp
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hml : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  step_simp hp prog_eq
  split
  ·
    obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hml]; exact f_l2Pos)
    refine Steps.steps (mI k) (Or.inr rfl) [2, 0, 0, 0, 0, 0, 0] 7 hp2 rfl
        (by decide +kernel) (hR.stepsM k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_)
    exact hC.stepM (p := 178) (q := 179) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun _ hx => nomatch hx)
      (fun _ => by rw [e4 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)
  · refine Steps.none (hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩))
    refine hC.restut (p := 178) (q := 183) (d := none) hp rfl (fun _ _ => rfl) rfl (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp]

theorem w_184 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 184) :
    Steps s2 k (step prog s k v) [] := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 14 := by rw [hC.mpc]; pm hp
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hml : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  have hon : s2.g "on" ((s.cpu k).l "o") = (s2.cpu (mI k)).l "l" := by
    rw [hml, hR.mem.lw "on" (by decide)]; exact (hK k).2 (by omega)
  have ho : (s.cpu k).l "o" < 9 := by
    have hlive : Concurrency.Turnstile2.live s2 ((s.cpu k).l "o") :=
      Classical.byContradiction fun hnl => f_l2Pos (by
        rw [← hml, ← hon]; exact (hL.ownDead _ hnl).2)
    obtain ⟨c', e, _⟩ := hlive
    have := hT.small
    have := c'.isLt
    simp only [Concurrency.Turnstile2.NTHREADS] at *
    omega
  step_simp hp prog_eq
  split
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_toMove hp2 ((s.cpu k).l "p") ((s.cpu k).l "o")
      (by simpa [NPRIO, Concurrency.Lend.NPRIO] using f_pB) ho hon
    refine Steps.steps (mI k) (Or.inr rfl) [2, 0, 0, ((s.cpu k).l "p"), ((s.cpu k).l "o"), 0, 0] 7 hp2 rfl
        (by decide +kernel) (hR.stepsM k [2, 0, 0, ((s.cpu k).l "p"), ((s.cpu k).l "o"), 0, 0]
        (by rw [e1]; exact hR.mem) ?_)
    refine hC.stepM (p := 184) (q := 185) (d := none) (zs := ["op", "p", "t", "m"])
      (nw := ["p", "o"]) hp rfl (fun _ _ => rfl) e6 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun x hx => ?_)
      (fun _ => by rw [e6 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa [ρm] using e4
    · simpa [ρm] using e5
  ·
    obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hml]; exact f_l2Pos)
    refine Steps.steps (mI k) (Or.inr rfl) [2, 0, 0, 0, 0, 0, 0] 7 hp2 rfl
        (by decide +kernel) (hR.stepsM k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_)
    exact hC.stepM (p := 184) (q := 186) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun _ hx => nomatch hx)
      (fun _ => by rw [e4 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)


theorem hand_trace (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat)
    (hx : hPcs.contains (s.cpu k).pc = true) : Steps s2 k (step prog s k v) [] := by
  simp only [hPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp
  · exact w_0 h hT hr hR hK k v hp
  · exact w_1 h hT hr hR hK k v hp
  · exact w_2 h hT hr hR hK k v hp
  · exact w_3 h hT hr hR hK k v hp
  · exact w_23 h hT hr hR hK k v hp
  · exact w_24 h hT hr hR hK k v hp
  · exact w_25 h hT hr hR hK k v hp
  · exact w_28 h hT hr hR hK k v hp
  · exact w_32 h hT hr hR hK k v hp
  · exact w_33 h hT hr hR hK k v hp
  · exact w_37 h hT hr hR hK k v hp
  · exact w_62 h hT hr hR hK k v hp
  · exact w_65 h hT hr hR hK k v hp
  · exact w_81 h hT hr hR hK k v hp
  · exact w_82 h hT hr hR hK k v hp
  · exact w_88 h hT hr hR hK k v hp
  · exact w_89 h hT hr hR hK k v hp
  · exact w_90 h hT hr hR hK k v hp
  · exact w_94 h hT hr hR hK k v hp
  · exact w_160 h hT hr hR hK k v hp
  · exact w_161 h hT hr hR hK k v hp
  · exact w_162 h hT hr hR hK k v hp
  · exact w_169 h hT hr hR hK k v hp
  · exact w_170 h hT hr hR hK k v hp
  · exact w_171 h hT hr hR hK k v hp
  · exact w_174 h hT hr hR hK k v hp
  · exact w_178 h hT hr hR hK k v hp
  · exact w_179 h hT hr hR hK k v hp
  · exact w_182 h hT hr hR hK k v hp
  · exact w_184 h hT hr hR hK k v hp
  · exact w_186 h hT hr hR hK k v hp
  · exact w_213 h hT hr hR hK k v hp
  · exact w_216 h hT hr hR hK k v hp
  · exact w_217 h hT hr hR hK k v hp
  · exact w_218 h hT hr hR hK k v hp
  · exact w_219 h hT hr hR hK k v hp
  · exact w_220 h hT hr hR hK k v hp
  · exact w_222 h hT hr hR hK k v hp
  · exact w_224 h hT hr hR hK k v hp
  · exact w_241 h hT hr hR hK k v hp
  · exact w_242 h hT hr hR hK k v hp
  · exact w_243 h hT hr hR hK k v hp
  · exact w_246 h hT hr hR hK k v hp
  · exact w_248 h hT hr hR hK k v hp
  · exact w_279 h hT hr hR hK k v hp
  · exact w_287 h hT hr hR hK k v hp
  · exact w_295 h hT hr hR hK k v hp
  · exact w_335 h hT hr hR hK k v hp
  · exact w_336 h hT hr hR hK k v hp
  · exact w_343 h hT hr hR hK k v hp
  · exact w_344 h hT hr hR hK k v hp
  · exact w_348 h hT hr hR hK k v hp
  · exact w_349 h hT hr hR hK k v hp


/-! ## Every step, and a run -/

/-- **The agents' steps for a step of the listing.** They make one
pop, of the listing's lock, level and thread, when the step is the
wake's head store, and none otherwise. -/
theorem view_trace (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) :
    Steps s2 k (step prog s k v)
      (if (s.cpu k).pc = 272 then
        [((s.cpu k).l "l", (s.cpu k).l "q", (s.cpu k).l "t")] else []) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega),
      ite_eq_right (by omega)]
    exact Steps.none hR
  have hN : (s.cpu k).pc < 351 := by omega
  have hC := hR.cpu k
  cases hh : hPcs.contains (s.cpu k).pc with
  | true =>
    have hne : (s.cpu k).pc ≠ 272 := fun e => by rw [e] at hh; exact absurd hh (by decide)
    rw [ite_eq_right hne]
    exact hand_trace h hT hr hR hK k v hh
  | false =>
    cases ha : aPcs.contains (s.cpu k).pc with
    | true =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by rw [ha]; rfl)
      rw [← progL.2] at hi
      have hpl : ins.plain = true := by
        simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
      have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v) :=
        hR.matchA hi hpl ho
      have f63 := (aPcs_phi _ hN ha).1
      by_cases h272 : (s.cpu k).pc = 272
      · rw [ite_eq_left h272]
        have hp2 : (s2.cpu (aI k)).pc = 63 := by rw [hC.apc]; exact f63.2 h272
        have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
          simpa [ρa] using hC.la "l" (by rw [h272]; decide)
        have eq : (s2.cpu (aI k)).l "q" = (s.cpu k).l "q" := by
          simpa [ρa] using hC.la "q" (by rw [h272]; decide)
        have et : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
          simpa [ρa] using hC.la "t" (by rw [h272]; decide)
        exact ⟨[(aI k, v)], ⟨fun x hx => by
            simp only [List.mem_singleton] at hx; rw [hx]; exact Or.inl rfl,
          hR', by simp [pops2, hp2, el, eq, et]⟩⟩
      · rw [ite_eq_right h272]
        exact Steps.one (aI k) (Or.inl rfl) v rfl
          (fun e => h272 (f63.1 (by rw [← hC.apc]; exact e))) hR'
    | false =>
      have hne : (s.cpu k).pc ≠ 272 := fun e => by rw [e] at ha; exact absurd ha (by decide)
      rw [ite_eq_right hne]
      cases hm : mPcs.contains (s.cpu k).pc with
      | true =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by rw [hm]; rfl)
        rw [← progL.2] at hi
        have hpl : ins.plain = true := by
          simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1.1
        obtain ⟨hno, -, -, -, -, f63, -⟩ := mPcs_phi _ hN hm
        have hmpc : (s2.cpu (mI k)).pc = phiM0 (s.cpu k).pc := by
          rw [hC.mpc,
            phiM_eq (fun e => by rw [hopOldB_true.2 e] at hno; exact absurd hno (by simp))]
        exact Steps.one (mI k) (Or.inr rfl) v rfl (by rw [hmpc]; exact f63)
          (hR.matchM hi hpl ho)
      | false =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblS hN (by rw [ha, hm, hh]; rfl)
        rw [← progL.2] at hi
        exact Steps.none (hR.stut hi ho)

/-- A trace of the listing from a state seen as a reachable `s2` has
a trace of turnstile2.lean's program from `s2` beside it. -/
theorem view_run_from (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) :
    ∀ (σ : Trace n) {s : Sys n} {s2 : Sys (n + n)}, Inv s → (∀ c, OnK s.g (s.cpu c)) →
      Reach Concurrency.Turnstile2.prog (init (n + n)) s2 → Rel s s2 →
      ∃ τ : Trace (n + n), Rel (runTrace prog s σ) (runTrace Concurrency.Turnstile2.prog s2 τ) ∧
        pops2 s2 τ = popsL s σ
  | [], _, _, _, _, _, hR => ⟨[], hR, rfl⟩
  | (k, v) :: σ, s, s2, hI, hK, hr, hR => by
    have hT := Concurrency.Turnstile2.inv_reach hn hr
    obtain ⟨τ1, -, hR1, hp1⟩ := view_trace hI hT hr hR hK k v
    obtain ⟨τ2, hR2, hp2⟩ := view_run_from hn σ (inv_step hI k v) (onK_step hI hT hR hK k v)
      (hr.runTrace τ1) hR1
    refine ⟨τ1 ++ τ2, by rw [runTrace_append]; exact hR2, ?_⟩
    rw [pops2_append, hp1, hp2]
    rfl

/-- **A run of the listing is a run of turnstile2.lean's program,
with the pops in the same order.** For every trace of the listing
from its initial state, on at most four CPUs, there is a trace of
that program from its own, on two agents a CPU, that ends in a
related state and makes the same pops (lock, level, thread) in the
same order. -/
theorem view_run (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (σ : Trace n) :
    ∃ τ : Trace (n + n),
      Rel (runTrace prog (init n) σ) (runTrace Concurrency.Turnstile2.prog (init (n + n)) τ) ∧
      pops2 (init (n + n)) τ = popsL (init n) σ :=
  view_run_from hn σ (vinv_reach hn Reach.refl).inv (vinv_reach hn Reach.refl).onK Reach.refl
    rel_init

/-- info: 'Concurrency.LendLock.view_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_trace
/-- info: 'Concurrency.LendLock.view_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_run

end Concurrency.LendLock
