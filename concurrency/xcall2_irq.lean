-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2
import concurrency.xcall_irq

/-!
# concurrency/xcall2_irq.lean

The second family's cross-call under interrupts: the push window and
the wait's poll masked (PLAN.md, "Cross-calls, realised", the owner's
decision of 2026-11-12; "In flight", row C2, grain C2.3).
concurrency/xcall_irq.lean is the first family's and is the model of
this module: the same discipline, on the same `n + n` agents (agent
`c < n` is CPU `c`'s thread level, `n + c` its interrupt level, the
first family's `thr` and `stub`), over concurrency/xcall2.lean's
program.

* The interrupt level starts a stub (leaves pc 0) only while the
  thread level is at an unmasked pc, runs nothing but the drain of its
  own mailbox (pcs 54 to 69), and is idle again at pc 0.
* The thread level steps only while its interrupt level is idle, and
  only issues cross-calls.

`IReach M` is reachability under the discipline with `M` the masked
thread-level pcs. `masked` is the two stretches the program masks, and
the `prim`s agree with it: the push window, pcs 21 to 24 (after the
`intr_off` of pc 20, to the `intr_on` of pc 24), and the poll, pcs 34
to 48 (after the `intr_off` of pc 33, to the `intr_on` of pc 48), in
which the whole chain the exchange of pc 34 took is walked.

* `spin_runnable`, as xcall_irq.lean's: with `masked`, a drain holding
  a request whose link reads pending waits for the thread level of a
  CPU whose interrupt level is idle, which is allowed to step, and
  whose step writes the link.
* `lax_deadlock`, as xcall_irq.lean's, with the push window open and
  the poll still masked (`pollOnly`): the same two-CPU schedule
  reaches a state where each stub spins on the link the other CPU's
  interrupted thread level has not stored, and (`dead_forever`, for
  any masked set) never leaves it. Masking the poll does not mend an
  open push window.
* New, `held_moves`: under `masked`, an agent in a drain's walk (from
  the exchange that took a chain off its mailbox, through each
  request's handler and fetch-and-add, to the loop's test: pcs 35 to
  47 and the stub's 56 to 68) is a stub, or a thread level at a masked
  pc; either way it is allowed every step (it moves), and the other
  level of its CPU is allowed none (its CPU runs no other agent). So a
  request off a mailbox and not yet acknowledged is in the hands of
  code that moves. With the first family's masked set (the push window
  alone) this is false: the thread level's walk is then at unmasked
  pcs, its stub may start there and keep it from moving
  (concurrency/xcall_flood_sim.py's schedule); concurrency/
  xcall2_sim.py checks `held_moves` in every state it reaches, and
  that it fails with the poll open.

What is read, not proved: xcall_irq.lean's list, unchanged (that an
x86 interrupt is this discipline, that `intr_disable` and `intr_set`
bound the masked stretches as the `prim`s do, that a masked CPU
executes its next instruction). The bound on a whole call is grain
C2.4's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (thr stub thr_ne_stub thr_inj stub_inj)

variable {n : Nat}

/-! ## The discipline -/

/-- Whether agent `a` may take a step with choice `v`: xcall_irq.lean's
`Allowed`, the stub's choice of mailbox at its pc here (54). -/
def Allowed (M : Nat → Prop) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) : Prop :=
  (∃ c : Fin n, a = thr c ∧ (s.cpu (stub c)).pc = 0 ∧ ((s.cpu a).pc = 1 → v = 0)) ∨
  (∃ c : Fin n, a = stub c ∧ ((s.cpu a).pc = 0 → ¬ M (s.cpu (thr c)).pc) ∧
    ((s.cpu a).pc = 1 → v = 1) ∧ ((s.cpu a).pc = 54 → v = c.val))

inductive IReach (M : Nat → Prop) : {n : Nat} → Sys (n + n) → Prop
  | init {n : Nat} : IReach M (init (n + n))
  | next {n : Nat} {s : Sys (n + n)} (a : Fin (n + n)) (v : Nat) :
      IReach M s → Allowed M s a v → IReach M (Model.step prog s a v)

/-- A disciplined run is a run: xcall2.lean's theorems hold of it. -/
theorem IReach.reach {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) :
    Reach prog (Model.init (n + n)) s := by
  induction h with
  | init => exact .refl
  | next a v _ _ ih => exact .next a v ih

/-- The push window and the poll: from after each `intr_off` to its
`intr_on`. -/
def masked (pc : Nat) : Prop := (21 ≤ pc ∧ pc ≤ 24) ∨ (34 ≤ pc ∧ pc ≤ 48)

/-- The poll alone: the push window left open. -/
def pollOnly (pc : Nat) : Prop := 34 ≤ pc ∧ pc ≤ 48

theorem step_other {m : Nat} (s : Sys m) (k j : Fin m) (v : Nat) (hjk : j ≠ k) :
    (Model.step prog s k v).cpu j = s.cpu j := by
  unfold Model.step
  split
  · rfl
  · simp [upd_apply, hjk]
  · simp [upd_apply, hjk]
  · simp [upd_apply, hjk]

/-- While a CPU's interrupt level is active, its thread level is at an
unmasked pc. -/
theorem IReach.unmasked {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n)
    (hs : (s.cpu (stub c)).pc ≠ 0) : ¬ M (s.cpu (thr c)).pc := by
  induction h with
  | init => exact absurd rfl hs
  | @next s a v _ hal ih =>
    rcases hal with ⟨c', ha, hidle, _⟩ | ⟨c', ha, hstart, _⟩
    · subst ha
      rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)] at hs
      by_cases hcc : c = c'
      · subst hcc; exact absurd hidle hs
      · rw [step_other _ _ _ _ (fun e => hcc (thr_inj e))]; exact ih hs
    · subst ha
      rw [step_other _ _ _ _ (thr_ne_stub c c')]
      by_cases hcc : c = c'
      · subst hcc
        by_cases h0 : (s.cpu (stub c)).pc = 0
        · exact hstart h0
        · exact ih h0
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))] at hs; exact ih hs

/-! ## Where each level can be -/

/-- An interrupt level: idle, on its way into the drain, or in it. -/
def StubAt (c : Cpu) : Prop :=
  c.pc = 0 ∨ c.pc = 1 ∨ (c.pc = 2 ∧ c.l "do" = 1) ∨ (54 ≤ c.pc ∧ c.pc ≤ 69)

theorem stubAt_step {s : Sys (n + n)} (c : Fin n) (v : Nat) (h : StubAt (s.cpu (stub c)))
    (hv : (s.cpu (stub c)).pc = 1 → v = 1) :
    StubAt ((Model.step prog s (stub c) v).cpu (stub c)) := by
  rcases h with hp | hp | ⟨hp, hd⟩ | ⟨h1, h2⟩
  · step_simp hp prog_eq; simp [StubAt, upd_apply]
  · have := hv hp; subst this
    step_simp hp prog_eq; simp [StubAt, upd_apply]
  · step_simp hp prog_eq; simp [StubAt, upd_apply, hd]
  · pc_cases (s.cpu (stub c)).pc : 54 .. 70 with hp
    · omega
    all_goals first
      | omega
      | (step_simp hp prog_eq; simp [StubAt, upd_apply]; done)
      | (step_simp hp prog_eq; simp [StubAt, upd_apply]; split <;> simp)

theorem IReach.stubAt {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n) :
    StubAt (s.cpu (stub c)) := by
  induction h with
  | init => exact Or.inl rfl
  | @next s a v _ hal ih =>
    rcases hal with ⟨c', ha, _, _⟩ | ⟨c', ha, _, hv, _⟩
    · subst ha; rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)]; exact ih
    · subst ha
      by_cases hcc : c = c'
      · subst hcc; exact stubAt_step c v ih hv
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))]; exact ih

/-- A thread level: never in the stub's drain (pcs 54 to 68). -/
def ThrAt (c : Cpu) : Prop := (c.pc ≤ 53 ∨ c.pc = 69) ∧ (c.pc = 2 → c.l "do" = 0)

theorem thrAt_step {s : Sys (n + n)} (c : Fin n) (v : Nat) (h : ThrAt (s.cpu (thr c)))
    (hv : (s.cpu (thr c)).pc = 1 → v = 0) :
    ThrAt ((Model.step prog s (thr c) v).cpu (thr c)) := by
  obtain ⟨hr, hd⟩ := h
  pc_cases (s.cpu (thr c)).pc : 0 .. 70 with hp
  · omega
  · step_simp hp prog_eq; simp [ThrAt, upd_apply]
  · have := hv hp; subst this
    step_simp hp prog_eq; simp [ThrAt, upd_apply]
  · step_simp hp prog_eq; simp [ThrAt, upd_apply, hd hp]
  all_goals first
    | omega
    | (step_simp hp prog_eq; simp [ThrAt, upd_apply]; done)
    | (step_simp hp prog_eq; simp [ThrAt, upd_apply]; split <;> simp)

theorem IReach.thrAt {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n) :
    ThrAt (s.cpu (thr c)) := by
  induction h with
  | init => exact ⟨Or.inl (by simp [Model.init]), fun h0 => by simp [Model.init] at h0⟩
  | @next s a v _ hal ih =>
    rcases hal with ⟨c', ha, _, hv⟩ | ⟨c', ha, _, _, _⟩
    · subst ha
      by_cases hcc : c = c'
      · subst hcc; exact thrAt_step c v ih hv
      · rw [step_other _ _ _ _ (fun e => hcc (thr_inj e))]; exact ih
    · subst ha; rw [step_other _ _ _ _ (thr_ne_stub c c')]; exact ih

/-- Every agent is one CPU's thread level or its interrupt level. -/
theorem thr_or_stub (a : Fin (n + n)) : (∃ c : Fin n, a = thr c) ∨ (∃ c : Fin n, a = stub c) := by
  by_cases ha : a.val < n
  · exact Or.inl ⟨⟨a.val, ha⟩, Fin.ext (by simp [thr])⟩
  · exact Or.inr ⟨⟨a.val - n, by have := a.isLt; omega⟩, Fin.ext (by simp [stub]; omega)⟩

/-! ## With the window masked, the linker can always move -/

/-- **No drain waits on a CPU that cannot move** (xcall_irq.lean,
`spin_runnable`). Under the discipline with `masked`, a drain at
either level that holds a request whose link reads pending is waiting
for the thread level of a CPU whose interrupt level is idle: that
agent is allowed to step, and its step writes the link, which then no
longer reads pending. -/
theorem spin_runnable (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) (d : Fin (n + n))
    (hq : 36 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44)
    (hpend : s.g "next" ((s.cpu d).l "cur" * 4096 + (s.cpu d).l "m") = 1) :
    ∃ c : Fin n, c.val + 2 = (s.cpu d).l "cur" ∧ (s.cpu (thr c)).pc = 23 ∧
      (s.cpu (stub c)).pc = 0 ∧ ∀ v, Allowed masked s (thr c) v ∧
        (Model.step prog s (thr c) v).g "next" ((s.cpu d).l "cur" * 4096 + (s.cpu d).l "m") ≠ 1 := by
  obtain ⟨i, hi, hp, hr, ht, hold⟩ := pending_has_linker hn h.reach d hq hpend
  -- the linker is not an interrupt level: those never issue
  have hlt : i.val < n := by
    refine Classical.byContradiction fun hge => ?_
    have hst := h.stubAt (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n)
    have e : stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n) = i :=
      Fin.ext (by simp [stub]; omega)
    rw [e] at hst
    rcases hst with h0 | h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
  have e : thr (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext (by simp [thr])
  refine ⟨⟨i.val, hlt⟩, hi, by rw [e]; exact hp, ?_, fun v => ⟨?_, ?_⟩⟩
  · refine Classical.byContradiction fun hs => ?_
    have := h.unmasked ⟨i.val, hlt⟩ hs
    rw [e, hp] at this; exact this (Or.inl ⟨by omega, by omega⟩)
  · refine Or.inl ⟨⟨i.val, hlt⟩, rfl, ?_, fun h1 => by rw [e, hp] at h1; omega⟩
    refine Classical.byContradiction fun hs => ?_
    have := h.unmasked ⟨i.val, hlt⟩ hs
    rw [e, hp] at this; exact this (Or.inl ⟨by omega, by omega⟩)
  · rw [e]
    step_simp hp prog_eq
    simp [Store.set_def, hr, ht]; exact hold

/-! ## A held request's holder moves -/

/-- **A request off a mailbox is in the hands of code that moves.**
Under the discipline with `masked`, an agent in a drain's walk (pcs 35
to 47, the stub's 56 to 68: from the exchange that took the chain to
the loop's test, so every request it took and has not acknowledged)
is CPU `c`'s stub, or CPU `c`'s thread level at a masked pc with its
stub idle. It is allowed every step, and the other level of its CPU
is allowed none: the CPU runs no other agent until the walk ends. -/
theorem held_moves {s : Sys (n + n)} (h : IReach masked s) (d : Fin (n + n))
    (hq : 35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 47) :
    (∀ v, Allowed masked s d v) ∧ ∃ c : Fin n,
      (d = stub c ∧ ∀ v, ¬ Allowed masked s (thr c) v) ∨
      (d = thr c ∧ masked (s.cpu d).pc ∧ (s.cpu (stub c)).pc = 0 ∧
        ∀ v, ¬ Allowed masked s (stub c) v) := by
  rcases thr_or_stub d with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · -- a thread level: its walk is the poll's, masked
    have ht := (h.thrAt c).1
    have hp : 35 ≤ (s.cpu (thr c)).pc ∧ (s.cpu (thr c)).pc ≤ 47 := by
      revert hq; simp only [dq]; (repeat' split) <;> omega
    have hm : masked (s.cpu (thr c)).pc := Or.inr ⟨by omega, by omega⟩
    have hs : (s.cpu (stub c)).pc = 0 :=
      Classical.byContradiction fun hs => h.unmasked c hs hm
    refine ⟨fun v => Or.inl ⟨c, rfl, hs, fun h1 => by omega⟩, c, Or.inr ⟨rfl, hm, hs, ?_⟩⟩
    rintro v (⟨c', e, _⟩ | ⟨c', e, hstart, _⟩)
    · exact thr_ne_stub c' c e.symm
    · rw [← stub_inj e] at hstart; exact hstart hs hm
  · -- a stub: in its walk, so not idle
    have hst := h.stubAt c
    have hp : 56 ≤ (s.cpu (stub c)).pc ∧ (s.cpu (stub c)).pc ≤ 68 := by
      revert hq; simp only [dq]
      rcases hst with h0 | h0 | ⟨h0, _⟩ | ⟨h1, h2⟩ <;> (repeat' split) <;> omega
    refine ⟨fun v => Or.inr ⟨c, rfl, fun h0 => by omega, fun h1 => by omega, fun h1 => by omega⟩,
      c, Or.inl ⟨rfl, ?_⟩⟩
    rintro v (⟨c', e, hidle, _⟩ | ⟨c', e, _⟩)
    · rw [← thr_inj e] at hidle; omega
    · exact thr_ne_stub c c' e

/-! ## With the push window open, a deadlock

Two CPUs, the poll masked and the push window not. The schedule is
xcall_irq.lean's: each thread level to its link store (pc 23) with the
other's mailbox as its target, then each interrupt level into the
drain, to the spin on a link that reads pending. -/

/-- Each stub is in the spin on a pending link (pcs 58 to 61), and
each thread level is at its link store, behind its stub. -/
def Dead (s : Sys (2 + 2)) : Prop :=
  ∀ c : Fin 2, (s.cpu (thr c)).pc = 23 ∧
    s.g "next" ((s.cpu (stub c)).l "cur" * 4096 + (s.cpu (stub c)).l "m") = 1 ∧
    ((s.cpu (stub c)).pc = 59 ∨ (s.cpu (stub c)).pc = 60 ∨
     (((s.cpu (stub c)).pc = 58 ∨ (s.cpu (stub c)).pc = 61) ∧ (s.cpu (stub c)).l "nxt" = 1))

/-- **The deadlock is for ever.** Under the discipline with any masked
set, a dead state's successors are dead: no thread level is allowed a
step, and a stub's step is another turn of its spin. -/
theorem dead_forever {M : Nat → Prop} {s : Sys (2 + 2)} (h : Dead s) (a : Fin (2 + 2)) (v : Nat)
    (hal : Allowed M s a v) : Dead (Model.step prog s a v) := by
  rcases hal with ⟨c, _, hidle, _⟩ | ⟨c, ha, _, _, _⟩
  · have := (h c).2.2; omega
  · subst ha
    have hg : (Model.step prog s (stub c) v).g = s.g := by
      rcases (h c).2.2 with hp | hp | ⟨hp | hp, _⟩ <;> step_simp hp prog_eq
    intro c'
    rw [step_other _ _ _ _ (thr_ne_stub c' c), hg]
    refine ⟨(h c').1, ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      obtain ⟨_, hlink, hpc⟩ := h c'
      rcases hpc with hp | hp | ⟨hp | hp, hx⟩
      · step_simp hp prog_eq; simp [upd_apply, hlink]
      · step_simp hp prog_eq; simp [upd_apply, hlink]
      · step_simp hp prog_eq; simp [upd_apply, hlink, hx]
      · step_simp hp prog_eq; simp [upd_apply, hlink, hx]
    · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))]; exact (h c').2

def runTrace (tr : List (Fin (2 + 2) × Nat)) (s : Sys (2 + 2)) : Sys (2 + 2) :=
  tr.foldl (fun s av => Model.step prog s av.1 av.2) s

/-- The discipline with `pollOnly`, decidably, for the two-CPU trace. -/
def allowedB (s : Sys (2 + 2)) (a : Fin (2 + 2)) (v : Nat) : Bool :=
  if a.val < 2 then
    (s.cpu ⟨2 + a.val % 2, by omega⟩).pc == 0 && ((s.cpu a).pc != 1 || v == 0)
  else
    ((s.cpu a).pc != 0 ||
      !(decide (34 ≤ (s.cpu ⟨a.val - 2, by omega⟩).pc) && decide ((s.cpu ⟨a.val - 2, by omega⟩).pc ≤ 48))) &&
    ((s.cpu a).pc != 1 || v == 1) && ((s.cpu a).pc != 54 || v == a.val - 2)

def checkTrace : List (Fin (2 + 2) × Nat) → Sys (2 + 2) → Bool
  | [], _ => true
  | (a, v) :: tr, s => allowedB s a v && checkTrace tr (Model.step prog s a v)

theorem allowedB_sound {s : Sys (2 + 2)} {a : Fin (2 + 2)} {v : Nat} (h : allowedB s a v = true) :
    Allowed pollOnly s a v := by
  unfold allowedB at h
  by_cases ha : a.val < 2
  · simp only [ha, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    refine Or.inl ⟨⟨a.val, ha⟩, Fin.ext (by simp [thr]), ?_, fun h1 => ?_⟩
    · have e : stub (⟨a.val, ha⟩ : Fin 2) = ⟨2 + a.val % 2, by omega⟩ := Fin.ext (by simp [stub]; omega)
      rw [e]; exact h.1
    · rcases h.2 with h2 | h2
      · exact absurd h1 h2
      · exact h2
  · simp only [ha, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    have e : thr (⟨a.val - 2, by have := a.isLt; omega⟩ : Fin 2) = ⟨a.val - 2, by omega⟩ :=
      Fin.ext (by simp [thr])
    refine Or.inr ⟨⟨a.val - 2, by have := a.isLt; omega⟩, Fin.ext (by simp [stub]; omega),
      fun h0 hm => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [e] at hm
      rcases h.1.1 with h2 | h2 | h2
      · exact h2 h0
      · exact h2 hm.1
      · exact h2 hm.2
    · rcases h.1.2 with h2 | h2
      · exact absurd h1 h2
      · exact h2
    · rcases h.2 with h2 | h2
      · exact absurd h1 h2
      · exact h2

theorem ireach_trace : ∀ (tr : List (Fin (2 + 2) × Nat)) (s : Sys (2 + 2)),
    IReach pollOnly s → checkTrace tr s = true → IReach pollOnly (runTrace tr s)
  | [], _, h, _ => h
  | (a, v) :: tr, s, h, hc => by
    simp only [checkTrace, Bool.and_eq_true] at hc
    exact ireach_trace tr _ (.next a v h (allowedB_sound hc.1)) hc.2

/-- xcall_irq.lean's schedule, step for step: the issue's pcs to the
link store are the same here, and the stub's drain is the first
family's two pcs on. -/
def laxBad : Sys (2 + 2) := runTrace XCall.laxTrace (init (2 + 2))

/-- **With the push window open, the cross-call deadlocks**, the poll
masked or not. On two CPUs the discipline with `pollOnly` reaches a
dead state: each CPU's stub spins on the link the other CPU's
interrupted code has not written, and (`dead_forever`) never will. -/
theorem lax_deadlock : ∃ s : Sys (2 + 2), IReach pollOnly s ∧ Dead s := by
  refine ⟨laxBad, ireach_trace _ _ .init (by decide +kernel), ?_⟩
  have h0 : (laxBad.cpu (thr 0)).pc = 23 ∧ (laxBad.cpu (thr 1)).pc = 23 := by decide +kernel
  have h2 : (laxBad.cpu (stub 0)).pc = 58 ∧ (laxBad.cpu (stub 0)).l "nxt" = 1 ∧
      laxBad.g "next" ((laxBad.cpu (stub 0)).l "cur" * 4096 + (laxBad.cpu (stub 0)).l "m") = 1 := by
    decide +kernel
  have h3 : (laxBad.cpu (stub 1)).pc = 58 ∧ (laxBad.cpu (stub 1)).l "nxt" = 1 ∧
      laxBad.g "next" ((laxBad.cpu (stub 1)).l "cur" * 4096 + (laxBad.cpu (stub 1)).l "m") = 1 := by
    decide +kernel
  intro c
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · exact ⟨h0.1, h2.2.2, Or.inr (Or.inr ⟨Or.inl h2.1, h2.2.1⟩)⟩
  · exact ⟨h0.2, h3.2.2, Or.inr (Or.inr ⟨Or.inl h3.1, h3.2.1⟩)⟩

/-- info: 'Concurrency.XCall2.spin_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_runnable
/-- info: 'Concurrency.XCall2.held_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms held_moves
/-- info: 'Concurrency.XCall2.lax_deadlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lax_deadlock
/-- info: 'Concurrency.XCall2.dead_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dead_forever

end Concurrency.XCall2
