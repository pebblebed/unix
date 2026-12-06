-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall

/-!
# concurrency/xcall_irq.lean

The cross-call under interrupts: why the push window is masked.

concurrency/xcall.lean proves the protocol safe with every agent free
to step at any time, which covers a stub interrupting its own CPU. It
cannot say whether a drain's wait on a pending link ends, because that
depends on what an interrupt is: while a CPU runs a stub, the code it
interrupted does not move. This module adds that, as a discipline on
the schedules of the same program over `n + n` agents: agent `c < n`
is CPU `c`'s thread level and agent `n + c` its interrupt level.

* The interrupt level starts a stub (leaves pc 0) only while the
  thread level is at a pc where the CPU is unmasked, runs nothing but
  the drain of its own mailbox, and is idle again at pc 0.
* The thread level steps only while its interrupt level is idle, and
  only issues cross-calls.

`IReach M` is reachability under the discipline with `M` the set of
masked thread-level pcs. Two results, about the same program text:

* `spin_runnable`, with the window masked (`M = masked`, pcs 21 to
  24, from after `intr_disable` to `intr_set`): whenever a drain, at
  either level, holds a request whose link reads pending, the linker
  is the thread level of a CPU whose interrupt level is idle; it is
  allowed to step, and its step writes the link. So no drain waits on
  a CPU that cannot move: the wait is one instruction of a masked CPU.

* `lax_deadlock`, with nothing masked (`M` empty: the code as it was
  before 2026-11-10, where the window was guarded by preemption being
  off, which does not keep interrupts out): two CPUs cross-call each
  other, each takes the cross-call interrupt between its exchange and
  its link store, and each stub then spins on the other's pending
  link. `Dead` holds of that state and of every state after it under
  the discipline (`dead_forever`): neither thread level is ever
  allowed another step, so neither link is ever written.

What is read, not proved: that an x86 interrupt is this discipline
(the stub runs to its IRET with interrupts masked, on the interrupted
context's CPU; arch/x86_64/INVARIANTS.md, hal/entry.S), that
`intr_disable` and `intr_set` (hal/intr.lean) bound the window as the
two `prim`s do in the program, and that a masked CPU executes its
next instruction (no NMI handler waits on a cross-call). A bound on
the whole call needs the interrupt's arrival (IPI_MAX) and the
targets' masked sections (INTR_OFF_MAX), which are outside the model;
the second is a bound only because an initiator holds no core lock,
so no masked target waits for it (concurrency/INVARIANTS.md,
"Cross-calls"), a rule on the callers that nothing here checks.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall
open Model

variable {n : Nat}

/-! ## The discipline -/

/-- CPU `c`'s thread level and interrupt level. -/
def thr (c : Fin n) : Fin (n + n) := ⟨c.val, by omega⟩
def stub (c : Fin n) : Fin (n + n) := ⟨n + c.val, by omega⟩

/-- Whether agent `a` may take a step with choice `v`. A thread-level
agent: its interrupt level is idle, and what it chooses to do is a
cross-call. An interrupt-level agent: it starts only while its thread
level is unmasked, and what it does is drain its own CPU's mailbox. -/
def Allowed (M : Nat → Prop) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) : Prop :=
  (∃ c : Fin n, a = thr c ∧ (s.cpu (stub c)).pc = 0 ∧ ((s.cpu a).pc = 1 → v = 0)) ∨
  (∃ c : Fin n, a = stub c ∧ ((s.cpu a).pc = 0 → ¬ M (s.cpu (thr c)).pc) ∧
    ((s.cpu a).pc = 1 → v = 1) ∧ ((s.cpu a).pc = 52 → v = c.val))

inductive IReach (M : Nat → Prop) : {n : Nat} → Sys (n + n) → Prop
  | init {n : Nat} : IReach M (init (n + n))
  | next {n : Nat} {s : Sys (n + n)} (a : Fin (n + n)) (v : Nat) :
      IReach M s → Allowed M s a v → IReach M (Model.step prog s a v)

/-- A disciplined run is a run: xcall.lean's theorems hold of it. -/
theorem IReach.reach {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) :
    Reach prog (Model.init (n + n)) s := by
  induction h with
  | init => exact .refl
  | next a v _ _ ih => exact .next a v ih

/-- The push window: from after `intr_disable` to `intr_set`. -/
def masked (pc : Nat) : Prop := 21 ≤ pc ∧ pc ≤ 24

theorem thr_ne_stub (c c' : Fin n) : thr c ≠ stub c' := fun e => by
  have := congrArg Fin.val e; simp [thr, stub] at this; omega
theorem thr_inj {c c' : Fin n} (e : thr c = thr c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simpa [thr] using this)
theorem stub_inj {c c' : Fin n} (e : stub c = stub c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simp [stub] at this; omega)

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
    · -- a thread level moved: its own stub is idle; another's is as it was
      subst ha
      rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)] at hs
      by_cases hcc : c = c'
      · subst hcc; exact absurd hidle hs
      · rw [step_other _ _ _ _ (fun e => hcc (thr_inj e))]; exact ih hs
    · -- an interrupt level moved: the thread levels are as they were
      subst ha
      rw [step_other _ _ _ _ (thr_ne_stub c c')]
      by_cases hcc : c = c'
      · subst hcc
        by_cases h0 : (s.cpu (stub c)).pc = 0
        · exact hstart h0
        · exact ih h0
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))] at hs; exact ih hs

/-! ## The interrupt level only drains -/

/-- Where an interrupt-level agent can be: idle, on its way into the
drain, or in it. Never in a cross-call of its own. -/
def StubAt (c : Cpu) : Prop :=
  c.pc = 0 ∨ c.pc = 1 ∨ (c.pc = 2 ∧ c.l "do" = 1) ∨ (52 ≤ c.pc ∧ c.pc ≤ 67)

theorem stubAt_step {s : Sys (n + n)} (c : Fin n) (v : Nat) (h : StubAt (s.cpu (stub c)))
    (hv : (s.cpu (stub c)).pc = 1 → v = 1) :
    StubAt ((Model.step prog s (stub c) v).cpu (stub c)) := by
  rcases h with hp | hp | ⟨hp, hd⟩ | ⟨h1, h2⟩
  · step_simp hp prog_eq; simp [StubAt, upd_apply]
  · have := hv hp; subst this
    step_simp hp prog_eq; simp [StubAt, upd_apply]
  · step_simp hp prog_eq; simp [StubAt, upd_apply, hd]
  · pc_cases (s.cpu (stub c)).pc : 52 .. 68 with hp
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

/-! ## With the window masked, the linker can always move -/

/-- **No drain waits on a CPU that cannot move.** Under the discipline
with the push window masked, a drain at either level that holds a
request whose link reads pending is waiting for the thread level of a
CPU whose interrupt level is idle: that agent is allowed to step, and
its step writes the link, which then no longer reads pending. -/
theorem spin_runnable (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) (d : Fin (n + n))
    (hq : 35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 43)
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
    rw [e, hp] at this; exact this ⟨by omega, by omega⟩
  · refine Or.inl ⟨⟨i.val, hlt⟩, rfl, ?_, fun h1 => by rw [e, hp] at h1; omega⟩
    refine Classical.byContradiction fun hs => ?_
    have := h.unmasked ⟨i.val, hlt⟩ hs
    rw [e, hp] at this; exact this ⟨by omega, by omega⟩
  · rw [e]
    step_simp hp prog_eq
    simp [Store.set_def, hr, ht]; exact hold

/-! ## With the window open, a deadlock

Two CPUs. The trace below takes each thread level to its link store
(pc 23) with the other's mailbox as its target, then each interrupt
level into the drain, to the spin on a link that reads pending. -/

/-- Each stub is in the spin on a pending link, and each thread level
is at its link store, behind its stub. -/
def Dead (s : Sys (2 + 2)) : Prop :=
  ∀ c : Fin 2, (s.cpu (thr c)).pc = 23 ∧
    s.g "next" ((s.cpu (stub c)).l "cur" * 4096 + (s.cpu (stub c)).l "m") = 1 ∧
    ((s.cpu (stub c)).pc = 57 ∨ (s.cpu (stub c)).pc = 58 ∨
     (((s.cpu (stub c)).pc = 56 ∨ (s.cpu (stub c)).pc = 59) ∧ (s.cpu (stub c)).l "nxt" = 1))

/-- **The deadlock is for ever.** Under the discipline with nothing
masked, a dead state's successors are dead: no thread level is allowed
a step, and a stub's step is another turn of its spin. -/
theorem dead_forever {s : Sys (2 + 2)} (h : Dead s) (a : Fin (2 + 2)) (v : Nat)
    (hal : Allowed (fun _ => False) s a v) : Dead (Model.step prog s a v) := by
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

/-- The schedule: agent and choice, step by step. Agents 0 and 1 are
the thread levels, 2 and 3 the interrupt levels. -/
def laxTrace : List (Fin (2 + 2) × Nat) :=
  -- CPU 0 calls: 13 chooses two CPUs online, the second 16 picks CPU 1
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,0),
   (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
  -- CPU 1 calls: its first 16 picks CPU 0
   (1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,0),
   (1,0),(1,1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),
  -- both are at the link store; each takes the interrupt
   (2,0),(2,1),(2,0),(2,0),(2,0),(2,0),(2,0),
   (3,0),(3,1),(3,0),(3,1),(3,0),(3,0),(3,0)]

def runTrace (tr : List (Fin (2 + 2) × Nat)) (s : Sys (2 + 2)) : Sys (2 + 2) :=
  tr.foldl (fun s av => Model.step prog s av.1 av.2) s

/-- The discipline, decidably, for the two-CPU trace with nothing
masked. -/
def allowedB (s : Sys (2 + 2)) (a : Fin (2 + 2)) (v : Nat) : Bool :=
  if a.val < 2 then
    (s.cpu ⟨2 + a.val % 2, by omega⟩).pc == 0 && ((s.cpu a).pc != 1 || v == 0)
  else
    ((s.cpu a).pc != 1 || v == 1) && ((s.cpu a).pc != 52 || v == a.val - 2)

def checkTrace : List (Fin (2 + 2) × Nat) → Sys (2 + 2) → Bool
  | [], _ => true
  | (a, v) :: tr, s => allowedB s a v && checkTrace tr (Model.step prog s a v)

theorem allowedB_sound {s : Sys (2 + 2)} {a : Fin (2 + 2)} {v : Nat} (h : allowedB s a v = true) :
    Allowed (fun _ => False) s a v := by
  unfold allowedB at h
  by_cases ha : a.val < 2
  · simp only [ha, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    refine Or.inl ⟨⟨a.val, ha⟩, Fin.ext (by simp [thr]), ?_, fun h1 => ?_⟩
    · have e : stub (⟨a.val, ha⟩ : Fin 2) = ⟨2 + a.val % 2, by omega⟩ := Fin.ext (by simp [stub]; omega)
      rw [e]; exact h.1
    · rcases h.2 with h2 | h2
      · exact absurd h1 h2
      · exact h2
  · simp only [ha, ite_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    refine Or.inr ⟨⟨a.val - 2, by have := a.isLt; omega⟩, Fin.ext (by simp [stub]; omega),
      fun _ hf => hf, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h.1 with h2 | h2
      · exact absurd h1 h2
      · exact h2
    · rcases h.2 with h2 | h2
      · exact absurd h1 h2
      · exact h2

theorem ireach_trace : ∀ (tr : List (Fin (2 + 2) × Nat)) (s : Sys (2 + 2)),
    IReach (fun _ => False) s → checkTrace tr s = true → IReach (fun _ => False) (runTrace tr s)
  | [], _, h, _ => h
  | (a, v) :: tr, s, h, hc => by
    simp only [checkTrace, Bool.and_eq_true] at hc
    exact ireach_trace tr _ (.next a v h (allowedB_sound hc.1)) hc.2

def laxBad : Sys (2 + 2) := runTrace laxTrace (init (2 + 2))

/-- **With the window open, the cross-call deadlocks.** On two CPUs
the discipline with nothing masked reaches a dead state: each CPU's
stub spins on the link the other CPU's interrupted code has not
written, and (`dead_forever`) never will. -/
theorem lax_deadlock : ∃ s : Sys (2 + 2), IReach (fun _ => False) s ∧ Dead s := by
  refine ⟨laxBad, ireach_trace _ _ .init (by decide +kernel), ?_⟩
  have h0 : (laxBad.cpu (thr 0)).pc = 23 ∧ (laxBad.cpu (thr 1)).pc = 23 := by decide +kernel
  have h2 : (laxBad.cpu (stub 0)).pc = 56 ∧ (laxBad.cpu (stub 0)).l "nxt" = 1 ∧
      laxBad.g "next" ((laxBad.cpu (stub 0)).l "cur" * 4096 + (laxBad.cpu (stub 0)).l "m") = 1 := by
    decide +kernel
  have h3 : (laxBad.cpu (stub 1)).pc = 56 ∧ (laxBad.cpu (stub 1)).l "nxt" = 1 ∧
      laxBad.g "next" ((laxBad.cpu (stub 1)).l "cur" * 4096 + (laxBad.cpu (stub 1)).l "m") = 1 := by
    decide +kernel
  intro c
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · exact ⟨h0.1, h2.2.2, Or.inr (Or.inr ⟨Or.inl h2.1, h2.2.1⟩)⟩
  · exact ⟨h0.2, h3.2.2, Or.inr (Or.inr ⟨Or.inl h3.1, h3.2.1⟩)⟩

/-- info: 'Concurrency.XCall.spin_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_runnable
/-- info: 'Concurrency.XCall.lax_deadlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lax_deadlock
/-- info: 'Concurrency.XCall.dead_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dead_forever

end Concurrency.XCall
