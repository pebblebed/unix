-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import scheduler.wakebatch

/-!
# scheduler/wakebatch_irq.lean

The batched wake list's twin of scheduler/wakelist_irq.lean (PLAN.md,
X12b): that module's statements and proofs over scheduler/
wakebatch.lean's program, whose drain is in batches, in
`Scheduler.WakeBatch`. The push's pcs are that module's; the drain is
18 to 36 here, its link reads at 25 and 27. What follows is that
module's account with the names and the pcs this program's; what the
drain does is scheduler/wakebatch.lean's to say.

The wake list under interrupts: why the drain's spin ends.

scheduler/wakebatch.lean proves the list safe with every agent free to
step at any time, and that a drainer spinning on a PENDING link has
one CPU at the link store (`pending_has_linker`). Whether the spin
ends depends on what an interrupt is: while a CPU runs a stub, the
code it interrupted does not move, and a pusher interrupted between
its exchange and its link store is such code. This module adds that,
after concurrency/xcall_irq.lean, as a discipline on the schedules of
the same program over `n + n` agents: agent `c < n` is CPU `c`'s
thread level and agent `n + c` its interrupt level.

* The interrupt level starts a stub (leaves pc 0) only while the
  thread level is at a pc outside `M`, the masked pcs; it chooses
  the wake (op 1) and nothing else, and is idle again at pc 0.
* The thread level steps only while its interrupt level is idle, and
  may block, wake or drain.

`IReach M` is reachability under the discipline. With `M = masked`,
the drain (pcs 18 to 36):

* `stub_never_drains`: an interrupt-level agent is never in the
  block or the drain, so never at a link read (whatever `M` is).
* `IReach.unmasked`: while a stub is active its thread level is
  outside `M`; so a drainer's own stub is idle.
* `stub_ranked`: a started stub returns to pc 0 within
  `STUB_WAKE_MAX` (14) of its own steps, none a link read: the
  wake path has no loop, and `wakeRank` falls at every step.
* `spin_awaits`: a drainer whose thread's link reads PENDING has a
  linker whose step clears it, and the linker is allowed to step
  now, or is a thread level under a stub that is allowed to step
  and at most `STUB_WAKE_MAX` steps from done. So no drain waits on
  a stub, nor on code a stub holds for more than a bounded run.

The reason is not the push's window, which stays unmasked (the
wakelist's push is three instructions with no `intr_disable`): it is
that the one code that waits on a link, the drain, never runs in a
stub, and a stub waits on nothing.

What is read, not proved: that `schedule`, the drain's only caller,
runs with interrupts masked (scheduler/sched.c, scheduler/loop.lean;
every entry masks first, and `sched_irq_exit` runs in interrupt
context), as `masked` says; that a stub does only the four things
the root INVARIANTS.md lists, of which a wake is the one that touches
the list, as the discipline's op 1 says; and that `sched_irq_exit`
enters `schedule` only with preemption on, while a thread-level push
runs with it off (`sched_wake`, `thread_create_on`), so the
scheduler entered on an interrupt's way out is the thread level's
own step, never a drain under a push. A stub that ends lets the code
under it move only if no further interrupt is taken first; a bound on
the whole wait needs the interrupts' arrival, which is outside the
model, as in xcall_irq.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.WakeBatch
open Model

/-! ## The discipline -/

variable {n : Nat}

/-- CPU `c`'s thread level and interrupt level. -/
def thr (c : Fin n) : Fin (n + n) := ⟨c.val, by omega⟩
def stub (c : Fin n) : Fin (n + n) := ⟨n + c.val, by omega⟩

/-- Whether agent `a` may take a step with choice `v`. A thread-level
agent: its interrupt level is idle; it may block, wake or drain. An
interrupt-level agent: it starts only while its thread level is
unmasked, and what it does is a wake. -/
def Allowed (M : Nat → Prop) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) : Prop :=
  (∃ c : Fin n, a = thr c ∧ (s.cpu (stub c)).pc = 0) ∨
  (∃ c : Fin n, a = stub c ∧ ((s.cpu a).pc = 0 → ¬ M (s.cpu (thr c)).pc) ∧
    ((s.cpu a).pc = 1 → v = 1))

inductive IReach (M : Nat → Prop) : {n : Nat} → Sys (n + n) → Prop
  | init {n : Nat} : IReach M (init (n + n))
  | next {n : Nat} {s : Sys (n + n)} (a : Fin (n + n)) (v : Nat) :
      IReach M s → Allowed M s a v → IReach M (Model.step prog s a v)

/-- A disciplined run is a run: wakebatch.lean's theorems hold of it. -/
theorem IReach.reach {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) :
    Reach prog (Model.init (n + n)) s := by
  induction h with
  | init => exact .refl
  | next a v _ _ ih => exact .next a v ih

/-- The drain, which runs only inside `schedule`, with interrupts
masked: from the head's exchange to the loop's back edge. -/
def masked (pc : Nat) : Prop := 18 ≤ pc ∧ pc ≤ 36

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
    rcases hal with ⟨c', ha, hidle⟩ | ⟨c', ha, hstart, _⟩
    · -- a thread level moved: its stub is idle; another's is unchanged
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

/-! ## The interrupt level only wakes -/

/-- Where an interrupt-level agent can be: idle, on its way into the
wake, in it, or on the way out. Never in the block or the drain. -/
def StubAt (c : Cpu) : Prop :=
  c.pc = 0 ∨ c.pc = 1 ∨ ((c.pc = 2 ∨ c.pc = 7) ∧ c.l "op" = 1) ∨
    (8 ≤ c.pc ∧ c.pc ≤ 17) ∨ c.pc = 37

/-- The stub's steps left to pc 0 along the wake path, which has no
loop: 1, 2, 7, 8 to 12, then 13 to 16 (the push) or not, 17, 37, 0. -/
def wakeRank : Nat → Nat
  | 1 => 14 | 2 => 13 | 7 => 12 | 8 => 11 | 9 => 10 | 10 => 9 | 11 => 8
  | 12 => 7 | 13 => 6 | 14 => 5 | 15 => 4 | 16 => 3 | 17 => 2 | 37 => 1
  | _ => 0

/-- The most steps a stub takes, once started, to be idle again. -/
def STUB_WAKE_MAX : Nat := 14

/-- An instruction that reads a link word. -/
def readsLink : Instr → Bool
  | .load _ r => r.name == "next"
  | _ => false

/-- Only the drain's two loads read a link. -/
theorem link_reads : ∀ p, p < prog.length →
    ((prog[p]?).any readsLink = true ↔ (p = 25 ∨ p = 27)) := by
  decide +kernel

theorem stubAt_facts : ∀ p, p < 38 → (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 7 ∨ (8 ≤ p ∧ p ≤ 17) ∨ p = 37) →
    wakeRank p ≤ STUB_WAKE_MAX ∧ (wakeRank p = 0 ↔ p = 0) ∧
    (prog[p]?).any readsLink = false := by
  decide +kernel

theorem StubAt.pcs {c : Cpu} (h : StubAt c) :
    c.pc = 0 ∨ c.pc = 1 ∨ c.pc = 2 ∨ c.pc = 7 ∨ (8 ≤ c.pc ∧ c.pc ≤ 17) ∨ c.pc = 37 := by
  unfold StubAt at h; omega

/-- One step of an interrupt-level agent keeps it where `StubAt` says,
and, if it had started, lowers its rank. -/
theorem stubAt_step {s : Sys (n + n)} (c : Fin n) (v : Nat) (h : StubAt (s.cpu (stub c)))
    (hv : (s.cpu (stub c)).pc = 1 → v = 1) :
    StubAt ((Model.step prog s (stub c) v).cpu (stub c)) ∧
    ((s.cpu (stub c)).pc ≠ 0 →
      wakeRank ((Model.step prog s (stub c) v).cpu (stub c)).pc < wakeRank (s.cpu (stub c)).pc) := by
  rcases h with hp | hp | ⟨hp | hp, hop⟩ | ⟨h1, h2⟩ | hp
  · step_simp hp; simp [StubAt, upd_apply]
  · have := hv hp; subst this
    step_simp hp; simp [StubAt, upd_apply, wakeRank]
  · step_simp hp; simp [StubAt, upd_apply, wakeRank, hop]
  · step_simp hp; simp [StubAt, upd_apply, wakeRank, hop]
  · pc_cases (s.cpu (stub c)).pc : 8 .. 18 with hp
    · omega
    all_goals first
      | omega
      | (step_simp hp; simp [StubAt, upd_apply, wakeRank]; done)
      | (step_simp hp; split <;> simp [StubAt, upd_apply, wakeRank])
  · step_simp hp; simp [StubAt, upd_apply, wakeRank]

theorem IReach.stubAt {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n) :
    StubAt (s.cpu (stub c)) := by
  induction h with
  | init => exact Or.inl rfl
  | @next s a v _ hal ih =>
    rcases hal with ⟨c', ha, _⟩ | ⟨c', ha, _, hv⟩
    · subst ha; rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)]; exact ih
    · subst ha
      by_cases hcc : c = c'
      · subst hcc; exact (stubAt_step c v ih hv).1
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))]; exact ih

/-- **A stub never drains.** Under the discipline, whatever is masked,
an interrupt-level agent is idle, choosing, on the wake path or on its
way back to pc 0: never at 3 to 6 (the block) or 18 to 36 (the
drain), so never at a link read. -/
theorem stub_never_drains {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n) :
    let p := (s.cpu (stub c)).pc
    (p = 0 ∨ p = 1 ∨ p = 2 ∨ (7 ≤ p ∧ p ≤ 17) ∨ p = 37) ∧ ¬ (18 ≤ p ∧ p ≤ 36) := by
  have := (h.stubAt c).pcs
  simp only; omega

/-- **A started stub is back at pc 0 within `STUB_WAKE_MAX` of its own
steps, reading no link.** Its rank is at most `STUB_WAKE_MAX`, is 0
only at pc 0, and every step it is allowed lowers it; the instruction
it is at is not a link read; and its step leaves its thread level as
it was. -/
theorem stub_ranked {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (c : Fin n) (v : Nat)
    (hal : Allowed M s (stub c) v) :
    wakeRank (s.cpu (stub c)).pc ≤ STUB_WAKE_MAX ∧
    (wakeRank (s.cpu (stub c)).pc = 0 ↔ (s.cpu (stub c)).pc = 0) ∧
    (prog[(s.cpu (stub c)).pc]?).any readsLink = false ∧
    ((s.cpu (stub c)).pc ≠ 0 →
      wakeRank ((Model.step prog s (stub c) v).cpu (stub c)).pc < wakeRank (s.cpu (stub c)).pc) ∧
    (Model.step prog s (stub c) v).cpu (thr c) = s.cpu (thr c) := by
  have hst := h.stubAt c
  have hv : (s.cpu (stub c)).pc = 1 → v = 1 := by
    rcases hal with ⟨c', ha, _⟩ | ⟨c', ha, _, hv⟩
    · exact absurd ha.symm (thr_ne_stub c' c)
    · exact hv
  obtain ⟨h1, h2, h3⟩ := stubAt_facts _ (by have := hst.pcs; omega) hst.pcs
  exact ⟨h1, h2, h3, (stubAt_step c v hst hv).2, step_other _ _ _ _ (thr_ne_stub c c)⟩

/-! ## The drain's spin waits on a CPU that can move -/

/-- **No drain waits on a stub, nor on code a stub holds for long.**
Under the discipline with the drain masked, a drainer whose thread's
link reads PENDING has a linker (an agent at pc 15, wakebatch.lean's
`pending_has_linker`) whose step makes the link no longer PENDING,
and either the linker is allowed to step now, or it is a thread
level whose stub is active, allowed to step, on the wake path and at
most `STUB_WAKE_MAX` of its own steps from pc 0 (`stub_ranked`). -/
theorem spin_awaits {s : Sys (n + n)} (h : IReach masked s) (d : Fin (n + n))
    (hq : 25 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 28)
    (hpend : s.g "next" ((s.cpu d).l "cur") = PENDING) :
    ∃ i : Fin (n + n), linking (s.cpu i) ((s.cpu d).l "cur") ∧
      (∀ v, (Model.step prog s i v).g "next" ((s.cpu d).l "cur") ≠ PENDING) ∧
      ((∀ v, Allowed masked s i v) ∨
       ∃ c : Fin n, i = thr c ∧ (s.cpu (stub c)).pc ≠ 0 ∧ Allowed masked s (stub c) 1 ∧
         StubAt (s.cpu (stub c)) ∧ 0 < wakeRank (s.cpu (stub c)).pc ∧
         wakeRank (s.cpu (stub c)).pc ≤ STUB_WAKE_MAX) := by
  have hi := inv_reach h.reach
  obtain ⟨L, hL⟩ := hi.lists
  have hd := hi.cpus d
  have hcur : (s.cpu d).l "cur" ≠ 0 := hd.2.2.1 ⟨hq.1, by omega⟩
  have hc : Chain (Succ s) ((s.cpu d).l "cur") (L.LD d) := by
    have := hL.chD d
    have hr : droot (s.cpu d) = (s.cpu d).l "cur" := by
      unfold droot; split
      · omega
      · split
        · rfl
        · omega
    rwa [hr] at this
  obtain ⟨i, ⟨ht, hp⟩, _⟩ := pending_has_linker h.reach hc _ (hc.head_mem hcur) hpend
  have hprev : (s.cpu i).l "prev" ≤ NTHREADS := ((hi.cpus i).2.2.2.2.2.2 hp).2
  refine ⟨i, ⟨ht, hp⟩, fun v => ?_, ?_⟩
  · step_simp hp prog_eq with [nextOf]
    simp only [Store.set_def, ht, upd_apply]
    simp [NTHREADS, PENDING] at hprev ⊢; omega
  · by_cases hlt : i.val < n
    · have e : thr (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext (by simp [thr])
      by_cases hs : (s.cpu (stub ⟨i.val, hlt⟩)).pc = 0
      · exact Or.inl fun _ => Or.inl ⟨⟨i.val, hlt⟩, e.symm, hs⟩
      · refine Or.inr ⟨⟨i.val, hlt⟩, e.symm, hs,
          Or.inr ⟨⟨i.val, hlt⟩, rfl, fun h0 => absurd h0 hs, fun _ => rfl⟩, h.stubAt _, ?_⟩
        obtain ⟨h1, h2, _⟩ := stubAt_facts _ (by have := (h.stubAt ⟨i.val, hlt⟩).pcs; omega) (h.stubAt ⟨i.val, hlt⟩).pcs
        exact ⟨Nat.pos_of_ne_zero fun h0 => hs (h2.1 h0), h1⟩
    · have e : stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (by simp [stub]; omega)
      refine Or.inl fun _ => Or.inr ⟨⟨i.val - n, by have := i.isLt; omega⟩, e.symm,
        fun h0 => ?_, fun h1 => ?_⟩
      · rw [hp] at h0; omega
      · rw [hp] at h1; omega

/-- info: 'Scheduler.WakeBatch.stub_never_drains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stub_never_drains
/-- info: 'Scheduler.WakeBatch.stub_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stub_ranked
/-- info: 'Scheduler.WakeBatch.IReach.unmasked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IReach.unmasked
/-- info: 'Scheduler.WakeBatch.spin_awaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_awaits

end Scheduler.WakeBatch
