-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_life_step

/-!
# threads/thread_life_thm.lean

The thread lifetime theorems, read off the invariant of
threads/thread_life_inv.lean (kept by every step:
threads/thread_life_step.lean) and the scheduler's invariant, which
threads/thread_life.lean's simulation brings from scheduler/loop.lean.
What they assume is the discipline `Allowed` (`DReach`); the module
docstring of threads/thread_life.lean says what that is in the
kernel and where each part of it is proved or trusted.

* `recycle_published`: at thread_free (pc 25) the zombie in hand has
  exited, its final switch-out is published (its state is BLOCKED),
  it is on no run queue, no CPU owns it (runs its context, has
  claimed it, or switched from it and not yet published), no wake of
  it is in flight, and this CPU is the only one at a thread_free.
* `recycle_unlisted`: it is on neither list, so no later pass frees
  it again. The lists are chains through `link`: the word, or for a
  thread between its push's exchange and its link's store the head
  its pusher holds (PLAN.md, X12d; until then the word alone).
* `zombie_states`: from its mark to its recycling an exited thread is
  RUNNING and owned (on its way out, or switched from and not yet
  published) or BLOCKED: never RUNNABLE, never WAKING. It is not
  claimed again and no wake of it is made.
* `exit_marks_running`: the thread thread_exit pushes is the thread
  running on the CPU.
* `wake_not_zombie`: the thread a wake's compare-and-swap is aimed at
  has not exited unrecycled. This is the discipline, as an invariant.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} {s : Sys n}

/-- The lifetime theorem. A record is recycled only after the
thread's final switch-out is published, when it is on no run queue,
owned by no CPU and in no wake, and by one CPU. -/
theorem recycle_published (hn : n ≤ NCPU) (h : DReach s) (k : Fin n)
    (hp : (s.cpu k).pc = 25) :
    isWorker ((s.cpu k).l "rz") ∧
    s.g "dead" ((s.cpu k).l "rz") = 1 ∧
    s.g "state" ((s.cpu k).l "rz") = BLOCKED ∧
    s.g "inq" ((s.cpu k).l "rz") = 0 ∧
    (∀ c, ¬ own s.g (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c, ¬ cr (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c, (s.cpu c).pc = 25 → c = k) := by
  have hL := L_reach hn h
  have hF := sched_reach hn h
  unfold L at hL
  have hk := hL.priv k
  have hd := hk.detDead
  have hs := hk.seenB
  simp [seenK, key, kpc, rpOf, readL, gR, readW, hp] at hd hs
  have hw := (hL.dead ((s.cpu k).l "rz") (by simpa [gR, readW] using hd)).1
  have hno : ∀ c, ¬ own s.g (s.cpu c) ((s.cpu k).l "rz") := fun c ho => by
    have := hF.ownS c _ hw ho
    rw [hs] at this; simp [RUNNING] at this
  have hnc : ∀ c, ¬ cr (s.cpu c) ((s.cpu k).l "rz") := fun c hc => by
    have := hF.crS c _ hc
    rw [hs] at this; simp [WAKING] at this
  refine ⟨hw, hd, by simpa [BLOCKED] using hs, ?_, hno, hnc, ?_⟩
  · apply Classical.byContradiction
    intro hq
    rcases hF.inqS _ hw hq with e | ⟨c, hc⟩
    · rw [hs] at e; simp [RUNNABLE] at e
    · rcases hc with (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨ht, hpc⟩
      · exact hnc c ⟨ht, Or.inr (by omega)⟩
      · refine hno c (Or.inr (Or.inl (Or.inl ⟨ht, ?_⟩)))
        rcases hpc with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
      · exact hno c (Or.inr (Or.inr
          ⟨by rw [← hF.pLoc c (by omega)]; exact ht, by omega, by omega, by omega⟩))
  · intro c hc
    exact hL.holdU c k (Or.inr (by simp [key, kpc, rpOf, hc]))
      (Or.inr (by simp [key, kpc, rpOf, hp]))

/-- The link of a thread on the zombie lists (PLAN.md, X12d): for a
thread whose pusher is at its link's store (pc 48), the head that
pusher exchanged out; for any other, the word `reap_next`. -/
def link (s : Sys n) (a b : Nat) : Prop :=
  (∃ c, (s.cpu c).pc = 48 ∧ (s.cpu c).l "xt" = a ∧ (s.cpu c).l "xold" = b) ∨
  ((∀ c, (s.cpu c).pc = 48 → (s.cpu c).l "xt" ≠ a) ∧ s.g "reap_next" a = b)

/-- It is the invariant's link. -/
theorem link_eq (s : Sys n) : nxK (gR s.g) (fun c => key (s.cpu c)) = link s := by
  have hk : ∀ c : Fin n, lkK (key (s.cpu c)) ↔ (s.cpu c).pc = 48 := by
    intro c
    simp only [lkK, key, kpc]
    unfold rpOf
    split <;> omega
  funext a b
  simp only [nxK, link, hk]
  simp [key, readL, gR, readW]

/-- The zombie at thread_free is on neither list: whatever list the
zombie head or `reaping` begins, through `link`, it is not on it. -/
theorem recycle_unlisted (hn : n ≤ NCPU) (h : DReach s) (k : Fin n)
    (hp : (s.cpu k).pc = 25) {Lx : List Nat}
    (hc : Chain (link s) (s.g "zombies" 0) Lx ∨ Chain (link s) (s.g "reaping" 0) Lx) :
    (s.cpu k).l "rz" ∉ Lx := by
  have hL := L_reach hn h
  have hF := sched_reach hn h
  unfold L at hL
  obtain ⟨Lz, Lp, Lq, hl⟩ := hL.lists
  have hdet := hl.det k (by simp [detK, key, kpc, rpOf, hp])
  have hrz : (key (s.cpu k)).l "rz" = (s.cpu k).l "rz" := by simp [key, readL]
  rw [hrz] at hdet
  have hf : ∀ a b b', link s a b → link s a b' → b = b' := by
    rw [← link_eq]
    exact nxK_fun fun c c' hc hc' e => Classical.byContradiction fun hne =>
      xt_inj hF hL c c' hne (by unfold lkK at hc; omega) (by unfold lkK at hc'; omega)
        (by simpa [key, readL] using e)
  have hcz := hl.cz
  have hcp := hl.cp
  rw [link_eq] at hcz hcp
  simp only [gR, readW, Bool.or_true, Bool.true_or, ite_true, beq_self_eq_true] at hcz hcp
  intro hm
  rcases hc with hc | hc
  · have := Chain.unique hf hcz hc
    exact hdet (by rw [this]; simp [hm])
  · have := Chain.unique hf hcp hc
    exact hdet (by rw [this]; simp [hm])

/-- An exited thread, until it is recycled, is RUNNING and owned by a
CPU, or BLOCKED. -/
theorem zombie_states (hn : n ≤ NCPU) (h : DReach s) (τ : Nat) (hd : s.g "dead" τ = 1) :
    isWorker τ ∧
    ((s.g "state" τ = RUNNING ∧ ∃ c, own s.g (s.cpu c) τ) ∨ s.g "state" τ = BLOCKED) := by
  have hL := L_reach hn h
  have hF := sched_reach hn h
  unfold L at hL
  obtain ⟨hw, hcase⟩ := hL.dead τ (by simpa [gR, readW] using hd)
  refine ⟨hw, ?_⟩
  rcases hcase with ⟨c, hc, hs⟩ | ⟨c, hc, hp, -⟩ | hst
  · have ho : own s.g (s.cpu c) τ := Or.inl (by
      rw [ar_ex (by simpa [key, kpc] using hc)]; simpa [key, readL] using hs)
    exact Or.inl ⟨hF.ownS c τ hw ho, c, ho⟩
  · have ho : own s.g (s.cpu c) τ := Or.inr (Or.inr (pub_sw (by simpa [key, kpc] using hc)
      (by simpa [key, gR, readW] using hp)))
    exact Or.inl ⟨hF.ownS c τ hw ho, c, ho⟩
  · exact Or.inr (by simpa [gR, readW, BLOCKED] using hst)

/-- thread_exit pushes the thread that is running: from the load of
`current` to the end of the push, `xt` is the thread whose context
this CPU runs. -/
theorem exit_marks_running (hn : n ≤ NCPU) (h : DReach s) (k : Fin n)
    (hp : 46 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 54) : (s.cpu k).l "xt" = ar (s.cpu k) := by
  have hL := L_reach hn h
  unfold L at hL
  have hrp : rpOf (s.cpu k).pc = (s.cpu k).pc := by unfold rpOf; split <;> omega
  have hx := (hL.priv k).xtSelf (by simp only [key, kpc, hrp]; omega)
  simp [key, readL] at hx
  rw [hx, ar_push (by omega)]

/-- No wake's compare-and-swap is aimed at an exited thread. -/
theorem wake_not_zombie (hn : n ≤ NCPU) (h : DReach s) (k : Fin n)
    (hp : phi (s.cpu k).pc = 25) : s.g "dead" ((s.cpu k).l "t") = 0 := by
  have hL := L_reach hn h
  unfold L at hL
  have := (hL.aim k).2 (by simp [key, kpc, a25B, hp])
  simpa [key, readL, gR, readW] using this

/-! No `sorry` beneath the theorems. -/

/-- info: 'Threads.Life.sched_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sched_inv
/-- info: 'Threads.Life.recycle_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_published
/-- info: 'Threads.Life.recycle_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unlisted
/-- info: 'Threads.Life.zombie_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zombie_states
/-- info: 'Threads.Life.exit_marks_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_marks_running
/-- info: 'Threads.Life.wake_not_zombie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_not_zombie

end Threads.Life
