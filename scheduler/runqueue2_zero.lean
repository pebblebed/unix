-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_lem
import model.Progress
import model.Sim
import model.Tactics

/-!
# scheduler/runqueue2_zero.lean

A requeue that returns 0 has written nothing (scheduler/runqueue2.lean,
`sched_requeue`; PLAN.md, "Lending", (d)): of the run of one call, from
its first instruction to its return, on any interleaving with the
other CPUs.

    requeue_zero   the call's own steps wrote no word but its queue
                   lock's two (`lk_next`, `lk_owner`): no list word,
                   no thread's `qof`, `qlv` or state

So a caller that reads 0 may retry or leave the thread to its next
enqueue, and has nothing to undo. The lock's words are the ticket it
took and served, if its first look found the thread on a list.

## The proof

It is of the program's text and needs no invariant. The stores of the
list are at pcs 38 to 58, and a CPU that has reached pc 33 returns 1:
`Dirty`, kept by every step from 33 to 61 (`dirty_step`). A call
that returned 0 was therefore at pcs 3 to 32 until its return, and a
step there writes the lock's words or nothing (`clean_step`).

Sequential consistency. Under x86-TSO the same pcs are the only ones
that append to a store buffer, the lock's writes being
read-modify-writes, so the call buffered nothing either; that form is
not stated.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

/-- The CPU is past the requeue's second look and its level test: it
will move the thread, or has, and returns 1. -/
def Dirty (c : Cpu) : Prop := (33 ≤ c.pc ∧ c.pc ≤ 61) ∨ (c.pc = 62 ∧ c.l "rq" = 1)

/-- Closes a goal about one evaluated step: as it stands, or by the
branch taken. -/
macro "zclose" : tactic => `(tactic| first
  | done
  | (simp [Store.set_def, upd_apply]; done)
  | (simp_all [Store.set_def, upd_apply]; done)
  | (split <;> simp_all [Store.set_def, upd_apply]; done))

/-- From the first store's side of the level test the requeue goes
only to its return of 1. -/
theorem dirty_step (s : Sys n) (k : Fin n) (v : Nat)
    (h1 : 33 ≤ (s.cpu k).pc) (h2 : (s.cpu k).pc ≤ 61) :
    Dirty ((step prog s k v).cpu k) := by
  unfold Dirty
  pc_cases (s.cpu k).pc : 33 .. 62 with hp
  all_goals first
    | omega
    | (step_simp hp prog_eq; zclose)

/-- Before it, a step writes the lock's words or nothing, and goes to
a pc before it, to the first of the stores' side, or to the return. -/
theorem clean_step (s : Sys n) (k : Fin n) (v : Nat)
    (h1 : 3 ≤ (s.cpu k).pc) (h2 : (s.cpu k).pc ≤ 32) :
    (∀ name i, name ≠ "lk_next" → name ≠ "lk_owner" →
      (step prog s k v).g name i = s.g name i) ∧
    ((3 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 33) ∨
      ((step prog s k v).cpu k).pc = 62) := by
  pc_cases (s.cpu k).pc : 3 .. 33 with hp
  all_goals first
    | omega
    | (refine ⟨fun name i hn1 hn2 => ?_, ?_⟩ <;> step_simp hp prog_eq <;> zclose)

/-- Once past the test, a call that has not returned returns 1. -/
theorem dirty_run (k : Fin n) (σ : Trace n) : ∀ s : Sys n,
    33 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 61 →
    (∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s τ).cpu k).pc ≤ 61) →
    Dirty ((runTrace prog s σ).cpu k) := by
  induction σ with
  | nil => intro s h1 h2 _; exact Or.inl ⟨h1, h2⟩
  | cons x σ ih =>
    intro s h1 h2 hin
    rw [runTrace_cons]
    have hD : Dirty ((step prog s x.1 x.2).cpu k) := by
      by_cases hx : x.1 = k
      · subst hx; exact dirty_step s _ x.2 h1 h2
      · rw [step_cpu_other prog s x.1 k x.2 (fun e => hx e.symm)]; exact Or.inl ⟨h1, h2⟩
    by_cases hσ : σ = []
    · subst hσ; exact hD
    have hle := hin [x] (by simp) (by simpa using hσ)
    rw [runTrace_cons, runTrace_nil] at hle
    refine ih _ ?_ hle fun τ hτ hne => ?_
    · rcases hD with hD | hD <;> omega
    · have := hin (x :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) (by simpa using hne)
      simpa using this

/-- **A requeue that returns 0 wrote nothing.** CPU `k` is at the
requeue's first instruction in `s0` and at its return, with 0, at the
end of the run `σ`, not having returned before. Then each of its own
steps in the run left every word but its queue lock's two as it
was. -/
theorem requeue_zero (k : Fin n) (σ : Trace n) : ∀ s0 : Sys n,
    3 ≤ (s0.cpu k).pc → (s0.cpu k).pc ≤ 32 →
    (∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s0 τ).cpu k).pc ≤ 61) →
    ((runTrace prog s0 σ).cpu k).pc = 62 →
    ((runTrace prog s0 σ).cpu k).l "rq" = 0 →
    ∀ τ x, τ ++ [x] <+: σ → x.1 = k →
      ∀ name i, name ≠ "lk_next" → name ≠ "lk_owner" →
        (runTrace prog s0 (τ ++ [x])).g name i = (runTrace prog s0 τ).g name i := by
  induction σ with
  | nil => intro s0 _ _ _ _ _ τ x hτ; simp at hτ
  | cons y σ ih =>
    intro s0 h1 h2 hin hend hrq τ x hτ hx name i hn1 hn2
    rw [runTrace_cons] at hend hrq
    cases τ with
    | nil =>
      have e : x = y := by simpa using (List.cons_prefix_cons.1 hτ).1
      subst e; subst hx
      simpa using (clean_step s0 _ x.2 h1 h2).1 name i hn1 hn2
    | cons z τ =>
      obtain ⟨e, hτ'⟩ := List.cons_prefix_cons.1 hτ
      subst e
      have hσ : σ ≠ [] := by rintro rfl; simp at hτ'
      have hle := hin [z] (by simp) (by simpa using hσ)
      rw [runTrace_cons, runTrace_nil] at hle
      have hin' : ∀ ρ, ρ <+: σ → ρ ≠ σ →
          ((runTrace prog (step prog s0 z.1 z.2) ρ).cpu k).pc ≤ 61 := fun ρ hρ hne => by
        have := hin (z :: ρ) (List.cons_prefix_cons.2 ⟨rfl, hρ⟩) (by simpa using hne)
        simpa using this
      have hpc : 3 ≤ ((step prog s0 z.1 z.2).cpu k).pc ∧
          ((step prog s0 z.1 z.2).cpu k).pc ≤ 33 := by
        by_cases hz : z.1 = k
        · subst hz
          rcases (clean_step s0 _ z.2 h1 h2).2 with h | h <;> omega
        · rw [step_cpu_other prog s0 z.1 k z.2 (fun e => hz e.symm)]; omega
      by_cases h33 : ((step prog s0 z.1 z.2).cpu k).pc = 33
      · rcases dirty_run k σ _ (by omega) (by omega) hin' with hD | hD <;> omega
      · simpa using ih _ hpc.1 (by omega) hin' hend hrq τ x hτ' hx name i hn1 hn2

/-- info: 'Scheduler.RunQueue2.requeue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requeue_zero

end Scheduler.RunQueue2
