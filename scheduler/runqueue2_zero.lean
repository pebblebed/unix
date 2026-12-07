-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_lem
import model.Progress
import model.Sim
import model.Tactics
import model.TSORun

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

## Under x86-TSO

    requeue_zero_tso   of a TSO run from any state (instructions and
                       flushes of every CPU): each of the call's own
                       instructions left its store buffer as it was
                       or drained it; it appended no store

The pcs 3 to 32 hold no plain store (`clean_check`, of the program's
text), the lock's writes being read-modify-writes. What remains is
that a call returning 0 stays at those pcs under TSO too, and the SC
proof gives it: a TSO step moves the CPUs as an SC step does from the
same CPUs over some memory, the one a load reads through its buffer
or the drained one a read-modify-write acts on (`stepT_cpu`), and
`dirty_step` and `clean_step` hold of every memory. So, as in
concurrency/lend_scan.lean's `scan_bounds_tso`, the SC theorem is
carried to TSO; here not by the all-RMW reduction (the program has
plain stores) but CPU by CPU, with no invariant and no reachability.
Of memory under TSO nothing is stated: the call's read-modify-writes
drain what the caller buffered before it.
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

variable {n : Nat}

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

/-! ## Under x86-TSO -/

/-- A CPU's TSO step moves the CPUs as an SC step does from the same
CPUs and contexts over some memory: the memory a load reads through
its buffer, or the drained memory a read-modify-write acts on. -/
theorem stepT_cpu (prog : List Instr) (T : SysT n) (k : Fin n) (v : Nat) :
    ∃ g, (stepT prog T k v).cpu = (step prog { g := g, cpu := T.cpu, ctx := T.ctx } k v).cpu := by
  cases hins : prog[(T.cpu k).pc]? with
  | none => exact ⟨T.g, by simp [stepT, step, hins]⟩
  | some ins =>
    cases ins with
    | load x r =>
      exact ⟨fun name i => bufRead (T.buf k) T.g name i, by simp [stepT, step, hins, execT, execInstr]⟩
    | fetchAdd x r e =>
      exact ⟨bufDrain T.g (T.buf k), by simp [stepT, step, hins, execT, execInstr]⟩
    | cas x r a b =>
      exact ⟨bufDrain T.g (T.buf k), by simp [stepT, step, hins, execT, execInstr]⟩
    | xchg x r e =>
      exact ⟨bufDrain T.g (T.buf k), by simp [stepT, step, hins, execT, execInstr]⟩
    | _ => exact ⟨T.g, by simp [stepT, step, hins, execT, execInstr]⟩

/-- An instruction that is not a plain store appends nothing: the
CPU's buffer is as it was, or drained. -/
theorem stepT_buf (prog : List Instr) (T : SysT n) (k : Fin n) (v : Nat)
    (hst : ∀ ins, prog[(T.cpu k).pc]? = some ins → ins.isStore = false) :
    (stepT prog T k v).buf k = T.buf k ∨ (stepT prog T k v).buf k = [] := by
  cases hins : prog[(T.cpu k).pc]? with
  | none => simp [stepT, hins]
  | some ins =>
    have h := hst ins hins
    cases ins <;> simp_all [stepT, execT, Instr.isStore]

theorem flushT_cpu (T : SysT n) (i : Fin n) : (flushT T i).cpu = T.cpu := by
  unfold flushT; split <;> rfl

/-- The requeue's pcs before its second look hold no plain store. -/
def cleanCheck : Bool :=
  (List.range 30).all fun d => match prog[d + 3]? with
    | some ins => !ins.isStore
    | none => true

set_option maxRecDepth 100000 in
theorem clean_check : cleanCheck = true := by decide +kernel

theorem clean_noStore {pc : Nat} (h1 : 3 ≤ pc) (h2 : pc ≤ 32) (ins : Instr)
    (hins : prog[pc]? = some ins) : ins.isStore = false := by
  have := List.all_eq_true.1 clean_check (pc - 3) (List.mem_range.2 (by omega))
  rw [show pc - 3 + 3 = pc by omega, hins] at this
  simpa using this

/-- One event of a TSO run, seen from CPU `k`: its own instruction, or
nothing it can see in its pc and locals. -/
theorem ev_cpu (T : SysT n) (k : Fin n) (e : EvT n) :
    (∃ v, e = .exec k v) ∨ (stepEvM (stepT prog) flushT T e).cpu k = T.cpu k := by
  cases e with
  | exec i v =>
    by_cases hi : i = k
    · exact Or.inl ⟨v, by rw [hi]⟩
    · right
      obtain ⟨g, hg⟩ := stepT_cpu prog T i v
      simp only [stepEvM]
      rw [hg, step_cpu_other prog _ i k v (fun e => hi e.symm)]
  | flush i => right; simp only [stepEvM]; rw [flushT_cpu]

theorem runT_cons (T : SysT n) (e : EvT n) (ρ : TraceT n) :
    runT prog T (e :: ρ) = runT prog (stepEvM (stepT prog) flushT T e) ρ := rfl

@[simp] theorem runT_nil (T : SysT n) : runT prog T [] = T := rfl

/-- `dirty_run` under TSO. -/
theorem dirty_runT (k : Fin n) (ρ : TraceT n) : ∀ T : SysT n,
    33 ≤ (T.cpu k).pc → (T.cpu k).pc ≤ 61 →
    (∀ τ, τ <+: ρ → τ ≠ ρ → ((runT prog T τ).cpu k).pc ≤ 61) →
    Dirty ((runT prog T ρ).cpu k) := by
  induction ρ with
  | nil => intro T h1 h2 _; exact Or.inl ⟨h1, h2⟩
  | cons x ρ ih =>
    intro T h1 h2 hin
    rw [runT_cons]
    have hD : Dirty ((stepEvM (stepT prog) flushT T x).cpu k) := by
      rcases ev_cpu T k x with ⟨v, rfl⟩ | h
      · obtain ⟨g, hg⟩ := stepT_cpu prog T k v
        simp only [stepEvM]; rw [hg]
        exact dirty_step _ k v h1 h2
      · rw [h]; exact Or.inl ⟨h1, h2⟩
    by_cases hρ : ρ = []
    · subst hρ; exact hD
    have hle := hin [x] (by simp) (by simpa using hρ)
    rw [runT_cons, runT_nil] at hle
    refine ih _ ?_ hle fun τ hτ hne => ?_
    · rcases hD with hD | hD <;> omega
    · have := hin (x :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) (by simpa using hne)
      simpa [runT_cons] using this

/-- **A requeue that returns 0 buffered nothing, under x86-TSO.** CPU
`k` of any TSO state is at the requeue's first instruction, and at its
return, with 0, at the end of the TSO run `ρ` (instructions and
flushes of every CPU), not having returned before. Then each of its
own instructions in the run left its store buffer as it was or
drained it: the call appended no store. -/
theorem requeue_zero_tso (k : Fin n) (ρ : TraceT n) : ∀ T0 : SysT n,
    3 ≤ (T0.cpu k).pc → (T0.cpu k).pc ≤ 32 →
    (∀ τ, τ <+: ρ → τ ≠ ρ → ((runT prog T0 τ).cpu k).pc ≤ 61) →
    ((runT prog T0 ρ).cpu k).pc = 62 →
    ((runT prog T0 ρ).cpu k).l "rq" = 0 →
    ∀ τ v, τ ++ [.exec k v] <+: ρ →
      (runT prog T0 (τ ++ [.exec k v])).buf k = (runT prog T0 τ).buf k ∨
      (runT prog T0 (τ ++ [.exec k v])).buf k = [] := by
  induction ρ with
  | nil => intro T0 _ _ _ _ _ τ v hτ; simp at hτ
  | cons y ρ ih =>
    intro T0 h1 h2 hin hend hrq τ v hτ
    rw [runT_cons] at hend hrq
    cases τ with
    | nil =>
      have e : EvT.exec k v = y := by simpa using (List.cons_prefix_cons.1 hτ).1
      subst e
      simpa [runT_cons, stepEvM] using stepT_buf prog T0 k v (clean_noStore h1 h2)
    | cons z τ =>
      obtain ⟨e, hτ'⟩ := List.cons_prefix_cons.1 hτ
      subst e
      have hρ : ρ ≠ [] := by rintro rfl; simp at hτ'
      have hle := hin [z] (by simp) (by simpa using hρ)
      rw [runT_cons, runT_nil] at hle
      have hin' : ∀ σ, σ <+: ρ → σ ≠ ρ →
          ((runT prog (stepEvM (stepT prog) flushT T0 z) σ).cpu k).pc ≤ 61 := fun σ hσ hne => by
        have := hin (z :: σ) (List.cons_prefix_cons.2 ⟨rfl, hσ⟩) (by simpa using hne)
        simpa [runT_cons] using this
      have hpc : 3 ≤ ((stepEvM (stepT prog) flushT T0 z).cpu k).pc ∧
          ((stepEvM (stepT prog) flushT T0 z).cpu k).pc ≤ 33 := by
        rcases ev_cpu T0 k z with ⟨w, rfl⟩ | h
        · obtain ⟨g, hg⟩ := stepT_cpu prog T0 k w
          simp only [stepEvM] at hle ⊢; rw [hg] at hle ⊢
          rcases (clean_step { g := g, cpu := T0.cpu, ctx := T0.ctx } k w h1 h2).2 with h | h <;> omega
        · rw [h]; omega
      by_cases h33 : ((stepEvM (stepT prog) flushT T0 z).cpu k).pc = 33
      · rcases dirty_runT k ρ _ (by omega) (by omega) hin' with hD | hD <;> omega
      · simpa [runT_cons] using ih _ hpc.1 (by omega) hin' hend hrq τ v hτ'

/-- info: 'Scheduler.RunQueue2.requeue_zero_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requeue_zero_tso

end Scheduler.RunQueue2
