-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Progress
import model.Sim

/-!
# model/Window.lean

A window of a program that only goes forward: from pc `a` to pc `b`,
every instruction is plain and each of its successors is after it and
at most `b + 1` (`fwdChk`, checked by `decide` on the program's
literal). A CPU in such a window leaves it, at `b + 1` or below, within
`b + 1 - a` of its own steps, whatever the other CPUs do: no step of
the window waits, since none goes back (`win_ranked`, `win_bounded`
by model/Progress.lean's `Ranked.bound`, the awaited CPU being the CPU
itself at every state). A run of the CPU alone that stays in the window
is shorter than it (`win_run`, the form of scheduler/
runqueue2_bound.lean's `section_bounded`).

This is how a masked stretch of straight-line code is bounded
(PLAN.md, X11b): the cross-call's push window (concurrency/
xcall2_masked.lean) and fpu_sync and thread_self in the deferred
save's program (arch/x86_64/hal/fpu_masked.lean).
-/

set_option warningAsError true

namespace Model

/-- From pc `a` to pc `b`, each instruction is plain and goes forward,
to at most `b + 1`. -/
def fwdChk (prog : List Instr) (a b : Nat) : Bool :=
  (List.range (b + 1 - a)).all fun i => match prog[a + i]? with
    | some ins => ins.plain && (ins.succs (a + i)).all (fun q => a + i < q && q ≤ b + 1)
    | none => false

variable {n : Nat} {prog : List Instr} {a b : Nat}

/-- CPU `k` is in the window. -/
def InWin (a b : Nat) (k : Fin n) (s : Sys n) : Prop := a ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ b

/-- **A step in the window goes forward**, to at most `b + 1`, for any
choice. -/
theorem fwd_step (h : fwdChk prog a b = true) (s : Sys n) (k : Fin n) (v : Nat)
    (hin : InWin a b k s) :
    (s.cpu k).pc < ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ b + 1 := by
  obtain ⟨h1, h2⟩ := hin
  have hi : (s.cpu k).pc - a ∈ List.range (b + 1 - a) := List.mem_range.2 (by omega)
  have hall := List.all_eq_true.1 h _ hi
  have e : a + ((s.cpu k).pc - a) = (s.cpu k).pc := by omega
  rw [e] at hall
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [hins] at hall; simp at hall
  · rw [hins] at hall
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hall
    have := hall.2 _ (step_pc_succs (v := v) hins hall.1)
    omega

/-- What the CPU has left of the window. -/
def winRank (b : Nat) (k : Fin n) (s : Sys n) : Nat := b + 1 - (s.cpu k).pc

/-- The window's ranking: what is left of it, which no other CPU's
step changes and each of the CPU's own lowers. -/
theorem win_ranked (h : fwdChk prog a b = true) (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (InWin a b k) (fun _ j => j = k) (fun s r => r = winRank b k s) where
  pos := by
    intro s r _ hP hm; subst hm; unfold winRank; have := hP.2; omega
  step := by
    intro s r j v _ hP hm _
    subst hm
    refine ⟨_, rfl, ?_⟩
    by_cases hj : j = k
    · subst hj
      have := fwd_step h s j v hP
      unfold winRank; exact ⟨by omega, fun _ => by omega⟩
    · unfold winRank
      rw [step_cpu_other prog s j k v (Ne.symm hj)]
      exact ⟨Nat.le_refl _, fun e => absurd e hj⟩

/-- **A CPU in the window leaves it within `b + 1 - a` of its own
steps**, on every schedule and whatever the other CPUs do. -/
theorem win_bounded (h : fwdChk prog a b = true) {s0 s : Sys n} (k : Fin n)
    (hr : Reach prog s0 s) (hin : InWin a b k s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InWin a b k) (fun _ j => j = k) s σ c) : c ≤ b + 1 - a := by
  have := (win_ranked h s0 k).bound hr rfl ha
  unfold winRank at this; have := hin.1; omega

/-- A run of `k` alone. -/
def runAlone (prog : List Instr) (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runAlone prog k (step prog s k v) vs

/-- The run stays in the window, its start included and its end not
(scheduler/runqueue2_bound.lean's `allIn`). -/
def allWin (prog : List Instr) (a b : Nat) (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => InWin a b k s ∧ allWin prog a b k (step prog s k v) vs

theorem win_run_rank (h : fwdChk prog a b = true) (k : Fin n) :
    ∀ (vs : List Nat) (s : Sys n), allWin prog a b k s vs →
      InWin a b k (runAlone prog k s vs) →
      vs.length + winRank b k (runAlone prog k s vs) ≤ winRank b k s
  | [], _, _, _ => by simp [runAlone]
  | v :: vs, s, ⟨hin, hrest⟩, hend => by
    have hd := fwd_step h s k v hin
    have := win_run_rank h k vs (step prog s k v) hrest hend
    simp only [runAlone, List.length_cons] at this ⊢
    unfold winRank at this ⊢
    omega

/-- **A run of the CPU alone that stays in the window, its end
included, is at most `b - a` steps long**: from the window's first
instruction to its last, as runqueue2_bound.lean's `section_bounded`
counts a lock section. -/
theorem win_run (h : fwdChk prog a b = true) (k : Fin n) (s : Sys n) (vs : List Nat)
    (hin : allWin prog a b k s vs) (hend : InWin a b k (runAlone prog k s vs)) :
    vs.length ≤ b - a := by
  have := win_run_rank h k vs s hin hend
  cases vs with
  | nil => simp
  | cons v vs =>
    have h0 := hin.1.1
    have h1 := hend.2
    unfold winRank at this; omega

end Model
