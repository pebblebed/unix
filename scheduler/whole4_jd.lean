-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jc
import scheduler.whole4_lm

/-!
# scheduler/whole4_jd.lean

WHAT ONE STEP OF THE LOOP DOES TO A STATE WORD AND TO A HAND
(Linear PEB-1178): the lemmas scheduler/whole4_je.lean's induction
reads a step of scheduler/whole4.lean's program with. They are of
ONE STEP of one CPU from ANY state (but for `SavedAt`, where a
switch lands); none is of the reachable states, and nothing here
is a statement about the kernel.

    state_same   off its seven pcs (whole4_li.lean's `statePcs`)
                 a step leaves every state word
    state_step   a step leaves a thread's state word, or it is one
                 of the seven, writing the thread in the named
                 local: 3 (`self`, RUNNING), 25 (`t`, over BLOCKED
                 only), 72, 132, 269 (`et`), 180 (`next`, over
                 RUNNABLE only, RUNNING), 274 (`p`)
    state_cas25  the wake's compare-and-swap that finds BLOCKED
                 stores WAKING
    wake_back    a wake's hand after a step of its CPU was that
                 hand before; or the step is the compare-and-swap
                 at 25 that won; or it is the drain's test at 91
                 of a link that is written
    enq_back     an enqueue's hand after a step of its CPU was
                 that hand before, at the same site and not at its
                 store of RUNNABLE; or the step is the choice of
                 the thread (34, 94, 231)
    drain_fwd    a drain at a thread stays at it up to its store
                 of RUNNABLE

The three tables (`back_tbl`, `fwd_tbl`, and whole4_lh.lean's
`loop_state`) are decided over the program's 284 instructions;
eight pcs are left to `back_ex`, which computes the step there.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-! ## What a step of the loop does to the state word -/

/-- Off its seven pcs the loop leaves the state word. -/
theorem state_same (s : Sys n) (k : Fin n) (v τ : Nat) (hp : (s.cpu k).pc ∉ statePcs) :
    (step prog s k v).g "state" τ = s.g "state" τ := by
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨i, hi, chk⟩ := allPcs_get loop_state bound (by simpa using hp)
    exact step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk) τ
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]

/-- The wake's compare-and-swap that finds BLOCKED stores WAKING. -/
theorem state_cas25 (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25)
    (h0 : s.g "state" ((s.cpu k).l "t") = 0) :
    (step prog s k v).g "state" ((s.cpu k).l "t") = 3 := by
  have hi : prog[(s.cpu k).pc]? =
      some (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3)) := by
    rw [hp, prog_eq]; rfl
  rw [step_plain hi rfl]
  simp [execInstr, Ref.eval, Expr.eval, Store.set_def, h0]

/-- A step of the loop leaves a thread's state word, or is one of
the seven that write it, and then: -/
theorem state_step (s : Sys n) (k : Fin n) (v τ : Nat) :
    (step prog s k v).g "state" τ = s.g "state" τ ∨
    ((s.cpu k).pc = 3 ∧ τ = (s.cpu k).l "self" ∧ (step prog s k v).g "state" τ = 1) ∨
    ((s.cpu k).pc = 25 ∧ τ = (s.cpu k).l "t" ∧ s.g "state" τ = 0) ∨
    (((s.cpu k).pc = 72 ∨ (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 269) ∧ τ = (s.cpu k).l "et") ∨
    ((s.cpu k).pc = 180 ∧ τ = (s.cpu k).l "next" ∧ s.g "state" τ = 2 ∧
      (step prog s k v).g "state" τ = 1) ∨
    ((s.cpu k).pc = 274 ∧ τ = (s.cpu k).l "p") := by
  by_cases hm : (s.cpu k).pc ∈ statePcs
  · simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hp | hp | hp | hp | hp | hp | hp
    · have hi : prog[(s.cpu k).pc]? =
          some (.store { name := "state", idx := some (.var "self") } (.lit 1)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "self"
      · refine Or.inr (Or.inl ⟨hp, e, ?_⟩)
        rw [step_plain hi rfl]
        simp [execInstr, Ref.eval, Expr.eval, Store.set_def, e]
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "t"
      · by_cases h0 : s.g "state" τ = 0
        · exact Or.inr (Or.inr (Or.inl ⟨hp, e, h0⟩))
        · left
          rw [step_plain hi rfl]
          rw [e] at h0
          simp [execInstr, Ref.eval, Expr.eval, h0, e]
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "et"
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hp, e⟩)))
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "et"
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl hp), e⟩)))
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.cas "old" { name := "state", idx := some (.var "next") } (.lit 2) (.lit 1)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "next"
      · by_cases h2 : s.g "state" τ = 2
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, e, h2, ?_⟩))))
          rw [step_plain hi rfl]
          rw [e] at h2
          simp [execInstr, Ref.eval, Expr.eval, Store.set_def, h2, e]
        · left
          rw [step_plain hi rfl]
          rw [e] at h2
          simp [execInstr, Ref.eval, Expr.eval, h2, e]
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "et"
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr hp), e⟩)))
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
    · have hi : prog[(s.cpu k).pc]? =
          some (.store { name := "state", idx := some (.var "p") } (.sym "THREAD_BLOCKED" 0)) := by
        rw [hp, prog_eq]; rfl
      by_cases e : τ = (s.cpu k).l "p"
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, e⟩))))
      · exact Or.inl (step_g_frame prog s k v hi (fun r hr' he => by cases hr'; exact e he.2))
  · exact Or.inl (state_same s k v τ hm)

/-! ## Where a hand was, one step of its CPU before -/

def hWT (p : Nat) : Bool := (26 ≤ p && p ≤ 39) || (76 ≤ p && p ≤ 78)
def hEA (p : Nat) : Bool := 35 ≤ p && p ≤ 72
def hEB (p : Nat) : Bool := 95 ≤ p && p ≤ 132
def hEC (p : Nat) : Bool := 232 ≤ p && p ≤ 269

/-- The instruction enters no hand's range from outside it, leaves
the range's local, does not land on the two pcs a hand is taken at
(26, 94), and is not an enqueue's store of RUNNABLE if it stays in
that enqueue. -/
private def backChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (!hWT q || (hWT p && i.def? != some "t")) &&
    (!hEA q || (hEA p && i.def? != some "et" && p != 72)) &&
    (!hEB q || (hEB p && i.def? != some "et" && p != 132)) &&
    (!hEC q || (hEC p && i.def? != some "et" && p != 269)) &&
    q != 26 && q != 94 && (!(95 ≤ q && q ≤ 99) || (95 ≤ p && p ≤ 99)))

private theorem back_tbl :
    allPcs prog 284 (fun p => p == 25 || p == 26 || p == 28 || p == 34 || p == 91 || p == 94 ||
      p == 216 || p == 231) backChk = true := by
  decide +kernel

/-- The drain's steps up to its store of RUNNABLE stay in the drain
and leave `wc`. -/
private def fwdChk (p : Nat) (i : Instr) : Bool :=
  i.plain && i.def? != some "wc" && (i.succs p).all (fun q => 94 ≤ q && q ≤ 132)

private theorem fwd_tbl :
    allPcs prog 132 (fun p => p < 94) fwdChk = true := by
  decide +kernel

/-- A step of CPU `k` at a pc the table covers. -/
private theorem back_gen {s : Sys n} (k : Fin n) (v : Nat) (bound : (s.cpu k).pc < 284)
    (hex : ¬ ((s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 34 ∨
      (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 216 ∨ (s.cpu k).pc = 231)) :
    (hWT ((step prog s k v).cpu k).pc = true →
      hWT (s.cpu k).pc = true ∧ ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t") ∧
    (hEA ((step prog s k v).cpu k).pc = true → hEA (s.cpu k).pc = true ∧ (s.cpu k).pc ≠ 72 ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "et") ∧
    (hEB ((step prog s k v).cpu k).pc = true → hEB (s.cpu k).pc = true ∧ (s.cpu k).pc ≠ 132 ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "et") ∧
    (hEC ((step prog s k v).cpu k).pc = true → hEC (s.cpu k).pc = true ∧ (s.cpu k).pc ≠ 269 ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "et") ∧
    ((step prog s k v).cpu k).pc ≠ 26 ∧ ((step prog s k v).cpu k).pc ≠ 94 ∧
    (95 ≤ ((step prog s k v).cpu k).pc → ((step prog s k v).cpu k).pc ≤ 99 →
      95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 99) := by
  obtain ⟨i, hi, chk⟩ := allPcs_get back_tbl bound (by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
  simp only [backChk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at chk
  obtain ⟨pl, hall⟩ := chk
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hall _ (step_pc_succs (v := v) hi pl)
  have hl : ∀ y, i.def? ≠ some y →
      ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
    step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, c5, c6, fun a b => ?_⟩
  · rcases c1 with f | ⟨f, d⟩
    · rw [hr] at f; cases f
    · exact ⟨f, hl _ d⟩
  · rcases c2 with f | ⟨⟨f, d⟩, e⟩
    · rw [hr] at f; cases f
    · exact ⟨f, e, hl _ d⟩
  · rcases c3 with f | ⟨⟨f, d⟩, e⟩
    · rw [hr] at f; cases f
    · exact ⟨f, e, hl _ d⟩
  · rcases c4 with f | ⟨⟨f, d⟩, e⟩
    · rw [hr] at f; cases f
    · exact ⟨f, e, hl _ d⟩
  · rcases c7 with f | f
    · omega
    · exact f

/-- The eight pcs the table leaves out: what the step does there. -/
private theorem back_ex {s : Sys n} (hs : SavedAt s) (k : Fin n) (v : Nat) :
    ((s.cpu k).pc = 25 → ((step prog s k v).cpu k).pc = 26 ∧
      ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" ∧
      ((step prog s k v).cpu k).l "old" = s.g "state" ((s.cpu k).l "t")) ∧
    ((s.cpu k).pc = 26 → ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" ∧
      ((((step prog s k v).cpu k).pc = 27 ∧ (s.cpu k).l "old" = 0) ∨
        ((step prog s k v).cpu k).pc = 81)) ∧
    ((s.cpu k).pc = 28 → ((step prog s k v).cpu k).pc = 29 ∧
      ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t") ∧
    ((s.cpu k).pc = 34 → ((step prog s k v).cpu k).pc = 35 ∧
      ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "t") ∧
    ((s.cpu k).pc = 91 → ((step prog s k v).cpu k).l "wc" = (s.cpu k).l "wc" ∧
      (((step prog s k v).cpu k).pc = 92 ∨ ((step prog s k v).cpu k).pc = 94)) ∧
    ((s.cpu k).pc = 94 → ((step prog s k v).cpu k).pc = 95 ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "wc") ∧
    ((s.cpu k).pc = 216 → ((step prog s k v).cpu k).pc = 0 ∨
      ((step prog s k v).cpu k).pc = ENTRY) ∧
    ((s.cpu k).pc = 231 → ((step prog s k v).cpu k).pc = 232 ∧
      ((step prog s k v).cpu k).l "et" = (s.cpu k).l "p") := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_,
    fun hp => ?_, fun hp => ?_⟩
  · have hi : prog[(s.cpu k).pc]? =
        some (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3)) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    simp [execInstr, Expr.eval, Ref.eval, hp]
  · have hi : prog[(s.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 81) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    by_cases e : (s.cpu k).l "old" = 0 <;> simp [execInstr, Cond.eval, Expr.eval, e, hp]
  · have hc : (step prog s k v).cpu k = walkC (s.cpu k) 29 (s.cpu k).l := by
      simp [step, hp, entry_is.2, walkC]
    rw [hc]; simp [walkC]
  · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "t")) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    simp [execInstr, Expr.eval, hp]
  · have hi : prog[(s.cpu k).pc]? =
        some (.br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 94) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    by_cases e : (s.cpu k).l "wn" = 65 <;> simp [execInstr, Cond.eval, Expr.eval, e, hp]
  · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "wc")) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    simp [execInstr, Expr.eval, hp]
  · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
      rw [hp]; exact entry_is.1
    have := savedAt_step hs k v ((s.cpu k).l "next")
    simpa [step, hsw, Expr.eval] using this
  · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "p")) := by
      rw [hp, prog_eq]; rfl
    rw [step_cpu (v := v) hi rfl]
    simp [execInstr, Expr.eval, hp]


set_option maxHeartbeats 1600000 in
/-- A wake's hand after a step of its CPU was that hand before; or
the step is the compare-and-swap that won; or it is the drain's
test of a link that is written. -/
theorem wake_back {s : Sys n} (hs : SavedAt s) (k : Fin n) (v τ : Nat)
    (h : wakeHand ((step prog s k v).cpu k) τ) :
    wakeHand (s.cpu k) τ ∨
    ((s.cpu k).pc = 25 ∧ (s.cpu k).l "t" = τ ∧ s.g "state" τ = 0) ∨
    ((s.cpu k).pc = 91 ∧ (s.cpu k).l "wc" = τ) := by
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨x25, x26, x28, x34, x91, x94, x216, x231⟩ := back_ex hs k v
    unfold wakeHand at h ⊢
    by_cases hex : (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 28 ∨
        (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 216 ∨
        (s.cpu k).pc = 231
    · rcases hex with hp | hp | hp | hp | hp | hp | hp | hp
      · obtain ⟨e1, e2, e3⟩ := x25 hp
        rw [e1, e2, e3] at h
        rcases h with ⟨_, _, a, b⟩ | a | a | a
        · exact Or.inr (Or.inl ⟨hp, a, a ▸ b rfl⟩)
        all_goals omega
      · obtain ⟨e1, e2⟩ := x26 hp
        rw [e1] at h
        rcases e2 with ⟨e2, e3⟩ | e2 <;> rw [e2] at h
        · rcases h with ⟨_, _, a, _⟩ | a | a | a
          · exact Or.inl (Or.inl ⟨by omega, by omega, a, fun _ => e3⟩)
          all_goals omega
        · omega
      · obtain ⟨e1, e2⟩ := x28 hp
        rw [e1, e2] at h
        rcases h with ⟨_, _, a, _⟩ | a | a | a
        · exact Or.inl (Or.inl ⟨by omega, by omega, a, fun _ => by omega⟩)
        all_goals omega
      · obtain ⟨e1, e2, _⟩ := x34 hp
        rw [e1, e2] at h
        rcases h with ⟨_, _, a, _⟩ | a | a | a
        · exact Or.inl (Or.inl ⟨by omega, by omega, a, fun _ => by omega⟩)
        all_goals omega
      · obtain ⟨e1, e2⟩ := x91 hp
        rw [e1] at h
        rcases e2 with e2 | e2 <;> rw [e2] at h
        · omega
        · rcases h with a | a | a | a
          · omega
          · omega
          · exact Or.inr (Or.inr ⟨hp, a.2⟩)
          · omega
      · obtain ⟨e1, e2⟩ := x94 hp
        rw [e1, e2] at h
        rcases h with a | a | a | a
        · omega
        · omega
        · omega
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hp, a.2.2⟩)))
      · rcases x216 hp with e | e
        · rw [e] at h; omega
        · rw [e] at h; simp only [ENTRY] at h; omega
      · rw [(x231 hp).1] at h; omega
    · obtain ⟨g1, _, g3, _, g5, g6, g7⟩ := back_gen k v bound hex
      simp only [hWT, hEB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at g1 g3
      rcases h with ⟨a, b, c, _⟩ | ⟨a, b, c⟩ | a | ⟨a, b, c⟩
      · obtain ⟨r, e⟩ := g1 (Or.inl ⟨a, b⟩)
        rw [e] at c
        rcases r with r | r
        · exact Or.inl (Or.inl ⟨r.1, r.2, c, fun h26 => absurd (Or.inr (Or.inl h26)) hex⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨r.1, r.2, c⟩))
      · obtain ⟨r, e⟩ := g1 (Or.inr ⟨a, b⟩)
        rw [e] at c
        rcases r with r | r
        · exact Or.inl (Or.inl ⟨r.1, r.2, c, fun h26 => absurd (Or.inr (Or.inl h26)) hex⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨r.1, r.2, c⟩))
      · exact absurd a.1 g6
      · obtain ⟨_, _, e⟩ := g3 ⟨by omega, by omega⟩
        rw [e] at c
        obtain ⟨r1, r2⟩ := g7 a b
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨r1, r2, c⟩)))
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC] at h; exact Or.inl h

set_option maxHeartbeats 1600000 in
/-- An enqueue's hand after a step of its CPU was that hand before,
at the same site and not at its store of RUNNABLE; or the step is
the choice of the thread, at one of the three sites. -/
theorem enq_back {s : Sys n} (hs : SavedAt s) (k : Fin n) (v τ : Nat)
    (h : enqHand ((step prog s k v).cpu k) τ) :
    (enqHand (s.cpu k) τ ∧ (s.cpu k).pc ≠ 72 ∧ (s.cpu k).pc ≠ 132 ∧ (s.cpu k).pc ≠ 269 ∧
      (enqWoken ((step prog s k v).cpu k) → enqWoken (s.cpu k)) ∧
      (enqYield ((step prog s k v).cpu k) → enqYield (s.cpu k))) ∨
    ((s.cpu k).pc = 34 ∧ (s.cpu k).l "t" = τ ∧ ((step prog s k v).cpu k).pc = 35) ∨
    ((s.cpu k).pc = 94 ∧ (s.cpu k).l "wc" = τ ∧ ((step prog s k v).cpu k).pc = 95) ∨
    ((s.cpu k).pc = 231 ∧ (s.cpu k).l "p" = τ ∧ ((step prog s k v).cpu k).pc = 232) := by
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨x25, x26, x28, x34, x91, x94, x216, x231⟩ := back_ex hs k v
    unfold enqHand at h
    obtain ⟨het, h⟩ := h
    by_cases hex : (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 28 ∨
        (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 216 ∨
        (s.cpu k).pc = 231
    · rcases hex with hp | hp | hp | hp | hp | hp | hp | hp
      · rw [(x25 hp).1] at h; omega
      · rcases (x26 hp).2 with e | e
        · rw [e.1] at h; omega
        · rw [e] at h; omega
      · rw [(x28 hp).1] at h; omega
      · obtain ⟨e1, _, e3⟩ := x34 hp
        exact Or.inr (Or.inl ⟨hp, e3 ▸ het, e1⟩)
      · rcases (x91 hp).2 with e | e <;> rw [e] at h <;> omega
      · obtain ⟨e1, e2⟩ := x94 hp
        exact Or.inr (Or.inr (Or.inl ⟨hp, e2 ▸ het, e1⟩))
      · rcases x216 hp with e | e
        · rw [e] at h; omega
        · rw [e] at h; simp only [ENTRY] at h; omega
      · obtain ⟨e1, e2⟩ := x231 hp
        exact Or.inr (Or.inr (Or.inr ⟨hp, e2 ▸ het, e1⟩))
    · obtain ⟨_, g2, g3, g4, _⟩ := back_gen k v bound hex
      simp only [hEA, hEB, hEC, Bool.and_eq_true, decide_eq_true_eq] at g2 g3 g4
      left
      unfold enqHand enqWoken enqYield
      rcases h with a | a | a
      · obtain ⟨r, ne, e⟩ := g2 a
        exact ⟨⟨e ▸ het, Or.inl r⟩, by omega, by omega, by omega, fun _ => Or.inl r,
          fun yy => by omega⟩
      · obtain ⟨r, ne, e⟩ := g3 a
        exact ⟨⟨e ▸ het, Or.inr (Or.inl r)⟩, by omega, by omega, by omega,
          fun _ => Or.inr r, fun yy => by omega⟩
      · obtain ⟨r, ne, e⟩ := g4 a
        exact ⟨⟨e ▸ het, Or.inr (Or.inr r)⟩, by omega, by omega, by omega,
          fun yy => by omega, fun _ => r⟩
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC] at h ⊢
    unfold enqHand at h
    omega

/-- A drain at a thread stays at it up to its store of RUNNABLE. -/
theorem drain_fwd {s : Sys n} (k : Fin n) (v τ : Nat) (h : drainAt (s.cpu k) τ)
    (hne : (s.cpu k).pc ≠ 132) : drainAt ((step prog s k v).cpu k) τ := by
  unfold drainAt at h ⊢
  obtain ⟨i, hi, chk⟩ := allPcs_get fwd_tbl (show (s.cpu k).pc < 132 by omega) (by
    simp only [decide_eq_false_iff_not]; omega)
  simp only [fwdChk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at chk
  obtain ⟨⟨pl, d⟩, hall⟩ := chk
  have hq := hall _ (step_pc_succs (v := v) hi pl)
  have hl := step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) d
  exact ⟨hq.1, hq.2, hl ▸ h.2.2⟩

end Scheduler.Whole4
