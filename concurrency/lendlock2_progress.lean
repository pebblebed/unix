-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_bound
import concurrency.adaptive_contract

/-!
# concurrency/lendlock2_progress.lean

Bounded lock-taking liveness (`Live` in `concurrency/adaptive_contract.lean`)
for `concurrency/lendlock2.lean`'s 412-instruction priority-lending adaptive
lock (Linear PEB-1098, stage two, checkpoint five).

## What is proved

For any number of CPUs `n ≤ MAX_CPUS = 8` (`Sound s := n ≤ MAX_CPUS ∧ Reach prog (init n) s`),
positive section bound `S > 0` and off-CPU bound `D > 0`, and any lock `l`:

* `cov_reach`: **No lost wakeups (`Cover`)** — whenever a thread is enrolled on
  lock `l` (`on[τ] = l`) or about to enrol (`41 (old ≠ 0), 46, 47`), either `l`
  is held (`owner[l] ≠ 0`), a releaser of `l` is between clearing `owner[l]`
  and waking a sleeper (`relActive`), or a thread is awake on its way to `l`'s
  fast-path CAS (`com`).
* `want_exit`: any step from a `Want s l` state that preserves `GoodOp` and
  ends `Want` is a compare-and-swap (pc `18` or `40`) that takes `l` (`acq`).
* `acq_awaited`: every `Want s l` state names a real awaited CPU `m`
  (`AAw S D l s m`).
* `acquire_bounded_from`: **`Live prog Sound Want AAw (ACQ_MAX n)`** — while
  `Want s l` holds, the CPUs awaited by `AAw S D l` take at most `ACQ_MAX n S D`
  steps between them.
* `block_reached` / `asleep_want`: concrete 2-CPU witness showing non-vacuity —
  a reachable state `sAsleep` satisfying `Sound sAsleep ∧ Want sAsleep 1` with
  CPU 0 asleep on lock 1 at pc `238` and CPU 1 holding lock 1 off-CPU at pc `382`.

## Assumptions in `Want` (test-harness discipline & barging)

`lendlock2.prog` is a free-choice `while (1)` test loop (`pc 6: choose op 5`)
supporting nested lock acquisition (`op = 0`), release (`op = 1`), off-CPU
(`op = 2`), record recycle (`op = 3`), and dead-lock retirement (`op = 4`):

1. **`GoodOp`** (at pcs `7` and `251`): a CPU that already holds a lock
   (`top ≠ 0`) chooses `op = 1` (release its top lock) rather than looping
   indefinitely on non-release operations.
2. **`NoNest`** (for the wanted lock `l`): the holder of `l` is not itself
   blocked inside a nested `adaptive_acquire(l')` (`8..243` outside straight-line
   `pushing`). Because the adaptive lock barges, a holder actively waiting inside
   a nested acquire could be starved at `l'` by bargers even while `l'` is taken
   repeatedly. A holder that ALREADY holds a nested stack of higher-class locks
   (`cls[l] < cls[l₁] < ... < cls[top]`, up to `NCLASS = 3` deep) IS fully
   supported and unwinds its held stack in bounded steps to release `l`.

Both `GoodOp` and `NoNest` are strictly preserved by every step that keeps
`GoodOp` (`noNest_step`, `want_exit`).

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## General helpers -/

/-- Transitivity of `Reach`. -/
theorem reach_trans {prog : List Instr} {s0 s1 s2 : Sys n}
    (h1 : Reach prog s0 s1) (h2 : Reach prog s1 s2) : Reach prog s0 s2 := by
  induction h2 with
  | refl => exact h1
  | next k v _ ih => exact ih.next k v

/-- Any nonempty subset of `Fin n` attains a minimum under `f : Fin n → Nat`. -/
theorem exists_min_fin {P : Fin n → Prop} (f : Fin n → Nat) (h : ∃ c, P c) :
    ∃ c, P c ∧ ∀ c', P c' → f c ≤ f c' := by
  obtain ⟨c0, hc0⟩ := h
  suffices ∀ m, (∃ c, P c ∧ f c ≤ m) → ∃ c, P c ∧ ∀ c', P c' → f c ≤ f c' from
    this (f c0) ⟨c0, hc0, Nat.le_refl _⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨c, hc, hfc⟩
    exact ⟨c, hc, fun _ _ => by omega⟩
  | succ m ih =>
    rintro ⟨c, hc, hfc⟩
    by_cases hle : ∃ c', P c' ∧ f c' ≤ m
    · exact ih hle
    · refine ⟨c, hc, fun c' hc' => ?_⟩
      have : ¬ f c' ≤ m := fun h' => hle ⟨c', hc', h'⟩
      omega

/-! ## Section 1: Small helper invariants -/

/-- Every nonzero `owner[y]` names a real CPU (`h.val + 1`). -/
def OwnerReal (s : Sys n) : Prop :=
  ∀ y, s.g "owner" y ≠ 0 → ∃ h : Fin n, s.g "owner" y = h.val + 1

private def ownW (_ : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner"

set_option maxRecDepth 100000 in
private theorem tblOwnW :
    allPcs progL.1 412 (fun p => p == 18 || p == 40 || p == 256) ownW = true := by
  decide +kernel

theorem owner_real (hr : Reach prog (init n) s) : OwnerReal s := by
  induction hr with
  | refl => intro y h; simp [init] at h
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 412 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 412 := by omega
    cases hx : ((s'.cpu k).pc == 18 || (s'.cpu k).pc == 40 || (s'.cpu k).pc == 256) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwnW hN hx
      rw [← progL.2] at hi
      simp only [ownW, Bool.and_eq_true] at ho
      rw [step_execOK hi ho.1]
      intro y hy
      have hkw := congrFun (exec_keepsW ho.2 s'.g (s'.cpu k) v) y
      dsimp only at hy ⊢; rw [hkw] at hy ⊢; exact ih y hy
    | true =>
      have hx' : (s'.cpu k).pc = 18 ∨ (s'.cpu k).pc = 40 ∨ (s'.cpu k).pc = 256 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp
      · have hs : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        step_simp hp prog_eq
        intro y hy
        by_cases h0 : s'.g "owner" ((s'.cpu k).l "l") = 0
        · simp only [h0, ↓reduceIte, Store.set_def] at hy ⊢
          by_cases ey : y = (s'.cpu k).l "l"
          · simp only [ey, ↓reduceIte] at hy ⊢; exact ⟨k, hs⟩
          · simp only [ey, ↓reduceIte] at hy ⊢; exact ih y hy
        · simp only [h0, ↓reduceIte] at hy ⊢; exact ih y hy
      · have hs : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        step_simp hp prog_eq
        intro y hy
        by_cases h0 : s'.g "owner" ((s'.cpu k).l "l") = 0
        · simp only [h0, ↓reduceIte, Store.set_def] at hy ⊢
          by_cases ey : y = (s'.cpu k).l "l"
          · simp only [ey, ↓reduceIte] at hy ⊢; exact ⟨k, hs⟩
          · simp only [ey, ↓reduceIte] at hy ⊢; exact ih y hy
        · simp only [h0, ↓reduceIte] at hy ⊢; exact ih y hy
      · step_simp hp prog_eq
        intro y hy
        simp only [Store.set_def] at hy ⊢
        by_cases ey : y = (s'.cpu k).l "l"
        · simp only [ey, ↓reduceIte] at hy; exact absurd rfl hy
        · simp only [ey, ↓reduceIte] at hy ⊢; exact ih y hy

/-- In `initCpu` (`0..4`) and inside `recycle` (`386..396`), `top = 0`. -/
def TopZeroIR (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc ≤ 4 ∨ (386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396)) →
    (s.cpu c).l "top" = 0

private def irP (p : Nat) : Bool := rg 0 4 p || rg 386 396 p

private def irOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => !irP q || (irP p && ins.def? != some "top")

set_option maxRecDepth 100000 in
private theorem tblIR : allPcs progL.1 412 (fun p => p == 385) irOK = true := by
  decide +kernel

theorem top_zero_ir (hr : Reach prog (init n) s) : TopZeroIR s := by
  induction hr with
  | refl => intro c _; rfl
  | @next s' k v hr ih =>
    by_cases hN' : 412 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 412 := by omega
    cases hx : ((s'.cpu k).pc == 385) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblIR hN hx
      rw [← progL.2] at hi
      simp only [irOK, Bool.and_eq_true, List.all_eq_true] at ho
      rw [step_execOK hi ho.1]
      intro c hc
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        have hq := ho.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
        have hqr : irP (execInstr s'.g (s'.cpu c) v ins).2.pc = true := by
          simp only [irP, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hqr, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
        rw [exec_frame s'.g (s'.cpu c) v ins "top" hq.2]
        exact ih c (by
          have h1 := hq.1
          simp only [irP, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1; omega)
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ih c hc
    | true =>
      have hp : (s'.cpu k).pc = 385 := by simpa [beq_iff_eq] using hx
      step_simp hp prog_eq
      intro c hc
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        by_cases ht : (s'.cpu c).l "top" = 0
        · exact ht
        · simp [ht] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ih c hc

/-- In `48..236` (between setting `on[self] := l` at `47` and entering the sleep loop
at `237`), `on[c+1] = l` (no popper can unlink a thread before `237`). -/
def OnBlock (s : Sys n) : Prop :=
  ∀ c : Fin n, 48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236 →
    s.g "on" (c.val + 1) = (s.cpu c).l "l"

private def obOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" &&
  (!rg 48 236 p || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => !rg 48 236 q || rg 48 236 p

set_option maxRecDepth 100000 in
private theorem tblOB : allPcs progL.1 412 (fun p => p == 47 || p == 305) obOK = true := by
  decide +kernel

theorem on_block_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : OnBlock s := by
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 412 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 412 := by omega
    cases hx : ((s'.cpu k).pc == 47 || (s'.cpu k).pc == 305) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblOB hN hx
      rw [← progL.2] at hi
      simp only [obOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨⟨⟨hek, kon⟩, hnl⟩, h48⟩ := ho
      rw [step_execOK hi hek]
      have hon : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "on" τ = s'.g "on" τ :=
        congrFun (exec_keepsW kon _ _ _)
      intro c hc
      dsimp only
      rw [hon]
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        have h1 := h48 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
        have hq : rg 48 236 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := by simp [rg]; omega
        simp only [hq, Bool.not_true, Bool.false_or] at h1
        have h1' : 48 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 236 := by simpa [rg] using h1
        simp only [h1, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
        rw [exec_frame _ _ _ _ "l" hnl]
        exact ih c h1'
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ih c hc
    | true =>
      have hx' : (s'.cpu k).pc = 47 ∨ (s'.cpu k).pc = 305 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        step_simp hp prog_eq
        intro c hc
        by_cases hck : c = k
        · subst hck; simp only [upd_same, Store.set_def, hself, ↓reduceIte, upd_apply]; rfl
        · simp only [upd_ne _ _ _ _ hck] at hc ⊢
          have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by
            rw [hself]; intro e; exact hck (Fin.ext (by omega))
          simp only [Store.set_def, hne, ↓reduceIte]
          exact ih c hc
      · obtain ⟨j, hj, hjp, _, _, _⟩ := popped hn hr k (by omega)
        have hpt : pT (s'.cpu k) = (s'.cpu k).l "t" := by unfold pT; simp [hp]
        rw [hpt] at hj
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hne : c.val + 1 ≠ (s'.cpu k).l "t" := by
          intro e; have hcj : c = j := Fin.ext (by omega); subst hcj; omega
        simp only [Store.set_def, hne, ↓reduceIte]
        exact ih c hc

/-- Every CPU in `48..241` either has `on[c+1] = l`, has been woken (`state[c+1] = WAKING`),
or has been popped by some releaser `r` at `306..361` with `pT r = c + 1` and `r.l "l" = l`. -/
def SleepOrPop (s : Sys n) : Prop :=
  ∀ c : Fin n, 48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 241 →
    s.g "on" (c.val + 1) = (s.cpu c).l "l" ∨
    s.g "state" (c.val + 1) = WAKING ∨
    ∃ r : Fin n, (306 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 361) ∧
      pT (s.cpu r) = c.val + 1 ∧ (s.cpu r).l "l" = (s.cpu c).l "l"

private def sopPcs : List Nat := [1, 47, 235, 242, 305, 315, 324, 361, 381, 382]

private def sopOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" && ins.keepsW "state" &&
  (!rg 48 241 p || ins.def? != some "l") &&
  (ins.nextPcs p).all (fun q => !rg 48 241 q || rg 48 241 p) &&
  (ins.nextPcs p).all (fun q => !rg 306 361 p ||
    (rg 306 361 q && (inW p == inW q) && ins.def? != some "l" &&
     ins.def? != some (if inW q then "wk" else "t")))

set_option maxRecDepth 100000 in
private theorem tblSOP : allPcs progL.1 412 (fun p => sopPcs.contains p) sopOK = true := by
  decide +kernel

theorem sleep_or_pop_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : SleepOrPop s := by
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 412 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 412 := by omega
    cases hx : sopPcs.contains (s'.cpu k).pc with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblSOP hN hx
      rw [← progL.2] at hi
      simp only [sopOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨⟨⟨⟨⟨hek, kon⟩, kst⟩, hnl⟩, h48⟩, h306⟩ := ho
      rw [step_execOK hi hek]
      have hon : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "on" τ = s'.g "on" τ :=
        congrFun (exec_keepsW kon _ _ _)
      have hst : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "state" τ = s'.g "state" τ :=
        congrFun (exec_keepsW kst _ _ _)
      have hpcM := Wait.exec_pc_mem s'.g (s'.cpu k) v ins
      intro c hc
      have hcb : (48 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 241) ∧
          (upd s'.cpu k (execInstr s'.g (s'.cpu k) v ins).2 c).l "l" = (s'.cpu c).l "l" := by
        by_cases hck : c = k
        · subst hck
          simp only [upd_same] at hc ⊢
          have h1 := h48 _ hpcM
          have hq : rg 48 241 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := by simp [rg]; omega
          simp only [hq, Bool.not_true, Bool.false_or] at h1
          have h1' : 48 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 241 := by simpa [rg] using h1
          simp only [h1, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
          exact ⟨h1', exec_frame _ _ _ _ "l" hnl⟩
        · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ⟨hc, trivial⟩
      dsimp only
      rw [hon, hst, hcb.2]
      rcases ih c hcb.1 with h | h | ⟨r, hrp, hrpt, hrl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨r, ?_⟩)
        by_cases hrk : r = k
        · subst hrk
          simp only [upd_same]
          have h2 := h306 _ hpcM
          have hrp' : rg 306 361 (s'.cpu r).pc = true := by simp [rg]; omega
          simp only [hrp', Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
            ne_eq] at h2
          obtain ⟨⟨⟨hq, hiw⟩, hdl⟩, hdt⟩ := h2
          refine ⟨by simpa [rg] using hq, ?_, by rw [exec_frame _ _ _ _ "l" hdl]; exact hrl⟩
          unfold pT at hrpt ⊢
          by_cases hw : 316 ≤ (execInstr s'.g (s'.cpu r) v ins).2.pc ∧
              (execInstr s'.g (s'.cpu r) v ins).2.pc ≤ 324
          · have hw' : inW (execInstr s'.g (s'.cpu r) v ins).2.pc = true := by simp [inW, rg]; omega
            have hwp : 316 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 324 := by
              have : inW (s'.cpu r).pc = true := by rw [hiw, hw']
              simpa [inW, rg] using this
            rw [hw'] at hdt
            simp only [eq_true hw, eq_true hwp, ↓reduceIte] at hrpt ⊢
            rw [exec_frame _ _ _ _ "wk" (by simpa using hdt)]; exact hrpt
          · have hw' : inW (execInstr s'.g (s'.cpu r) v ins).2.pc = false := by simp [inW, rg]; omega
            have hwp : ¬ (316 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 324) := by
              have : inW (s'.cpu r).pc = false := by rw [hiw, hw']
              simpa [inW, rg] using this
            rw [hw'] at hdt
            simp only [eq_false hw, eq_false hwp, ↓reduceIte] at hrpt ⊢
            rw [exec_frame _ _ _ _ "t" (by simpa using hdt)]; exact hrpt
        · simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩
    | true =>
      simp only [sopPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hx
      rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      · -- pc 1: state[k+1] := 1
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hne : c.val + 1 ≠ (s'.cpu k).id + 1 := by rw [hI.ids k]; intro e; exact hck (Fin.ext (by omega))
        simp only [Store.set_def, hne, ↓reduceIte]
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hrk : r ≠ k := fun e => by subst e; omega
          exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 47: on[self] := l, 47 -> 48
        have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        step_simp hp prog_eq
        intro c hc
        by_cases hck : c = k
        · subst hck; simp only [upd_same, Store.set_def, hself, ↓reduceIte, upd_apply]; exact Or.inl rfl
        · simp only [upd_ne _ _ _ _ hck] at hc ⊢
          have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by rw [hself]; intro e; exact hck (Fin.ext (by omega))
          simp only [Store.set_def, hne, ↓reduceIte]
          rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hrk : r ≠ k := fun e => by subst e; omega
            exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 235: state[self] := 0 (at 235, on[k+1] = l by on_block_reach)
        have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        have honk : s'.g "on" (k.val + 1) = (s'.cpu k).l "l" :=
          on_block_reach hn hr k (by omega)
        step_simp hp prog_eq
        intro c hc
        by_cases hck : c = k
        · subst hck; simp only [upd_same, Store.set_def, upd_apply]; exact Or.inl honk
        · simp only [upd_ne _ _ _ _ hck] at hc ⊢
          have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by rw [hself]; intro e; exact hck (Fin.ext (by omega))
          simp only [Store.set_def, hne, ↓reduceIte]
          rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hrk : r ≠ k := fun e => by subst e; omega
            exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 242: state[self] := 1, 242 -> 243
        have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by rw [hself]; intro e; exact hck (Fin.ext (by omega))
        simp only [Store.set_def, hne, ↓reduceIte]
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hrk : r ≠ k := fun e => by subst e; omega
          exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 305: on[t] := 0, 305 -> 306
        obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr k (by omega)
        have hpt : pT (s'.cpu k) = (s'.cpu k).l "t" := by unfold pT; simp [hp]
        rw [hpt] at hj
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        by_cases hcj : c = j
        · subst hcj
          refine Or.inr (Or.inr ⟨k, ?_⟩)
          simp [upd_same, pT, hj, hjl, upd_apply]
        · have hne : c.val + 1 ≠ (s'.cpu k).l "t" := by intro e; exact hcj (Fin.ext (by omega))
          simp only [Store.set_def, hne, ↓reduceIte]
          rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hrk : r ≠ k := fun e => by subst e; omega
            exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 315: wk := t, 315 -> 316
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨r, ?_⟩)
          by_cases hrk : r = k
          · subst hrk
            simp only [upd_same, pT] at hrpt ⊢
            simp only [show ¬ (316 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 324) by omega, ↓reduceIte] at hrpt
            simp [upd_apply, hrpt, hrl]
          · simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩
      · -- pc 324: t := wk, 324 -> 325
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨r, ?_⟩)
          by_cases hrk : r = k
          · subst hrk
            simp only [upd_same, pT] at hrpt ⊢
            simp only [show 316 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 324 by omega, ↓reduceIte] at hrpt
            refine ⟨by simp, ?_, by simp [upd_apply, hrl]⟩
            rw [ite_eq_right (by simp)]
            simpa [upd_apply] using hrpt
          · simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩
      · -- pc 361: cas state[t] 0 3, 361 -> 362
        have hbl := wake_finds_blocked hn hr k hp
        obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr k (by omega)
        have hpt : pT (s'.cpu k) = (s'.cpu k).l "t" := by unfold pT; simp [hp]
        rw [hpt] at hj
        step_simp hp prog_eq
        simp only [hbl, BLOCKED, ↓reduceIte]
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        by_cases hcj : c = j
        · subst hcj
          simp only [Store.set_def, hj, ↓reduceIte]
          exact Or.inr (Or.inl rfl)
        · have hne : c.val + 1 ≠ (s'.cpu k).l "t" := by intro e; exact hcj (Fin.ext (by omega))
          simp only [Store.set_def, hne, ↓reduceIte]
          rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hrk : r ≠ k := by
              intro e; subst e
              rw [hpt] at hrpt; exact hcj (Fin.ext (by omega))
            exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 381: state[self] := 2
        have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfOff (by omega), hI.ids k]
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by rw [hself]; intro e; exact hck (Fin.ext (by omega))
        simp only [Store.set_def, hne, ↓reduceIte]
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hrk : r ≠ k := fun e => by subst e; omega
          exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)
      · -- pc 382: state[self] := 1
        have hself : (s'.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfOff (by omega), hI.ids k]
        step_simp hp prog_eq
        intro c hc
        have hck : c ≠ k := fun e => by subst e; simp [upd_same] at hc
        simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hne : c.val + 1 ≠ (s'.cpu k).l "self" := by rw [hself]; intro e; exact hck (Fin.ext (by omega))
        simp only [Store.set_def, hne, ↓reduceIte]
        rcases ih c hc with h | h | ⟨r, hrp, hrpt, hrl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hrk : r ≠ k := fun e => by subst e; omega
          exact Or.inr (Or.inr ⟨r, by simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩⟩)

/-! ## Section 2: No lost wakeups (`Cover`) -/

/-- About to enrol on `l`: second CAS failed, chain lock `oc` still held. -/
def ent (c : Cpu) : Prop :=
  (c.pc = 41 ∧ c.l "old" ≠ 0) ∨ c.pc = 46 ∨ c.pc = 47

/-- Releasing `l`, between clearing `owner[l]` (256) and waking a sleeper (361),
not on a fast-path or empty-turnstile exit. -/
def relActive (c : Cpu) : Prop :=
  c.pc = 257 ∨ (c.pc = 258 ∧ c.l "w" ≠ 0) ∨
  (261 ≤ c.pc ∧ c.pc ≤ 285) ∨ (c.pc = 286 ∧ c.l "tq" ≠ 0) ∨
  (289 ≤ c.pc ∧ c.pc ≤ 361)

/-- On its way to `l`'s fast-path CAS (18): woken or at the acquire entry. -/
def com (g : Store) (c : Cpu) : Prop :=
  (15 ≤ c.pc ∧ c.pc ≤ 18) ∨ c.pc = 242 ∨ c.pc = 243 ∨
  (237 ≤ c.pc ∧ c.pc ≤ 241 ∧ g "state" (c.id + 1) = WAKING)

/-- Lock `l` owes a wake: some thread is enrolled on `l` or about to enrol. -/
def owes (s : Sys n) (l : Nat) : Prop :=
  (∃ τ, s.g "on" τ = l) ∨ ∃ c : Fin n, ent (s.cpu c) ∧ (s.cpu c).l "l" = l

/-- A wake or acquisition of `l` is on its way: `l` is held, a releaser is active,
or a thread is awake heading to fast-path CAS (18). -/
def pipe (s : Sys n) (l : Nat) : Prop :=
  s.g "owner" l ≠ 0 ∨ (∃ c : Fin n, relActive (s.cpu c) ∧ (s.cpu c).l "l" = l) ∨
  (∃ c : Fin n, com s.g (s.cpu c) ∧ (s.cpu c).l "l" = l)

/-- **No lost wakeups**: every lock that owes a wake has `pipe`. -/
def Cover (s : Sys n) : Prop :=
  ∀ l, 1 ≤ l → owes s l → pipe s l

/-- If lock `l ≥ 1` owes a wake, its `waiters` flag is set (`waiters[l] = 1`). -/
theorem owes_waiters (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hl : 1 ≤ l) (ho : owes s l) : s.g "waiters" l = 1 := by
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
  · exact waiters_flagged hn hr τ l hτ (by omega)
  · have hI := inv_reach hr
    rw [← hlc]
    exact (hI.cpu c).flagOuter (by unfold ent at hc; omega)

/-- If lock `l ≥ 1` owes a wake and CPU `k` holds `l`'s chain in release (`274..298`,
e.g. pc `285`), then `lts[l] ≠ 0`. -/
theorem owes_lts (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n} {l : Nat}
    (hl : 1 ≤ l) (hrel : 274 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) (hkl : (s.cpu k).l "l" = l)
    (ho : owes s l) : s.g "lts" l ≠ 0 := by
  have hI := inv_reach hr
  have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
    rw [← hkl]; exact relHolds hI (by unfold relP; omega)
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
  · -- τ has on[τ] = l: in turnstile2, nobody is enrolling or unlinking τ (chain exclusion)
    obtain ⟨j, hj⟩ := on_real hn hr (by rw [hτ]; omega)
    have ⟨hjp, hjl⟩ := asleep_above hn hr j (by rw [hj, hτ]; omega)
    rw [hj, hτ] at hjl
    -- j cannot be in 48..236 (outerP holds l's chain, contradicting hI.chains.one with k)
    have hj237 : 237 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 241 := by
      by_cases h236 : (s.cpu j).pc ≤ 236
      · exfalso
        have hjH : Holds (s.cpu j) (s.g "cls" l + 1) := by
          rw [hjl]; exact outHolds hI (Or.inr ⟨by omega, h236⟩)
        have ejk := hI.chains.one j k _ hjH hkH
        subst ejk; omega
      · omega
    obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
    obtain ⟨W, hL, hC2⟩ := hT.lists
    have hon2 : s2.g "on" τ = l := by rw [hR.mem.lw "on" (by decide)]; exact hτ
    have hnoEnr : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.enrolling (s2.cpu d) τ := by
      intro d ⟨hself, hdp⟩
      have hdself : (s2.cpu d).id + 1 = τ := by rw [← hself, (hC2 d).self (by omega)]
      rw [hT.ids d] at hdself
      have ed : d = aI j := Fin.ext (by simp [aI]; omega)
      subst ed
      have hp2 : (s2.cpu (aI j)).pc = (s.cpu j).pc - 196 := by
        rw [(hR.cpu j).apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
      omega
    have hnoUnl : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.unlinked (s2.cpu d) τ := by
      intro d ⟨hdt, hdp⟩
      rcases agent_cases d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- real agent m: m would be popping τ in turnstile2
        have hmN : (s.cpu m).pc < 412 := by
          refine Classical.byContradiction fun hN => ?_
          rcases hdp with h1 | h1 | h1
          · rw [(hR.cpu m).apc, phiA_out hN] at h1; omega
          · rw [(hR.cpu m).apc, phiA_out hN] at h1; omega
          · unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).apc, phiA_out hN] at h1; omega
        have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI m)) := by
          rcases hdp with h1 | h1 | h1
          · unfold Concurrency.Turnstile2.popping; omega
          · unfold Concurrency.Turnstile2.popping; omega
          · exfalso
            have hdec : ∀ q, q < 412 → ¬ (107 ≤ phiA q ∧ phiA q ≤ 121) := by decide +kernel
            unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).apc] at h1
            exact hdec _ hmN ⟨by omega, by omega⟩
        have hdec2 : ∀ q, q < 412 →
            (phiA q = 64 ∨ (66 ≤ phiA q ∧ phiA q ≤ 92)) → 299 ≤ q ∧ q ≤ 361 := by
          decide +kernel
        have hmPop : popP (s.cpu m).pc := by
          unfold popP
          apply hdec2 _ hmN
          rw [← (hR.cpu m).apc]
          unfold Concurrency.Turnstile2.popping at hpop; omega
        have hpt : Concurrency.Turnstile2.poppedT (s2.cpu (aI m)) = pT (s.cpu m) := by
          unfold Concurrency.Turnstile2.poppedT pT
          have q2 : (81 ≤ phiA (s.cpu m).pc ∧ phiA (s.cpu m).pc ≤ 89) ↔
              (316 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 324) :=
            ⟨phiA_pop2 _ hmN hmPop.1 hmPop.2, fun h => phiA_pop3 _ hmN h.1 h.2⟩
          rw [← (hR.cpu m).apc] at q2
          by_cases hw : 316 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 324
          · simp only [eq_true hw, eq_true (q2.2 hw), ↓reduceIte]
            simpa [ρa] using (hR.cpu m).la "wk" (by simp [tracked, trA, rg]; omega)
          · simp only [eq_false hw, eq_false (mt q2.1 hw), ↓reduceIte]
            simpa [ρa] using (hR.cpu m).la "t" (by simp [tracked, trA, rg]; omega)
        have hmpt : pT (s.cpu m) = τ := by
          rcases hdp with h1 | h1 | h1
          · have : Concurrency.Turnstile2.poppedT (s2.cpu (aI m)) = (s2.cpu (aI m)).l "t" := by
              unfold Concurrency.Turnstile2.poppedT; rw [ite_eq_right (by omega)]
            rw [← hpt, this, hdt]
          · have : Concurrency.Turnstile2.poppedT (s2.cpu (aI m)) = (s2.cpu (aI m)).l "t" := by
              unfold Concurrency.Turnstile2.poppedT; rw [ite_eq_right (by omega)]
            rw [← hpt, this, hdt]
          · exfalso
            have hdec : ∀ q, q < 412 → ¬ (107 ≤ phiA q ∧ phiA q ≤ 121) := by decide +kernel
            unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).apc] at h1
            exact hdec _ hmN ⟨by omega, by omega⟩
        have hml : (s.cpu m).l "l" = l := by
          rw [hjl]; exact (popl_reach hn hr m j hmPop (by omega)).symm
        have hmH : Holds (s.cpu m) (s.g "cls" l + 1) := by
          rw [← hml]; exact relHolds hI (by unfold relP; unfold popP at hmPop; omega)
        have emk := hI.chains.one m k _ hmH hkH
        subst emk; unfold popP at hmPop; omega
      · -- mover agent mI m: moving τ on l2 = l
        have hmN : (s.cpu m).pc < 412 := by
          refine Classical.byContradiction fun hN => ?_
          have h3 : phiM (s.cpu m).pc = 3 := by
            simp only [phiM]
            repeat (first | rfl | (rw [ite_eq_right (fun h => by omega)]))
          rcases hdp with h1 | h1 | h1
          · rw [(hR.cpu m).mpc, h3] at h1; omega
          · rw [(hR.cpu m).mpc, h3] at h1; omega
          · unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).mpc, h3] at h1; omega
        have hdec : ∀ q, q < 412 →
            (phiM q = 64 ∨ (66 ≤ phiM q ∧ phiM q ≤ 70) ∨ (107 ≤ phiM q ∧ phiM q ≤ 121)) →
            206 ≤ q ∧ q ≤ 229 := by
          decide +kernel
        have hm206 : 206 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 229 := by
          apply hdec _ hmN
          rw [← (hR.cpu m).mpc]
          rcases hdp with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · unfold Concurrency.Turnstile2.moving at h1; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        have hmo : (s.cpu m).l "o" = τ := by
          have hb : bM (s.cpu m).pc = true := by simp [bM, rg]; omega
          have : (s2.cpu (mI m)).l "t" = (s.cpu m).l "o" := by
            simpa [ρm] using (hR.cpu m).lm "o" (by simp [tracked, trM, hb])
          rw [← this, hdt]
        have hJ := joining_line hn hr m (Or.inr ⟨hm206.1, by omega⟩)
        have hml2 : (s.cpu m).l "l2" = l := by rw [← hJ.1, hmo, hτ]
        have hmH : Holds (s.cpu m) (s.g "cls" l + 1) :=
          Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨hm206.1, by omega⟩), by rw [← hml2]; exact hJ.2.1.symm⟩)
        have emk := hI.chains.one m k _ hmH hkH
        subst emk; omega
    have hm := hL.onMem τ (by rw [hon2]; omega) hnoUnl hnoEnr
    rw [hon2, hR.mem.lw "lts" (by decide)] at hm
    exact hm.1
  · exfalso
    have hcH : Holds (s.cpu c) (s.g "cls" l + 1) := by
      rw [← hlc]; exact outHolds hI (by unfold ent at hc; unfold outerP; omega)
    have eck := hI.chains.one c k _ hcH hkH
    subst eck; unfold ent at hc; omega

/-! ### Cover frame & step theorem -/

private def entB (p : Nat) : Bool := p == 41 || p == 46 || p == 47
private def relB (p : Nat) : Bool := p == 257 || p == 258 || rg 261 286 p || rg 289 361 p
private def comB (p : Nat) : Bool := rg 15 18 p || rg 237 243 p

private def covPcs : List Nat :=
  [1, 17, 18, 40, 41, 47, 235, 242, 256, 257, 258, 285, 286, 305, 361, 381, 382]

private def covOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" && ins.keepsW "owner" && ins.keepsW "state" &&
  (!(entB p || relB p || comB p) || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q =>
    (!entB q || entB p) &&
    (!relB p || relB q) &&
    (!comB p || comB q) &&
    (!rg 237 241 q || !rg 15 18 p)

set_option maxRecDepth 100000 in
private theorem tblCov : allPcs progL.1 412 (fun p => covPcs.contains p) covOK = true := by
  decide +kernel

private theorem owes_back {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store}
    (hon : ∀ τ, g' "on" τ = s.g "on" τ)
    (hent : ent c' → ent (s.cpu k) ∧ c'.l "l" = (s.cpu k).l "l") {l : Nat}
    (h : owes { s with g := g', cpu := upd s.cpu k c' } l) : owes s l := by
  rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hl⟩
  · exact Or.inl ⟨τ, by rw [← hon]; exact hτ⟩
  · by_cases hck : c = k
    · subst hck
      simp only [upd_same] at hc hl
      exact Or.inr ⟨c, (hent hc).1, by rw [← (hent hc).2]; exact hl⟩
    · simp only [upd_ne _ _ _ _ hck] at hc hl
      exact Or.inr ⟨c, hc, hl⟩

private theorem pipe_keep {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (l : Nat)
    (hown : s.g "owner" l ≠ 0 → pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (hst : ∀ c, c ≠ k → s.g "state" ((s.cpu c).id + 1) = WAKING →
      g' "state" ((s.cpu c).id + 1) = WAKING)
    (hk : (relActive (s.cpu k) ∨ com s.g (s.cpu k)) → (s.cpu k).l "l" = l →
      pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (h : pipe s l) : pipe { s with g := g', cpu := upd s.cpu k c' } l := by
  rcases h with h | ⟨c, hc, hl⟩ | ⟨c, hc, hl⟩
  · exact hown h
  · by_cases hck : c = k
    · subst hck; exact hk (Or.inl hc) hl
    · exact Or.inr (Or.inl ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hl⟩)
  · by_cases hck : c = k
    · subst hck; exact hk (Or.inr hc) hl
    · refine Or.inr (Or.inr ⟨c, ?_, by simpa [upd_apply, hck] using hl⟩)
      show com g' (upd s.cpu k c' c)
      rw [upd_ne _ _ _ _ hck]
      rcases hc with h1 | h1 | h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, hst c hck h3⟩))

private theorem pipe_self {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} {l : Nat}
    (h : relActive c' ∨ com g' c') (hl : c'.l "l" = l) :
    pipe { s with g := g', cpu := upd s.cpu k c' } l := by
  rcases h with h | h
  · exact Or.inr (Or.inl ⟨k, by simpa [upd_apply] using h, by simpa [upd_apply] using hl⟩)
  · exact Or.inr (Or.inr ⟨k, by simpa [upd_apply] using h, by simpa [upd_apply] using hl⟩)

private theorem no_rel_com {g : Store} {c : Cpu}
    (h1 : ¬ relActive c) (h2 : ¬ com g c) : ¬ (relActive c ∨ com g c) :=
  fun h => h.elim h1 h2

set_option maxRecDepth 100000 in
private theorem tblCovNoEdge :
    allPcs progL.1 412 (fun p => covPcs.contains p)
      (fun p ins => (ins.nextPcs p).all (fun q => q != 41 && q != 258 && q != 286)) = true := by
  decide +kernel

theorem cov_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hC : Cover s)
    (k : Fin n) (v : Nat) : Cover (step prog s k v) := by
  have hI := inv_reach hr
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hC
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : covPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCov hN hx
    obtain ⟨ins2, hi2, hne⟩ := allPcs_get tblCovNoEdge hN hx
    rw [← progL.2] at hi hi2
    rw [hi] at hi2; injection hi2 with e; subst e
    simp only [covOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨⟨⟨⟨hek, kon⟩, kown⟩, kst⟩, hnl⟩, hq⟩ := ho
    rw [step_execOK hi hek]
    have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    obtain ⟨⟨⟨hEnt, hRel⟩, hCom⟩, h237⟩ := h1
    have hon : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "on" τ = s.g "on" τ :=
      congrFun (exec_keepsW kon _ _ _)
    have hown : ∀ l, (execInstr s.g (s.cpu k) v ins).1 "owner" l = s.g "owner" l :=
      congrFun (exec_keepsW kown _ _ _)
    have hst : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "state" τ = s.g "state" τ :=
      congrFun (exec_keepsW kst _ _ _)
    have hpcNe : (s.cpu k).pc ≠ 41 ∧ (s.cpu k).pc ≠ 258 ∧ (s.cpu k).pc ≠ 286 := by
      have hne41 : (s.cpu k).pc ≠ 41 := fun e => by rw [e] at hx; simp [covPcs] at hx
      have hne258 : (s.cpu k).pc ≠ 258 := fun e => by rw [e] at hx; simp [covPcs] at hx
      have hne286 : (s.cpu k).pc ≠ 286 := fun e => by rw [e] at hx; simp [covPcs] at hx
      exact ⟨hne41, hne258, hne286⟩
    have hpcNe' : (execInstr s.g (s.cpu k) v ins).2.pc ≠ 41 ∧
        (execInstr s.g (s.cpu k) v ins).2.pc ≠ 258 ∧
        (execInstr s.g (s.cpu k) v ins).2.pc ≠ 286 := by
      have hq' := List.all_eq_true.1 hne _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq'
      exact ⟨hq'.1.1, hq'.1.2, hq'.2⟩
    intro l hl ho'
    have ho : owes s l := owes_back hon (fun he => by
      have heq : entB (execInstr s.g (s.cpu k) v ins).2.pc = true := by
        unfold ent at he; simp only [entB, Bool.or_eq_true, beq_iff_eq]; omega
      simp only [heq, Bool.not_true, Bool.false_or] at hEnt
      have hdl : ins.def? ≠ some "l" := by
        simp only [hEnt, Bool.true_or, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
        exact hnl
      refine ⟨?_, exec_frame _ _ _ _ "l" hdl⟩
      simp only [entB, Bool.or_eq_true, beq_iff_eq] at hEnt
      unfold ent; omega) ho'
    refine pipe_keep l (fun h => Or.inl (by dsimp only; rw [hown]; exact h))
      (fun c _ hw => by rw [hst]; exact hw) (fun hrc hkl => ?_) (hC l hl ho)
    rcases hrc with hrk | hck
    · have hrp : relB (s.cpu k).pc = true := by
        unfold relActive at hrk; simp only [relB, rg, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq]; omega
      simp only [hrp, Bool.not_true, Bool.false_or] at hRel
      have hdl : ins.def? ≠ some "l" := by
        simp only [hrp, Bool.true_or, Bool.or_true, Bool.not_true, Bool.false_or, bne_iff_ne,
          ne_eq] at hnl
        exact hnl
      refine pipe_self (Or.inl ?_) (by rw [exec_frame _ _ _ _ "l" hdl]; exact hkl)
      simp only [relB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRel
      unfold relActive; omega
    · have hcp : comB (s.cpu k).pc = true := by
        unfold com at hck; simp only [comB, rg, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]; omega
      simp only [hcp, Bool.not_true, Bool.false_or] at hCom
      have hdl : ins.def? ≠ some "l" := by
        simp only [hcp, Bool.or_true, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
        exact hnl
      refine pipe_self (Or.inr ?_) (by rw [exec_frame _ _ _ _ "l" hdl]; exact hkl)
      simp only [comB, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCom
      have hid' : (execInstr s.g (s.cpu k) v ins).2.id = (s.cpu k).id := by
        cases ins <;> simp_all [execInstr, execOK]
      rcases hCom with h15 | h237'
      · exact Or.inl h15
      · by_cases h42 : (execInstr s.g (s.cpu k) v ins).2.pc = 242
        · exact Or.inr (Or.inl h42)
        · by_cases h43 : (execInstr s.g (s.cpu k) v ins).2.pc = 243
          · exact Or.inr (Or.inr (Or.inl h43))
          · have hq237 : rg 237 241 (execInstr s.g (s.cpu k) v ins).2.pc = true := by
              simp [rg]; omega
            have hnot15 : ¬ (15 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 18) := by
              intro h15
              have hr15 : rg 15 18 (s.cpu k).pc = true := by simp [rg]; omega
              simp [hq237, hr15] at h237
            have hne242 : (s.cpu k).pc ≠ 242 := fun e => by rw [e] at hx; simp [covPcs] at hx
            have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
              rcases hck with h1 | h1 | h1 | ⟨_, _, h1⟩
              · exact absurd h1 hnot15
              · exact absurd h1 hne242
              · exfalso
                have hp243 : (s.cpu k).pc = 243 := h1
                rw [hp243, prog_eq] at hi; simp at hi; subst hi
                simp [execInstr] at h237'
              · exact h1
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by rw [hst, hid']; exact hstW⟩))
  | true =>
    simp only [covPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 1: state[k+1] := 1
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun c hck hw => ?_) (fun h _ => by
        rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id ≠ (s.cpu k).id := by
        rw [hI.ids c, hI.ids k]; intro e; exact hck (Fin.ext e)
      simp [Store.set_def, hne, hw]
    · -- 17: br tt 244 -> 18 (stays in com!)
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
        (fun _ hkl => pipe_self (Or.inr (Or.inl (by simp))) hkl) (hC l hl ho)
    · -- 18: cas owner[l] 0 self
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
        refine pipe_keep l (fun h => Or.inl (by
            show (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) "owner" l ≠ 0
            rw [Store.set_def]; split
            · rw [hself]; omega
            · exact h))
          (fun c _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => Or.inl (by rw [← hkl]; simp [Store.set_def, hself])) (hC l hl ho)
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
        exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
          (fun _ hkl => Or.inl (hkl ▸ h0)) (hC l hl ho)
    · -- 40: cas owner[l] 0 self
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        have ho : owes s l := owes_back (fun _ => by simp [Store.set_def])
          (by simp [ent, upd_apply]) ho'
        exact pipe_keep l (fun h => Or.inl (by
            show (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) "owner" l ≠ 0
            rw [Store.set_def]; split
            · rw [hself]; omega
            · exact h))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        by_cases e : l = (s.cpu k).l "l"
        · exact Or.inl (e ▸ h0)
        · have ho : owes s l := by
            rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
            · exact Or.inl ⟨τ, hτ⟩
            · by_cases hck : c = k
              · subst hck; simp [upd_apply] at hlc; exact absurd hlc.symm e
              · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inr ⟨c, hc, hlc⟩
          exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
            (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 41: br (old = 0) 46
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (fun he => by
        by_cases h0 : (s.cpu k).l "old" = 0
        · simp [h0, ent] at he
        · simp [ent, h0, hp]) ho'
      exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
        (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 47: on[self] := l, 47 -> 48
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := by
        rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · simp only [Store.set_def] at hτ
          by_cases eτ : τ = (s.cpu k).l "self"
          · simp [eτ] at hτ
            exact Or.inr ⟨k, Or.inr (Or.inr hp), hτ⟩
          · simp [eτ] at hτ
            exact Or.inl ⟨τ, hτ⟩
        · by_cases hck : c = k
          · subst hck; simp [upd_same, ent] at hc
          · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inr ⟨c, hc, hlc⟩
      exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun _ _ hw => by simp [Store.set_def]; exact hw)
        (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 235: state[self] := 0
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by
          rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 242: state[self] := 1, 242 -> 243
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun _ hkl => pipe_self (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (by simp [upd_apply, hkl])) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 256: owner[l] := 0, 256 -> 257 (enters relActive!)
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      by_cases e : l = (s.cpu k).l "l"
      · exact pipe_self (Or.inl (Or.inl rfl)) (by simp [upd_apply, e])
      · refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def, e, h]))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 257: w := waiters[l], 257 -> 258
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun _ hkl => ?_) (hC l hl ho)
      have hw : s.g "waiters" ((s.cpu k).l "l") = 1 := by
        rw [hkl]; exact owes_waiters hn hr hl ho
      exact pipe_self (Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩)))
        (by simp [upd_apply, hkl])
    · -- 258: br (w = 0) 261
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by intro he; simp only [ent] at he; split at he <;> omega) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun hrc hkl => ?_) (hC l hl ho)
      have hw : (s.cpu k).l "w" ≠ 0 := by
        rcases hrc with h | h
        · unfold relActive at h; omega
        · unfold com at h; omega
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inl (by simp [hw]))))) hkl
    · -- 285: tq := lts[l], 285 -> 286
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun _ hkl => ?_) (hC l hl ho)
      have hlts : s.g "lts" ((s.cpu k).l "l") ≠ 0 := by
        rw [hkl]; exact owes_lts hn hr hl (by omega) hkl ho
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hlts]⟩)))))
        (by simp [upd_apply, hkl])
    · -- 286: br (tq = 0) 289
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by intro he; simp only [ent] at he; split at he <;> omega) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun hrc hkl => ?_) (hC l hl ho)
      have htq : (s.cpu k).l "tq" ≠ 0 := by
        rcases hrc with h | h
        · unfold relActive at h; omega
        · unfold com at h; omega
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by simp [htq])))))) hkl
    · -- 305: on[t] := 0, 305 -> 306
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := by
        rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · simp only [Store.set_def] at hτ
          by_cases eτ : τ = (s.cpu k).l "t"
          · simp [eτ] at hτ; omega
          · simp [eτ] at hτ; exact Or.inl ⟨τ, hτ⟩
        · by_cases hck : c = k
          · subst hck; simp [upd_same, ent] at hc
          · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inr ⟨c, hc, hlc⟩
      exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun _ _ hw => by simp [Store.set_def]; exact hw)
        (fun _ hkl => pipe_self (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp only; omega))))))
          (by simp [upd_apply, hkl])) (hC l hl ho)
    · -- 361: cas state[t] 0 3, 361 -> 362 (wakes j into com!)
      have hbl := wake_finds_blocked hn hr k hp
      obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr k (by omega)
      have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by unfold pT; simp [hp]
      rw [hpt] at hj
      have hjk : j ≠ k := fun e => by subst e; omega
      step_simp hp prog_eq
      simp only [hbl, BLOCKED, ↓reduceIte]
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c _ hw => ?_) (fun _ hkl => ?_) (hC l hl ho)
      · by_cases ec : (s.cpu c).id + 1 = (s.cpu k).l "t"
        · simp [Store.set_def, ec, WAKING]
        · simp [Store.set_def, ec, hw]
      · refine Or.inr (Or.inr ⟨j, ?_, by simp only [upd_ne _ _ _ _ hjk, hjl, hkl]⟩)
        simp only [upd_ne _ _ _ _ hjk]
        exact Or.inr (Or.inr (Or.inr ⟨hjp.1, hjp.2, by rw [hI.ids j]; simp [Store.set_def, hj, WAKING]⟩))
    · -- 381: state[self] := 2
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by
          rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 382: state[self] := 1
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by
          rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]

theorem cov_init : Cover (init n) := fun l hl ho => by
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, _⟩
  · simp [init] at hτ; omega
  · simp [init, ent] at hc

/-- **No lost wakeups (`Cover`)**, on every reachable state for `n ≤ MAX_CPUS`. -/
theorem cov_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : Cover s := by
  induction hr with
  | refl => exact cov_init
  | next k v hr ih => exact cov_step hn hr ih k v

/-! ## Section 3: `Sound`, `Want`, `want_exit`, `owner_stays` -/

/-- A sound starting state of `lendlock2.prog`: `n ≤ MAX_CPUS` and reachable from `init n`. -/
def Sound (s : Sys n) : Prop :=
  n ≤ MAX_CPUS ∧ Reach prog (init n) s

/-- Lock `l` was just taken by some CPU's compare-and-swap (pc `18` or `40`). -/
def acq (s : Sys n) (l : Nat) : Prop :=
  ∃ c : Fin n, (s.cpu c).l "l" = l ∧ ((s.cpu c).pc = 19 ∨ (s.cpu c).pc = 41) ∧
    (s.cpu c).l "old" = 0

/-- CPU `c` is inside `adaptive_acquire(l)` and has not yet won the lock. -/
def wants (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧
  ((15 ≤ c.pc ∧ c.pc ≤ 18) ∨
   (c.pc = 19 ∧ c.l "old" ≠ 0) ∨
   (21 ≤ c.pc ∧ c.pc ≤ 40) ∨
   (c.pc = 41 ∧ c.l "old" ≠ 0) ∨
   (45 ≤ c.pc ∧ c.pc ≤ 243))

/-- Test-harness discipline: a CPU holding a lock (`top ≠ 0`) chooses `op = 1`
(release its top lock) rather than looping on non-release operations. -/
def GoodOp (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc = 7 ∨ (s.cpu c).pc = 251) →
    (s.cpu c).l "top" ≠ 0 → (s.cpu c).l "op" = 1

/-- A holder of `l` is not blocked inside a nested `acquire` (`8..243` outside
straight-line `pushing`). -/
def NoNest (s : Sys n) (l : Nat) : Prop :=
  ∀ c : Fin n, s.g "owner" l = c.val + 1 →
    ¬ (8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 243 ∧ ¬ pushing (s.cpu c))

/-- Lock `l` is wanted and not yet taken, under `GoodOp` and `NoNest`. -/
structure Want (s : Sys n) (l : Nat) : Prop where
  lock : 1 ≤ l ∧ l ≤ NLOCKS
  good : GoodOp s
  nest : NoNest s l
  some : ∃ c : Fin n, wants (s.cpu c) l
  fresh : ¬ acq s l

/-- A free lock stays free until a CAS takes it (`acq`). -/
theorem owner_stays (k : Fin n) (v : Nat) {l : Nat} (hna : ¬ acq (step prog s k v) l)
    (h0 : s.g "owner" l = 0) : (step prog s k v).g "owner" l = 0 := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h0
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : ((s.cpu k).pc == 18 || (s.cpu k).pc == 40 || (s.cpu k).pc == 256) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwnW hN hx
    rw [← progL.2] at hi
    simp only [ownW, Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    dsimp only
    rw [congrFun (exec_keepsW ho.2 s.g (s.cpu k) v) l]
    exact h0
  | true =>
    have hx' : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 256 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp
    · by_cases e : (s.cpu k).l "l" = l
      · exfalso
        refine hna ⟨k, ?_, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, e]
        · step_simp hp prog_eq; simp
        · step_simp hp prog_eq; simp [upd_apply, e, h0]
      · step_simp hp prog_eq
        by_cases h1 : s.g "owner" ((s.cpu k).l "l") = 0
        · simp [h1, Store.set_def, Ne.symm e, h0]
        · simp [h1, h0]
    · by_cases e : (s.cpu k).l "l" = l
      · exfalso
        refine hna ⟨k, ?_, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, e]
        · step_simp hp prog_eq; simp
        · step_simp hp prog_eq; simp [upd_apply, e, h0]
      · step_simp hp prog_eq
        by_cases h1 : s.g "owner" ((s.cpu k).l "l") = 0
        · simp [h1, Store.set_def, Ne.symm e, h0]
        · simp [h1, h0]
    · step_simp hp prog_eq
      simp only [Store.set_def]
      split
      · rfl
      · exact h0

private def wB (p : Nat) : Bool := rg 15 19 p || rg 21 41 p || rg 45 243 p

private def wantsOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (!wB p || (ins.def? != some "l" &&
    (ins.nextPcs p).all fun q => wB q && q != 19 && q != 41))

set_option maxRecDepth 100000 in
private theorem tblW :
    allPcs progL.1 412 (fun p => p == 17 || p == 18 || p == 19 || p == 40 || p == 41) wantsOK = true := by
  decide +kernel

/-- Stepping out of `wants c l` is a CAS at `18` or `40` that takes `l` (`acq`). -/
theorem wants_step {l : Nat} {c : Fin n} (hw : wants (s.cpu c) l) (k : Fin n) (v : Nat) :
    wants ((step prog s k v).cpu c) l ∨ acq (step prog s k v) l := by
  by_cases hck : c = k
  · subst hck
    have hN : (s.cpu c).pc < 412 := by unfold wants at hw; omega
    cases hx : ((s.cpu c).pc == 17 || (s.cpu c).pc == 18 || (s.cpu c).pc == 19 ||
        (s.cpu c).pc == 40 || (s.cpu c).pc == 41) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblW hN hx
      rw [← progL.2] at hi
      simp only [wantsOK, Bool.and_eq_true] at ho
      have hwb : wB (s.cpu c).pc = true := by
        unfold wants at hw; simp only [wB, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      have ho2 := ho.2
      simp only [hwb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true] at ho2
      rw [step_execOK hi ho.1]
      simp only [upd_same]
      have hq := ho2.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, wB, rg, Bool.or_eq_true,
        decide_eq_true_eq] at hq
      left
      refine ⟨by rw [exec_frame _ _ _ _ "l" ho2.1]; exact hw.1, ?_⟩
      omega
    | true =>
      have hx' : (s.cpu c).pc = 17 ∨ (s.cpu c).pc = 18 ∨ (s.cpu c).pc = 19 ∨
          (s.cpu c).pc = 40 ∨ (s.cpu c).pc = 41 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp | hp | hp
      · left; step_simp hp prog_eq; simp [wants, hw.1]
      · by_cases h0 : s.g "owner" ((s.cpu c).l "l") = 0
        · right
          refine ⟨c, ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [upd_apply, hw.1]
          · step_simp hp prog_eq; simp
          · step_simp hp prog_eq; simp [upd_apply, h0]
        · left
          step_simp hp prog_eq
          simp only [h0, ↓reduceIte, upd_same, wants, upd_apply, hw.1]
          exact ⟨rfl, Or.inr (Or.inl ⟨trivial, by rw [← hw.1]; exact h0⟩)⟩
      · have hne : (s.cpu c).l "old" ≠ 0 := by unfold wants at hw; omega
        left; step_simp hp prog_eq
        simp [hne, wants, hw.1]
      · by_cases h0 : s.g "owner" ((s.cpu c).l "l") = 0
        · right
          refine ⟨c, ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [upd_apply, hw.1]
          · step_simp hp prog_eq; simp
          · step_simp hp prog_eq; simp [upd_apply, h0]
        · left
          step_simp hp prog_eq
          simp only [h0, ↓reduceIte, upd_same, wants, upd_apply, hw.1]
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by rw [← hw.1]; exact h0⟩)))⟩
      · have hne : (s.cpu c).l "old" ≠ 0 := by unfold wants at hw; omega
        left; step_simp hp prog_eq
        simp [hne, wants, hw.1]
  · left; rw [step_other k c v hck]; exact hw

private def nnOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner" &&
  (ins.nextPcs p).all fun q => !rg 8 243 q || rg 8 243 p

set_option maxRecDepth 100000 in
private theorem tblNN :
    allPcs progL.1 412 (fun p => p == 7 || p == 18 || p == 19 || p == 20 ||
      p == 40 || p == 41 || p == 42 || p == 43 || p == 44 || p == 256) nnOK = true := by
  decide +kernel

/-- `NoNest` is preserved by every step from a `GoodOp` state (unless `acq` happens). -/
theorem noNest_step (hr : Reach prog (init n) s) {l : Nat} (hg : GoodOp s)
    (hn : NoNest s l) (k : Fin n) (v : Nat) : NoNest (step prog s k v) l := by
  have hI := inv_reach hr
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hn
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : ((s.cpu k).pc == 7 || (s.cpu k).pc == 18 || (s.cpu k).pc == 19 ||
      (s.cpu k).pc == 20 || (s.cpu k).pc == 40 || (s.cpu k).pc == 41 ||
      (s.cpu k).pc == 42 || (s.cpu k).pc == 43 || (s.cpu k).pc == 44 ||
      (s.cpu k).pc == 256) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblNN hN hx
    rw [← progL.2] at hi
    simp only [nnOK, Bool.and_eq_true, List.all_eq_true] at ho
    rw [step_execOK hi ho.1.1]
    have hown : (execInstr s.g (s.cpu k) v ins).1 "owner" l = s.g "owner" l :=
      congrFun (exec_keepsW ho.1.2 _ _ _) l
    intro c hco ⟨h8, h243, hnp⟩
    dsimp only at hco
    rw [hown] at hco
    by_cases hck : c = k
    · subst hck
      simp only [upd_same] at h8 h243 hnp
      have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      have hqr : rg 8 243 (execInstr s.g (s.cpu c) v ins).2.pc = true := by simp [rg]; omega
      simp only [hqr, Bool.not_true, Bool.false_or] at hq
      have hq' : 8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 243 := by simpa [rg] using hq
      have hnp0 : ¬ pushing (s.cpu c) := fun hp0 => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
        unfold pushing at hp0; omega
      exact hn c hco ⟨hq'.1, hq'.2, hnp0⟩
    · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp
      exact hn c hco ⟨h8, h243, hnp⟩
  | true =>
    have hx' : (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
        (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨
        (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 256 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- pc 7: if owner[l] = k+1, ownsA gives top ≠ 0, GoodOp gives op = 1, so 7 -> 251
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h243
        have htop : (s.cpu c).l "top" ≠ 0 :=
          ((hI.cpu c).ownsA (Or.inl (by omega)) l (by rw [hI.ids c]; exact hco)).1
        have hop : (s.cpu c).l "op" = 1 := hg c (Or.inl hp) htop
        simp [hop] at h243
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 18: cas owner[l'] 0 self
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h243 hnp
        by_cases h0 : s.g "owner" ((s.cpu c).l "l") = 0
        · simp only [h0, ↓reduceIte, pushing, upd_apply] at hnp
          exact hnp (Or.inl ⟨Or.inl trivial, trivial⟩)
        · simp only [h0, ↓reduceIte] at hco
          exact hn c hco ⟨by omega, by omega, by unfold pushing; omega⟩
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp
        have hco0 : s.g "owner" l = c.val + 1 := by
          by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
          · simp only [h0, ↓reduceIte, Store.set_def] at hco
            by_cases el : l = (s.cpu k).l "l"
            · simp [el] at hco
              rw [(hI.cpu k).selfId (by omega), hI.ids k] at hco
              exact absurd (Fin.ext (by omega)) hck
            · simp [el] at hco; exact hco
          · simp only [h0, ↓reduceIte] at hco; exact hco
        exact hn c hco0 ⟨h8, h243, hnp⟩
    · -- pc 19
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h243 hnp
        by_cases h0 : (s.cpu c).l "old" = 0
        · simp only [h0, ↓reduceIte, pushing] at hnp; exact hnp (Or.inr (Or.inl rfl))
        · exact hn c hco ⟨by omega, by omega, by unfold pushing; omega⟩
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 20 -> 244
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck; simp [upd_same] at h243
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 40: cas owner[l'] 0 self
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h243 hnp
        by_cases h0 : s.g "owner" ((s.cpu c).l "l") = 0
        · simp only [h0, ↓reduceIte, pushing, upd_apply] at hnp
          exact hnp (Or.inl ⟨Or.inr trivial, trivial⟩)
        · simp only [h0, ↓reduceIte] at hco
          exact hn c hco ⟨by omega, by omega, by unfold pushing; omega⟩
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp
        have hco0 : s.g "owner" l = c.val + 1 := by
          by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
          · simp only [h0, ↓reduceIte, Store.set_def] at hco
            by_cases el : l = (s.cpu k).l "l"
            · simp [el] at hco
              rw [(hI.cpu k).selfId (by omega), hI.ids k] at hco
              exact absurd (Fin.ext (by omega)) hck
            · simp [el] at hco; exact hco
          · simp only [h0, ↓reduceIte] at hco; exact hco
        exact hn c hco0 ⟨h8, h243, hnp⟩
    · -- pc 41
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h243 hnp
        by_cases h0 : (s.cpu c).l "old" = 0
        · simp [h0, pushing] at hnp
        · exact hn c hco ⟨by omega, by omega, by unfold pushing; omega⟩
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 42 -> 43
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same, pushing] at hnp
        exact hnp (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp
        simp only [Store.set_def] at hco; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 43 -> 44
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same, pushing] at hnp
        exact hnp (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 44 -> 244
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      by_cases hck : c = k
      · subst hck; simp [upd_same] at h243
      · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩
    · -- pc 256: owner[l'] := 0, 256 -> 257
      step_simp hp prog_eq
      intro c hco ⟨h8, h243, hnp⟩
      simp only [Store.set_def] at hco
      by_cases el : l = (s.cpu k).l "l"
      · simp [el] at hco
      · simp [el] at hco
        by_cases hck : c = k
        · subst hck; simp [upd_same] at h243
        · simp only [upd_ne _ _ _ _ hck] at h8 h243 hnp; exact hn c hco ⟨h8, h243, hnp⟩

/-- **A step that ends `Want` (while `GoodOp` still holds) is a CAS that takes `l` (`acq`).** -/
theorem want_exit (hr : Reach prog (init n) s) {l : Nat} (hW : Want s l)
    (k : Fin n) (v : Nat) (hg : GoodOp (step prog s k v))
    (hd : ¬ Want (step prog s k v) l) : acq (step prog s k v) l := by
  refine Classical.byContradiction fun hna => hd ?_
  obtain ⟨c, hc⟩ := hW.some
  exact ⟨hW.lock, hg, noNest_step hr hW.good hW.nest k v,
    ⟨c, (wants_step hc k v).resolve_right hna⟩, hna⟩

/-! ## Section 4: Phase B (`owner[l] = 0`) — `awake`, `relReady`, `bcand`, `brk`, `baw` -/

/-- Upper bound on `rank DEPTH s c` for an awake thread in `26..40`. -/
def ACQ_SLOW (n : Nat) : Nat := LEND_WAIT n 1 + LEND_SECTION_MAX n 1

/-- Upper bound on Phase B (`awake` or `relReady`). -/
def PHASE_B_MAX (n : Nat) : Nat := ACQ_SLOW n + 4 + LEND_WAIT n 1 + LEND_POP

/-- Budget for releasing a higher-class nested lock (`257..371`). -/
def REL_TAIL (n : Nat) : Nat := LEND_WAIT n 1 + LEND_POP + 10

/-- Budget for holder non-release steps (`pushing`, `244..256`, `372..411`, `5..7`). -/
def HOLD_STEP (S D : Nat) : Nat := S + D + 24

/-- **Total symbolic bound on awaited steps to take a wanted lock.**
Up to `NCLASS - 1 = 2` nested locks above `l`, each taking at most
`HOLD_STEP S D + REL_TAIL n` steps to release, plus `HOLD_STEP S D` for `l`
itself, plus `PHASE_B_MAX n` for Phase B. -/
def ACQ_MAX (n S D : Nat) : Nat :=
  PHASE_B_MAX n + (NCLASS - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D

/-- Bound on `rank DEPTH s c` for `26 ≤ c.pc ≤ 40`. -/
theorem rank_acq_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (j : Fin n) (hp : 26 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 40) :
    rank DEPTH s (s.cpu j) ≤ ACQ_SLOW n := by
  have hI := inv_reach hr
  have hP := ple_reach hr
  have hb : busyP (s.cpu j).pc := Or.inl ⟨hp.1, by omega⟩
  have hparts := dyn_parts hI hP j hb
  let b := s.g "cls" ((s.cpu j).l "l") + 1
  have hb1 : 1 ≤ b := by omega
  have hwa := wait_anti n hb1
  have hta := ten_anti n hb1
  have hOWN := own_failW_le n b
  have hhf := hopG_failB_le n b b (Nat.le_refl b)
  have hkH : kH (s.cpu j).pc = 1 := by unfold kH; (repeat' split) <;> omega
  have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = hopG n b + failB n b := by
    rw [hkH]; rfl
  unfold ACQ_SLOW
  by_cases h33 : (s.cpu j).pc ≤ 33
  · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    have hkP : kP (s.cpu j).pc = 1 := by unfold kP; split <;> omega
    have htP : tPre n (kP (s.cpu j).pc) s.g (s.cpu j) = LEND_WAIT n b := by
      rw [hkP]; rfl
    rw [rank_served hu, own_busy hb]; unfold dyn
    rw [htH, htP]
    unfold fut at hhf
    omega
  by_cases h38 : (s.cpu j).pc ≤ 38
  · have hkP : kP (s.cpu j).pc = 0 := by unfold kP; split <;> omega
    have htP : tPre n (kP (s.cpu j).pc) s.g (s.cpu j) = 0 := by rw [hkP]; rfl
    have hwc : wch (s.cpu j) = b := by
      rw [wch_own (by unfold hopP; omega), (hI.cpu j).chB (Or.inl (by omega))]
      exact (hI.cpu j).ocK (Or.inl (by omega))
    have hsum : (if unserved s.g (s.cpu j) then cpuSum s.cpu (cost n s.g (rank NCLASS s)
        (wch (s.cpu j)) ((s.cpu j).l "tk")) else 0) ≤ LEND_WAIT n b := by
      split
      · rw [hwc]
        exact cpuSum_le_mul (fun k => cost_le hI (fun hk => rank_le hn hr NCLASS k b hk))
      · exact Nat.zero_le _
    show rank (NCLASS + 1) s (s.cpu j) ≤ _
    rw [rank_succ, own_busy hb]; unfold dyn
    rw [htH, htP]
    unfold fut at hhf
    omega
  · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    have hkP : kP (s.cpu j).pc = 0 := by unfold kP; split <;> omega
    have htP : tPre n (kP (s.cpu j).pc) s.g (s.cpu j) = 0 := by rw [hkP]; rfl
    rw [rank_served hu, own_busy hb]; unfold dyn
    rw [htH, htP]
    unfold fut at hhf
    omega

/-- Awake Phase B candidate for lock `l`: in `adaptive_acquire(l)` and not blocked. -/
def awake (g : Store) (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧
  ((15 ≤ c.pc ∧ c.pc ≤ 18) ∨
   (c.pc = 19 ∧ c.l "old" ≠ 0) ∨
   (21 ≤ c.pc ∧ c.pc ≤ 40) ∨
   c.pc = 45 ∨
   c.pc = 242 ∨ c.pc = 243 ∨
   (237 ≤ c.pc ∧ c.pc ≤ 241 ∧ g "state" (c.id + 1) = WAKING))

/-- Active releaser Phase B candidate for lock `l`: in `relActive` and either
`owes s l` holds or already past the empty-turnstile branch (`289 ≤ pc`). -/
def relReady (s : Sys n) (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ relActive c ∧ (owes s l ∨ 289 ≤ c.pc)

/-- Phase B candidate (`owner[l] = 0`). -/
def bcand (s : Sys n) (l : Nat) (c : Fin n) : Prop :=
  awake s.g (s.cpu c) l ∨ relReady s (s.cpu c) l

/-- Rank of a Phase B candidate `c`. -/
noncomputable def brk (s : Sys n) (c : Cpu) : Nat :=
  if 26 ≤ c.pc ∧ c.pc ≤ 40 then rank DEPTH s c
  else if c.pc = 18 then 1
  else if c.pc = 17 then 2
  else if c.pc = 16 ∨ c.pc = 243 then 3
  else if c.pc = 15 ∨ c.pc = 25 ∨ c.pc = 45 ∨ c.pc = 242 then 4
  else if c.pc = 24 then 5
  else if c.pc = 238 then (if c.l "st2" = 0 then 9 else 5)
  else if c.pc = 241 then (if c.l "st2" = 0 then 10 else 6)
  else if c.pc = 240 then 7
  else if c.pc = 239 then 8
  else if c.pc = 237 then 11
  else if c.pc = 23 then ACQ_SLOW n + 1
  else if c.pc = 22 then ACQ_SLOW n + 2
  else if c.pc = 19 ∨ c.pc = 21 then ACQ_SLOW n + 3
  else ACQ_SLOW n + 4 + rank DEPTH s c

/-- Awaited CPU for a Phase B candidate `c`. -/
def baw (s : Sys n) (c m : Fin n) : Prop :=
  if (26 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) ∨ (257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 361) then
    LAw c s m
  else m = c

/-- Bounds on `brk`: positive and within `PHASE_B_MAX n`. -/
theorem brk_bd (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {c : Fin n}
    (hb : bcand s l c) : 0 < brk s (s.cpu c) ∧ brk s (s.cpu c) ≤ PHASE_B_MAX n := by
  have hslowGe : 11 ≤ ACQ_SLOW n := by
    have := ten_ge n 1; unfold ACQ_SLOW LEND_OWN at *; omega
  unfold PHASE_B_MAX
  rcases hb with ⟨_, ha⟩ | ⟨_, hrel, _⟩
  · rcases ha with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · -- 15..18
      unfold brk
      have : (s.cpu c).pc = 15 ∨ (s.cpu c).pc = 16 ∨ (s.cpu c).pc = 17 ∨ (s.cpu c).pc = 18 := by omega
      rcases this with hp | hp | hp | hp <;> simp [hp] <;> omega
    · -- 19
      unfold brk; simp [h1.1]; omega
    · -- 21..40
      by_cases h26 : 26 ≤ (s.cpu c).pc
      · have hbr26 : brk s (s.cpu c) = rank DEPTH s (s.cpu c) := by
          unfold brk; simp only [eq_true (And.intro h26 h1.2), ↓reduceIte]
        rw [hbr26]
        have hpos := rank_pos DEPTH s (c := s.cpu c) (Or.inl ⟨h26, by omega⟩)
        have hle := rank_acq_le hn hr c ⟨h26, by omega⟩
        exact ⟨hpos, by omega⟩
      · have : (s.cpu c).pc = 21 ∨ (s.cpu c).pc = 22 ∨ (s.cpu c).pc = 23 ∨
            (s.cpu c).pc = 24 ∨ (s.cpu c).pc = 25 := by omega
        unfold brk
        rcases this with hp | hp | hp | hp | hp <;> simp [hp] <;> omega
    · unfold brk; simp [h1]; omega
    · unfold brk; simp [h1]; omega
    · unfold brk; simp [h1]; omega
    · -- 237..241
      have : (s.cpu c).pc = 237 ∨ (s.cpu c).pc = 238 ∨ (s.cpu c).pc = 239 ∨
          (s.cpu c).pc = 240 ∨ (s.cpu c).pc = 241 := by omega
      unfold brk
      rcases this with hp | hp | hp | hp | hp <;> simp [hp] <;> (try split) <;> omega
  · -- relActive: 257..361
    have hpc : 257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 361 := by unfold relActive at hrel; omega
    have hle := rank_rel_le hn hr c ⟨hpc.1, by omega⟩
    have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu c).l "l") + 1) (by omega)
    unfold brk
    simp only [show ¬ (26 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) by omega,
      show (s.cpu c).pc ≠ 18 by omega, show (s.cpu c).pc ≠ 17 by omega,
      show ¬ ((s.cpu c).pc = 16 ∨ (s.cpu c).pc = 243) by omega,
      show ¬ ((s.cpu c).pc = 15 ∨ (s.cpu c).pc = 25 ∨ (s.cpu c).pc = 45 ∨ (s.cpu c).pc = 242) by omega,
      show (s.cpu c).pc ≠ 24 by omega, show (s.cpu c).pc ≠ 238 by omega,
      show (s.cpu c).pc ≠ 241 by omega, show (s.cpu c).pc ≠ 240 by omega,
      show (s.cpu c).pc ≠ 239 by omega, show (s.cpu c).pc ≠ 237 by omega,
      show (s.cpu c).pc ≠ 23 by omega, show (s.cpu c).pc ≠ 22 by omega,
      show ¬ ((s.cpu c).pc = 19 ∨ (s.cpu c).pc = 21) by omega, ↓reduceIte]
    omega

/-- In Phase B (`owner[l] = 0`) under `Want s l`, a Phase B candidate exists. -/
theorem phaseB_exists (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hW : Want s l) (h0 : s.g "owner" l = 0) : ∃ c : Fin n, bcand s l c := by
  have hI := inv_reach hr
  obtain ⟨c0, hc0⟩ := hW.some
  by_cases ha : awake s.g (s.cpu c0) l
  · exact ⟨c0, Or.inl ha⟩
  · -- c0 is not awake, so c0 is in 41 (old ≠ 0) or 46..241 (and not woken)
    have h1 := hc0.1
    have h2 := hc0.2
    have h41 : ((s.cpu c0).pc = 41 ∧ (s.cpu c0).l "old" ≠ 0) ∨
        (46 ≤ (s.cpu c0).pc ∧ (s.cpu c0).pc ≤ 241) := by
      rcases h2 with h | h | h | h | h
      · exact absurd ⟨h1, Or.inl h⟩ ha
      · exact absurd ⟨h1, Or.inr (Or.inl h)⟩ ha
      · exact absurd ⟨h1, Or.inr (Or.inr (Or.inl h))⟩ ha
      · exact Or.inl h
      · by_cases h45 : (s.cpu c0).pc = 45
        · exact absurd ⟨h1, Or.inr (Or.inr (Or.inr (Or.inl h45)))⟩ ha
        · by_cases h42 : (s.cpu c0).pc = 242
          · exact absurd ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h42))))⟩ ha
          · by_cases h43 : (s.cpu c0).pc = 243
            · exact absurd ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43)))))⟩ ha
            · exact Or.inr ⟨by omega, by omega⟩
    have howes_or_pop : owes s l ∨ ∃ r : Fin n, relReady s (s.cpu r) l := by
      rcases h41 with h41 | h46
      · exact Or.inl (Or.inr ⟨c0, Or.inl h41, h1⟩)
      · by_cases h47 : (s.cpu c0).pc ≤ 47
        · exact Or.inl (Or.inr ⟨c0, by unfold ent; omega, h1⟩)
        · by_cases h236 : (s.cpu c0).pc ≤ 236
          · have hon := on_block_reach hn hr c0 ⟨by omega, h236⟩
            exact Or.inl (Or.inl ⟨c0.val + 1, by rw [hon, h1]⟩)
          · rcases sleep_or_pop_reach hn hr c0 ⟨by omega, h46.2⟩ with hon | hst | ⟨r, hrp, _, hrl⟩
            · exact Or.inl (Or.inl ⟨c0.val + 1, by rw [hon, h1]⟩)
            · exfalso
              exact ha ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, h46.2, by rw [hI.ids c0]; exact hst⟩)))))⟩
            · exact Or.inr ⟨r, hrl.trans h1,
                Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hrp.2⟩))), Or.inr (by omega)⟩
    -- Clean split on 48..236 first avoids the `exfalso` above!
    rcases howes_or_pop with ho | ⟨r, hr⟩
    · rcases cov_reach hn hr l hW.lock.1 ho with hown | ⟨c, hrel, hcl⟩ | ⟨c, hcom, hcl⟩
      · exact absurd h0 hown
      · exact ⟨c, Or.inr ⟨hcl, hrel, Or.inl ho⟩⟩
      · refine ⟨c, Or.inl ⟨hcl, ?_⟩⟩
        rcases hcom with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact ⟨r, Or.inr hr⟩

/-- No other CPU `k ≠ c` ever changes `state[c.id + 1]` away from `WAKING` (= 3). -/
theorem state_waking_other (hr : Reach prog (init n) s) (k c : Fin n) (v : Nat)
    (hkc : k ≠ c) (hw : s.g "state" ((s.cpu c).id + 1) = WAKING) :
    (step prog s k v).g "state" ((s.cpu c).id + 1) = WAKING := by
  have hI := inv_reach hr
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hw
  have hN : (s.cpu k).pc < 412 := by omega
  have hstTbl : allPcs progL.1 412 (fun p => p == 1 || p == 235 || p == 242 ||
      p == 361 || p == 381 || p == 382) (fun _ ins => execOK ins && ins.keepsW "state") = true := by
    decide +kernel
  cases hx : ((s.cpu k).pc == 1 || (s.cpu k).pc == 235 || (s.cpu k).pc == 242 ||
      (s.cpu k).pc == 361 || (s.cpu k).pc == 381 || (s.cpu k).pc == 382) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get hstTbl hN hx
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    dsimp only
    rw [congrFun (exec_keepsW ho.2 _ _ _) _]
    exact hw
  | true =>
    have hx' : (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 235 ∨ (s.cpu k).pc = 242 ∨
        (s.cpu k).pc = 361 ∨ (s.cpu k).pc = 381 ∨ (s.cpu k).pc = 382 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    have hneId : (s.cpu c).id ≠ (s.cpu k).id := by
      rw [hI.ids c, hI.ids k]; intro e; exact hkc (Fin.ext e.symm)
    rcases hx' with hp | hp | hp | hp | hp | hp
    · step_simp hp prog_eq; simp [Store.set_def, hneId, hw]
    · have hs := (hI.cpu k).selfId (by omega)
      step_simp hp prog_eq; simp [Store.set_def, hs, hneId, hw]
    · have hs := (hI.cpu k).selfId (by omega)
      step_simp hp prog_eq; simp [Store.set_def, hs, hneId, hw]
    · step_simp hp prog_eq
      by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0
      · simp only [h0, ↓reduceIte, Store.set_def]
        by_cases e : (s.cpu c).id + 1 = (s.cpu k).l "t"
        · simp [e, WAKING]
        · simp [e, hw]
      · simp [h0, hw]
    · have hs := (hI.cpu k).selfOff (by omega)
      step_simp hp prog_eq; simp [Store.set_def, hs, hneId, hw]
    · have hs := (hI.cpu k).selfOff (by omega)
      step_simp hp prog_eq; simp [Store.set_def, hs, hneId, hw]

/-- Helper: `owes s l` can only become false when some CPU executes pc `305` on `l`. -/
theorem owes_lost_305 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hl : 1 ≤ l) (ho : owes s l) (k : Fin n) (v : Nat) (hno' : ¬ owes (step prog s k v) l) :
    (s.cpu k).pc = 305 ∧ (s.cpu k).l "l" = l := by
  have hI := inv_reach hr
  by_cases h305 : (s.cpu k).pc = 305
  · refine ⟨h305, ?_⟩
    obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr k (by omega)
    have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by unfold pT; simp [h305]
    rw [hpt] at hj
    rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
    · by_cases eτ : τ = (s.cpu k).l "t"
      · have hon := asleep_above hn hr j (by rw [hj, ← eτ, hτ]; omega)
        rw [hj, ← eτ, hτ, hjl] at hon; exact hon.2.symm
      · exfalso; apply hno'; left; refine ⟨τ, ?_⟩
        step_simp h305 prog_eq; simp [Store.set_def, eτ, hτ]
    · exfalso; apply hno'; right
      have hck : c ≠ k := fun e => by subst e; unfold ent at hc; omega
      refine ⟨c, ?_, ?_⟩ <;> (step_simp h305 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
  · exfalso; apply hno'
    -- Any step other than 305 preserves owes s l!
    by_cases h47 : (s.cpu k).pc = 47
    · have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · by_cases eτ : τ = (s.cpu k).l "self"
        · -- k was at 47, woke says on[k+1] = 0!
          have hw := woke hn hr k (Or.inl (by omega))
          rw [eτ, hself, hw] at hτ; omega
        · left; refine ⟨τ, ?_⟩; step_simp h47 prog_eq; simp [Store.set_def, eτ, hτ]
      · by_cases hck : c = k
        · subst hck; left; refine ⟨(s.cpu c).l "self", ?_⟩
          step_simp h47 prog_eq; simp [Store.set_def, hlc]
        · right; refine ⟨c, ?_, ?_⟩ <;> (step_simp h47 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
    · by_cases h41 : (s.cpu k).pc = 41
      · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · left; refine ⟨τ, ?_⟩; step_simp h41 prog_eq; exact hτ
        · by_cases hck : c = k
          · subst hck
            have hne : (s.cpu c).l "old" ≠ 0 := by unfold ent at hc; omega
            right; refine ⟨c, ?_, ?_⟩
            · step_simp h41 prog_eq; simp [hne, ent]
            · step_simp h41 prog_eq; simp [upd_apply, hlc]
          · right; refine ⟨c, ?_, ?_⟩ <;> (step_simp h41 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
      · by_cases h46 : (s.cpu k).pc = 46
        · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
          · left; refine ⟨τ, ?_⟩; step_simp h46 prog_eq; exact hτ
          · by_cases hck : c = k
            · subst hck; right; refine ⟨c, ?_, ?_⟩
              · step_simp h46 prog_eq; simp [ent]
              · step_simp h46 prog_eq; simp [upd_apply, hlc]
            · right; refine ⟨c, ?_, ?_⟩ <;> (step_simp h46 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
        · -- Not 41, 46, 47, 305: keepsW "on" and k is not in ent!
          by_cases hN' : 412 ≤ (s.cpu k).pc
          · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ho
          have hN : (s.cpu k).pc < 412 := by omega
          have honTbl : allPcs progL.1 412 (fun p => p == 47 || p == 305)
              (fun _ ins => execOK ins && ins.keepsW "on") = true := by decide +kernel
          have hx : ((s.cpu k).pc == 47 || (s.cpu k).pc == 305) = false := by
            simp [h47, h305]
          obtain ⟨ins, hi, hok⟩ := allPcs_get honTbl hN hx
          rw [← progL.2] at hi
          simp only [Bool.and_eq_true] at hok
          rw [step_execOK hi hok.1]
          rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
          · left; refine ⟨τ, ?_⟩; dsimp only; rw [congrFun (exec_keepsW hok.2 _ _ _) τ]; exact hτ
          · have hck : c ≠ k := fun e => by subst e; unfold ent at hc; omega
            right; refine ⟨c, ?_, ?_⟩ <;> (simp only [upd_ne _ _ _ _ hck]; assumption)

/-- **Phase B step lemma**: from any Phase B candidate `c` with `owner[l] = 0`,
any step keeping `Want s' l` produces a Phase B candidate `c'` whose rank
never rises and strictly drops if `baw s c k`. -/
theorem bcand_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hW : Want s l) (h0 : s.g "owner" l = 0) {c : Fin n} (hc : bcand s l c)
    (k : Fin n) (v : Nat) (hW' : Want (step prog s k v) l) :
    ∃ c' : Fin n, bcand (step prog s k v) l c' ∧
      brk (step prog s k v) ((step prog s k v).cpu c') ≤ brk s (s.cpu c) ∧
      (baw s c k → brk (step prog s k v) ((step prog s k v).cpu c') < brk s (s.cpu c)) := by
  have hI := inv_reach hr
  rcases hc with ⟨hcl, ha⟩ | ⟨hcl, hrel, hro⟩
  · -- Case 1: awake s.g (s.cpu c) l
    by_cases h26 : 26 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40
    · -- 26..40: rank DEPTH strictly drops under LAw c
      have hbr0 : brk s (s.cpu c) = rank DEPTH s (s.cpu c) := by unfold brk; simp [h26]
      have hbaw : baw s c k ↔ LAw c s k := by unfold baw; simp [h26]
      by_cases hck : c = k
      · subst hck
        by_cases h40 : (s.cpu c).pc = 40
        · -- at pc 40 with owner[l] = 0: CAS succeeds -> acq s' l, contradicts hW'.fresh!
          exfalso; apply hW'.fresh
          refine ⟨c, ?_, ?_, ?_⟩
          · step_simp h40 prog_eq; simp [upd_apply, hcl]
          · step_simp h40 prog_eq; simp
          · step_simp h40 prog_eq; simp [upd_apply, hcl, h0]
        · -- 26..39: stays in 26..40 and keeps "l"!
          have h2639Tbl : allPcs progL.1 412 (fun p => !rg 26 39 p)
              (fun p ins => execOK ins && ins.def? != some "l" &&
                (ins.nextPcs p).all fun q => rg 26 40 q) = true := by decide +kernel
          obtain ⟨ins, hi, ho⟩ := allPcs_get h2639Tbl (p := (s.cpu c).pc) (by omega) (by simp [rg]; omega)
          rw [← progL.2] at hi
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
          have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
          have hq' : 26 ≤ ((step prog s c v).cpu c).pc ∧ ((step prog s c v).cpu c).pc ≤ 40 := by
            rw [step_execOK hi ho.1.1]; simp only [upd_same]; simpa [rg] using hq
          have hl' : ((step prog s c v).cpu c).l "l" = l := by
            rw [step_execOK hi ho.1.1]; simp only [upd_same]
            rw [exec_frame _ _ _ _ "l" ho.1.2]; exact hcl
          have hrs := rank_step hn hr c v DEPTH c (Or.inl ⟨h26.1, by omega⟩)
          refine ⟨c, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl ⟨by omega, hq'.2⟩))⟩, ?_, ?_⟩
          · rw [hbr0]; unfold brk; simp [hq']; exact hrs.1
          · intro haw; rw [hbr0]; unfold brk; simp [hq']; exact hrs.2 (hbaw.1 haw)
      · -- k ≠ c: c stays at same pc in 26..40, rank_step applies
        have hstep := Model.step_cpu_other prog s k c v hck
        have hrs := rank_step hn hr k v DEPTH c (Or.inl ⟨h26.1, by omega⟩)
        rw [hstep] at hrs
        refine ⟨c, Or.inl ⟨by rw [hstep]; exact hcl,
          Or.inr (Or.inr (Or.inl ⟨by rw [hstep]; omega, by rw [hstep]; omega⟩))⟩, ?_, ?_⟩
        · rw [hbr0]; unfold brk; rw [hstep]; simp [h26]; exact hrs.1
        · intro haw; rw [hbr0]; unfold brk; rw [hstep]; simp [h26]; exact hrs.2 (hbaw.1 haw)
    · -- Awake outside 26..40: baw s c k ↔ k = c
      have hnotRel : ¬ (257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 361) := by
        rcases ha with h | h | h | h | h | h | h <;> omega
      have hbaw : baw s c k ↔ k = c := by unfold baw; simp [h26, hnotRel]
      by_cases hck : k = c
      · subst hck
        -- Finite PC cases for awake outside 26..40: 15..19, 21..25, 45, 237..243
        have hpcCases : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 17 ∨
            (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨
            (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 24 ∨ (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 45 ∨
            (s.cpu k).pc = 237 ∨ (s.cpu k).pc = 238 ∨ (s.cpu k).pc = 239 ∨ (s.cpu k).pc = 240 ∨
            (s.cpu k).pc = 241 ∨ (s.cpu k).pc = 242 ∨ (s.cpu k).pc = 243 := by
          rcases ha with h | h | h | h | h | h | h <;> omega
        rcases hpcCases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
            hp | hp | hp | hp | hp | hp | hp
        · -- 15 -> 16 (4 -> 3)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 16 -> 17 (3 -> 2)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 17 -> 18 (2 -> 1)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 18: owner[l] = 0 -> acq, contradicts hW'.fresh
          exfalso; apply hW'.fresh
          refine ⟨k, ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [upd_apply, hcl]
          · step_simp hp prog_eq; simp
          · step_simp hp prog_eq; simp [upd_apply, hcl, h0]
        · -- 19 (old ≠ 0) -> 22 (ACQ_SLOW + 3 -> ACQ_SLOW + 2)
          have hne : (s.cpu k).l "old" ≠ 0 := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [hne, awake, hcl]
          · step_simp hp prog_eq; simp [hne, brk, hp]
          · intro _; step_simp hp prog_eq; simp [hne, brk, hp]
        · -- 21 -> 22
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 22 -> 23
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 23 -> 24 (5) or 26 (rank DEPTH ≤ ACQ_SLOW n)
          have hslow5 : 5 < ACQ_SLOW n + 1 := by
            have := ten_ge n 1; unfold ACQ_SLOW LEND_OWN at *; omega
          by_cases hst : (s.cpu k).l "st" = 1
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hst, awake, hcl]
            · step_simp hp prog_eq; simp [hst, brk, hp]; omega
            · intro _; step_simp hp prog_eq; simp [hst, brk, hp]; omega
          · have h26' : ((step prog s k v).cpu k).pc = 26 := by
              step_simp hp prog_eq; simp [hst]
            have hle := rank_acq_le hn (hr.next k v) k (by rw [h26']; omega)
            have hbr' : brk (step prog s k v) ((step prog s k v).cpu k) =
                rank DEPTH (step prog s k v) ((step prog s k v).cpu k) := by
              unfold brk; simp [h26']
            have hbr0 : brk s (s.cpu k) = ACQ_SLOW n + 1 := by unfold brk; simp [hp]
            refine ⟨k, Or.inl ?_, by rw [hbr', hbr0]; omega, fun _ => by rw [hbr', hbr0]; omega⟩
            step_simp hp prog_eq; simp [hst, awake, hcl]
        · -- 24 -> 25 (5 -> 4)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 25 -> 243 (4 -> 3)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 45 -> 243 (4 -> 3)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 237 -> 238 (st2' = state[self] = WAKING = 3 ≠ 0, so 11 -> 5)
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
          · intro _; step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
        · -- 238: if st2 = 0 -> 239 (9 -> 8), else -> 242 (5 -> 4)
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          by_cases hs0 : (s.cpu k).l "st2" = 0
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl, hstW]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
        · -- 239 -> 240 (8 -> 7)
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 240 -> 241 (st2' = state[self] = WAKING = 3 ≠ 0, so 7 -> 6)
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
          · intro _; step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
        · -- 241 -> 238 (if st2 = 0: 10 -> 9, else: 6 -> 5)
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          by_cases hs0 : (s.cpu k).l "st2" = 0
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [awake, hcl, hstW]
            · step_simp hp prog_eq; simp [brk, hp, hs0]
            · intro _; step_simp hp prog_eq; simp [brk, hp, hs0]
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [awake, hcl, hstW]
            · step_simp hp prog_eq; simp [brk, hp, hs0]
            · intro _; step_simp hp prog_eq; simp [brk, hp, hs0]
        · -- 242 -> 243 (4 -> 3)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 243 -> 17 (3 -> 2)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
      · -- k ≠ c: c is unchanged, brk unchanged, baw false!
        have hstep := Model.step_cpu_other prog s k c v (fun e => hck e.symm)
        have ha' : awake (step prog s k v).g ((step prog s k v).cpu c) l := by
          rw [hstep]
          refine ⟨hcl, ?_⟩
          rcases ha with h | h | h | h | h | h | ⟨h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h1, h2, state_waking_other hr k c v hck h3⟩)))))
        have hbrEq : brk (step prog s k v) ((step prog s k v).cpu c) = brk s (s.cpu c) := by
          rw [hstep]
          unfold brk
          have hpc : (s.cpu c).pc = 15 ∨ (s.cpu c).pc = 16 ∨ (s.cpu c).pc = 17 ∨
              (s.cpu c).pc = 18 ∨ (s.cpu c).pc = 19 ∨ (s.cpu c).pc = 21 ∨ (s.cpu c).pc = 22 ∨
              (s.cpu c).pc = 23 ∨ (s.cpu c).pc = 24 ∨ (s.cpu c).pc = 25 ∨ (s.cpu c).pc = 45 ∨
              (s.cpu c).pc = 237 ∨ (s.cpu c).pc = 238 ∨ (s.cpu c).pc = 239 ∨ (s.cpu c).pc = 240 ∨
              (s.cpu c).pc = 241 ∨ (s.cpu c).pc = 242 ∨ (s.cpu c).pc = 243 := by
            rcases ha with h | h | h | h | h | h | h <;> omega
          rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
              hp | hp | hp | hp | hp | hp | hp <;> simp [hp]
        exact ⟨c, Or.inl ha', by rw [hbrEq]; exact Nat.le_refl _, fun haw => absurd (hbaw.1 haw) hck⟩
  · -- Case 2: relReady s (s.cpu c) l
    have hpc : 257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 361 := by unfold relActive at hrel; omega
    have hbrOf : ∀ (s1 : Sys n) (c1 : Cpu), 257 ≤ c1.pc ∧ c1.pc ≤ 361 →
        brk s1 c1 = ACQ_SLOW n + 4 + rank DEPTH s1 c1 := by
      intro s1 c1 h1; unfold brk
      simp only [show ¬ (26 ≤ c1.pc ∧ c1.pc ≤ 40) by omega,
        show c1.pc ≠ 18 by omega, show c1.pc ≠ 17 by omega,
        show ¬ (c1.pc = 16 ∨ c1.pc = 243) by omega,
        show ¬ (c1.pc = 15 ∨ c1.pc = 25 ∨ c1.pc = 45 ∨ c1.pc = 242) by omega,
        show c1.pc ≠ 24 by omega, show c1.pc ≠ 238 by omega,
        show c1.pc ≠ 241 by omega, show c1.pc ≠ 240 by omega,
        show c1.pc ≠ 239 by omega, show c1.pc ≠ 237 by omega,
        show c1.pc ≠ 23 by omega, show c1.pc ≠ 22 by omega,
        show ¬ (c1.pc = 19 ∨ c1.pc = 21) by omega, ↓reduceIte]
    have hbr0 := hbrOf s (s.cpu c) hpc
    have hbaw : baw s c k ↔ LAw c s k := by unfold baw; simp [hpc]
    have hrs := rank_step hn hr k v DEPTH c (Or.inr (Or.inr ⟨hpc.1, by omega⟩))
    by_cases hck : c = k
    · subst hck
      by_cases h361 : (s.cpu c).pc = 361
      · -- pc 361: wakes sleeper j into awake (brk ≤ 11 < ACQ_SLOW + 4)!
        have hbl := wake_finds_blocked hn hr c h361
        obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr c (by omega)
        have hpt : pT (s.cpu c) = (s.cpu c).l "t" := by unfold pT; simp [h361]
        rw [hpt] at hj
        have hjc : j ≠ c := fun e => by subst e; omega
        have hstepJ := Model.step_cpu_other prog s c j v hjc
        have hawJ : awake (step prog s c v).g ((step prog s c v).cpu j) l := by
          rw [hstepJ]
          refine ⟨hjl.trans hcl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hjp.1, hjp.2, ?_⟩)))))⟩
          step_simp h361 prog_eq
          simp [hbl, BLOCKED, Store.set_def, hI.ids j, hj, WAKING]
        have hbrJ : brk (step prog s c v) ((step prog s c v).cpu j) ≤ 11 := by
          rw [hstepJ]; unfold brk
          have : (s.cpu j).pc = 237 ∨ (s.cpu j).pc = 238 ∨ (s.cpu j).pc = 239 ∨
              (s.cpu j).pc = 240 ∨ (s.cpu j).pc = 241 := by omega
          rcases this with hp | hp | hp | hp | hp <;> simp [hp] <;> (try split) <;> omega
        have hslow : 11 < ACQ_SLOW n + 4 := by
          unfold ACQ_SLOW; have := ten_ge n 1; unfold LEND_OWN at this; omega
        exact ⟨j, Or.inl hawJ, by omega, fun _ => by omega⟩
      · -- 257..360: stays in relReady!
        have hkeep : relReady (step prog s c v) ((step prog s c v).cpu c) l := by
          by_cases h257 : (s.cpu c).pc = 257
          · have ho : owes s l := hro.resolve_right (by omega)
            have hw := owes_waiters hn hr hW.lock.1 ho
            have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
              have := (owes_lost_305 hn hr hW.lock.1 ho c v hno').1; omega
            refine ⟨by step_simp h257 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
            step_simp h257 prog_eq; simp [relActive, upd_apply, hcl, hw]
          · by_cases h258 : (s.cpu c).pc = 258
            · have ho : owes s l := hro.resolve_right (by omega)
              have hw : (s.cpu c).l "w" ≠ 0 := by unfold relActive at hrel; omega
              have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                have := (owes_lost_305 hn hr hW.lock.1 ho c v hno').1; omega
              refine ⟨by step_simp h258 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
              step_simp h258 prog_eq; simp [hw, relActive]
            · by_cases h285 : (s.cpu c).pc = 285
              · have ho : owes s l := hro.resolve_right (by omega)
                have hlts := owes_lts hn hr hW.lock.1 (by omega) hcl ho
                have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                  have := (owes_lost_305 hn hr hW.lock.1 ho c v hno').1; omega
                refine ⟨by step_simp h285 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
                step_simp h285 prog_eq; simp [relActive, upd_apply, hcl, hlts]
              · by_cases h286 : (s.cpu c).pc = 286
                · have htq : (s.cpu c).l "tq" ≠ 0 := by unfold relActive at hrel; omega
                  refine ⟨by step_simp h286 prog_eq; simp [upd_apply, hcl], ?_, Or.inr (by step_simp h286 prog_eq; simp [htq])⟩
                  step_simp h286 prog_eq; simp [htq, relActive]
                · -- 261..284 or 289..360
                  have hrelTbl : allPcs progL.1 412 (fun p => !(rg 261 284 p || rg 289 360 p))
                      (fun p ins => execOK ins && ins.def? != some "l" &&
                        (ins.nextPcs p).all fun q =>
                          (if rg 261 284 p then rg 261 285 q else rg 289 361 q)) = true := by
                    decide +kernel
                  have hin : (rg 261 284 (s.cpu c).pc || rg 289 360 (s.cpu c).pc) = true := by
                    unfold relActive at hrel
                    simp only [rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
                  obtain ⟨ins, hi, ho⟩ := allPcs_get hrelTbl (p := (s.cpu c).pc) (by omega) (by simp [hin])
                  rw [← progL.2] at hi
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
                  have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
                  rw [step_execOK hi ho.1.1]
                  simp only [upd_same]
                  have hl' : (execInstr s.g (s.cpu c) v ins).2.l "l" = l := by
                    rw [exec_frame _ _ _ _ "l" ho.1.2]; exact hcl
                  by_cases h284 : (s.cpu c).pc ≤ 284
                  · have h261 : 261 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 284 := by
                      unfold relActive at hrel; omega
                    have hq' : 261 ≤ (execInstr s.g (s.cpu c) v ins).2.pc ∧
                        (execInstr s.g (s.cpu c) v ins).2.pc ≤ 285 := by
                      simp only [eq_true h261, ↓reduceIte, rg, Bool.and_eq_true, decide_eq_true_eq] at hq
                      exact hq
                    have ho0 : owes s l := hro.resolve_right (by omega)
                    have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                      have := (owes_lost_305 hn hr hW.lock.1 ho0 c v hno').1; omega
                    rw [step_execOK hi ho.1.1] at ho'
                    exact ⟨hl', Or.inr (Or.inr (Or.inl hq')), Or.inl ho'⟩
                  · have h261 : ¬ (261 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 284) := by omega
                    have hq' : 289 ≤ (execInstr s.g (s.cpu c) v ins).2.pc ∧
                        (execInstr s.g (s.cpu c) v ins).2.pc ≤ 361 := by
                      simp only [eq_false h261, ↓reduceIte, rg, Bool.and_eq_true, decide_eq_true_eq] at hq
                      exact hq
                    exact ⟨hl', Or.inr (Or.inr (Or.inr (Or.inr hq'))), Or.inr hq'.1⟩
        have hpc' : 257 ≤ ((step prog s c v).cpu c).pc ∧ ((step prog s c v).cpu c).pc ≤ 361 := by
          have := hkeep.2.1; unfold relActive at this; omega
        refine ⟨c, Or.inr hkeep, ?_, ?_⟩
        · rw [hbr0, hbrOf _ _ hpc']; omega
        · intro haw; rw [hbr0, hbrOf _ _ hpc']; have := hrs.2 (hbaw.1 haw); omega
    · -- k ≠ c: either c stays in relReady, or k at 305 cleared the last owes on l!
      have hstepC := Model.step_cpu_other prog s k c v hck
      by_cases hro' : owes (step prog s k v) l ∨ 289 ≤ (s.cpu c).pc
      · refine ⟨c, Or.inr ⟨by rw [hstepC]; exact hcl, by rw [hstepC]; exact hrel, by rw [hstepC]; exact hro'⟩, ?_, ?_⟩
        · rw [hbr0, hbrOf _ _ (by rw [hstepC]; exact hpc)]; omega
        · intro haw; rw [hbr0, hbrOf _ _ (by rw [hstepC]; exact hpc)]
          have := hrs.2 (hbaw.1 haw); omega
      · -- ¬ owes s' l and c.pc < 289: k MUST be at 305 on l, and brk s' k < brk s c!
        have ho : owes s l := hro.resolve_right (by omega)
        have hno' : ¬ owes (step prog s k v) l := fun h => hro' (Or.inl h)
        obtain ⟨h305, hkl⟩ := owes_lost_305 hn hr hW.lock.1 ho k v hno'
        have hk306 : ((step prog s k v).cpu k).pc = 306 := by step_simp h305 prog_eq; simp
        have hkl' : ((step prog s k v).cpu k).l "l" = l := by
          step_simp h305 prog_eq; simp [upd_apply, hkl]
        have hrrK : relReady (step prog s k v) ((step prog s k v).cpu k) l :=
          ⟨hkl', Or.inr (Or.inr (Or.inr (Or.inr (by rw [hk306]; omega)))), Or.inr (by rw [hk306]; omega)⟩
        have hbrK : brk (step prog s k v) ((step prog s k v).cpu k) =
            ACQ_SLOW n + 4 + rank DEPTH (step prog s k v) ((step prog s k v).cpu k) :=
          hbrOf _ _ (by rw [hk306]; omega)
        -- Chain exclusion: k holds relP on l, so c ≠ k cannot be in relP (274..369); thus c ≤ 273!
        have hc273 : (s.cpu c).pc ≤ 273 := by
          refine Classical.byContradiction fun h274 => ?_
          have hcH : Holds (s.cpu c) (s.g "cls" l + 1) := by
            rw [← hcl]; exact relHolds hI (by unfold relP; omega)
          have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
            rw [← hkl]; exact relHolds hI (by unfold relP; omega)
          exact hck (hI.chains.one c k _ hcH hkH)
        -- Show rank DEPTH s' k < rank DEPTH s c!
        have hlt : rank DEPTH (step prog s k v) ((step prog s k v).cpu k) <
            rank DEPTH s (s.cpu c) := by
          have hkDrop : rank DEPTH (step prog s k v) ((step prog s k v).cpu k) <
              rank DEPTH s (s.cpu k) :=
            (rank_step hn hr k v DEPTH k (Or.inr (Or.inr (by omega)))).2
              ((pop_awaits k k (by unfold relP; omega)).2 rfl)
          by_cases hc268 : (s.cpu c).pc ≤ 268
          · -- c in 257..268: own c ≥ tPre = LEND_WAIT n (cls[l]+1) ≥ 2 * LEND_OWN > LEND_POP ≥ rank s' k
            have hPOP : rank DEPTH (step prog s k v) ((step prog s k v).cpu k) ≤ LEND_POP := by
              have hnu : ¬ unserved (step prog s k v).g ((step prog s k v).cpu k) := fun u => by
                have := u.1; unfold waitP at this; rw [hk306] at this; omega
              rw [rank_served hnu]
              exact own_pop_le (ple_reach (hr.next k v)) k (by unfold relP; rw [hk306]; omega)
            have hn2 : 2 ≤ n := by
              have h1 := c.isLt; have h2 := k.isLt
              have hne : c.val ≠ k.val := fun e => hck (Fin.ext e)
              omega
            have hnuC : ¬ unserved s.g (s.cpu c) := fun u => by
              have := u.1; unfold waitP at this; omega
            have hkP : kP (s.cpu c).pc = 1 := by unfold kP; split <;> omega
            have hge : LEND_WAIT n (s.g "cls" l + 1) ≤ rank DEPTH s (s.cpu c) := by
              rw [rank_served hnuC, own_busy (Or.inr (Or.inr ⟨hpc.1, by omega⟩))]
              unfold dyn; rw [hkP, tPre_one, hcl]; omega
            have hten := ten_ge n (s.g "cls" l + 1)
            have hmul : 2 * LEND_OWN ≤ LEND_WAIT n (s.g "cls" l + 1) := by
              unfold LEND_WAIT
              exact Nat.le_trans (Nat.mul_le_mul_right _ hn2) (Nat.mul_le_mul_left _ hten)
            have hNP : LEND_POP = 320 := by decide
            unfold LEND_OWN at hmul; rw [hNP] at hPOP
            omega
          · -- c in 269..273: waitP on wch c = cls[l]+1 which k holds!
            have hwC : waitP (s.cpu c).pc := by unfold waitP; omega
            have hwc : wch (s.cpu c) = s.g "cls" l + 1 := by
              rw [wch_own (by unfold hopP; omega), (hI.cpu c).chB (Or.inr (by omega)),
                (hI.cpu c).ocK (Or.inr (by omega)), hcl]
            have hkH : Holds (s.cpu k) (wch (s.cpu c)) := by
              rw [hwc, ← hkl]; exact relHolds hI (by unfold relP; omega)
            have huC : unserved s.g (s.cpu c) :=
              ⟨hwC, (hI.chains.tkNot k c (wch (s.cpu c)) hkH hwC rfl).symm⟩
            have hnhopK : ¬ holdsHop (s.cpu k) (wch (s.cpu c)) := fun h => by
              rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩
              · unfold hopNewP at h1; omega
              · unfold hopOldP at h1; omega
            have hnuK : ¬ unserved s.g (s.cpu k) := fun u => by
              have := u.1; unfold waitP at this; omega
            have hcostK : cost n s.g (rank NCLASS s) (wch (s.cpu c)) ((s.cpu c).l "tk") (s.cpu k) =
                rank DEPTH s (s.cpu k) := by
              unfold cost
              simp only [hkH, hnhopK, ↓reduceIte]
              show rank NCLASS s (s.cpu k) = rank (NCLASS + 1) s (s.cpu k)
              rw [rank_succ]; simp only [hnuK, ↓reduceIte, Nat.add_zero]
              -- rank NCLASS = own since NCLASS = 3 = 2 + 1 and ¬ unserved!
              change rank 3 s (s.cpu k) = own n s (s.cpu k)
              rw [rank_succ]; simp only [hnuK, ↓reduceIte, Nat.add_zero]
            have hsumGe := cpuSum_ge s.cpu (cost n s.g (rank NCLASS s) (wch (s.cpu c)) ((s.cpu c).l "tk")) k
            rw [hcostK] at hsumGe
            have hrC : rank DEPTH s (s.cpu c) = own n s (s.cpu c) +
                cpuSum s.cpu (cost n s.g (rank NCLASS s) (wch (s.cpu c)) ((s.cpu c).l "tk")) := by
              show rank (NCLASS + 1) s (s.cpu c) = _
              rw [rank_succ]; simp only [huC, ↓reduceIte]
            omega
        exact ⟨k, Or.inr hrrK, by rw [hbr0, hbrK]; omega, fun _ => by rw [hbr0, hbrK]; omega⟩

/-! ## Section 5: Phase A (`owner[l] = h.val + 1`) — unwinding held lock stack -/

instance (c : Cpu) : Decidable (pushing c) := by unfold pushing; infer_instance

/-- The active top lock of a holder CPU `c`:
- during `pushing` (`19/41 ∧ old = 0`, `20`, `42..44`, `244..245`): `c.l "l"` (just won),
- at `372` (between `puts[l] += 2` and `top := nb`): `c.l "nb"`,
- everywhere else: `c.l "top"`. -/
def topOf (c : Cpu) : Nat :=
  if pushing c then c.l "l" else if c.pc = 372 then c.l "nb" else c.l "top"

/-- Height of holder `h`'s active stack top above lock `l` (in `0..NCLASS-1`). -/
def ht (s : Sys n) (h : Fin n) (l : Nat) : Nat :=
  s.g "cls" (topOf (s.cpu h)) - s.g "cls" l

/-- Pure PC offset for `holdStepRank` (always in `1..24`). -/
def hsrBase (p : Nat) : Nat :=
  if p = 255 then 1
  else if p = 254 then 2
  else if p = 252 then 3
  else if p = 251 then 4
  else if p = 7 then 5
  else if p = 6 then 6
  else if p = 5 then 7
  else if p = 411 then 8
  else if p = 250 ∨ p = 378 ∨ p = 383 ∨ p = 397 ∨ p = 410 then 9
  else if p = 249 ∨ p = 253 ∨ p = 375 ∨ p = 377 ∨ p = 409 then 10
  else if p = 247 ∨ p = 248 ∨ p = 374 ∨ p = 376 ∨ p = 408 then 11
  else if p = 246 ∨ p = 373 ∨ p = 407 then 12
  else if p = 245 ∨ p = 372 ∨ p = 406 then 13
  else if p = 244 ∨ p = 405 then 14
  else if p = 20 ∨ p = 44 ∨ p = 404 then 15
  else if p = 19 ∨ p = 43 ∨ p = 403 then 16
  else if p = 42 ∨ p = 402 then 17
  else if p = 41 ∨ p = 401 then 18
  else if p = 400 then 19
  else if p = 399 then 20
  else if p = 398 then 21
  else if p = 385 then 22
  else if p = 384 then 23
  else if p = 382 then 9
  else if p = 381 then 10
  else if p = 380 then 11
  else if p = 379 then 24
  else 1

theorem hsrBase_bd (p : Nat) : 1 ≤ hsrBase p ∧ hsrBase p ≤ 24 := by
  by_cases h412 : p < 412
  · have hdec : (List.range 412).all (fun q => decide (1 ≤ hsrBase q ∧ hsrBase q ≤ 24)) = true := by
      decide +kernel
    simpa using List.all_eq_true.1 hdec p (List.mem_range.2 h412)
  · have heq : hsrBase p = 1 := by
      unfold hsrBase
      repeat (rw [ite_eq_right (by omega)])
    omega

/-- Step rank for holder `h` outside `257..371` (`≤ HOLD_STEP S D = S + D + 24`). -/
def holdStepRank (S D : Nat) (c : Cpu) : Nat :=
  if c.pc = 256 then 1
  else if c.pc = 380 ∨ c.pc = 381 ∨ c.pc = 382 ∨ c.pc = 379 then S + D + hsrBase c.pc
  else S + hsrBase c.pc

/-- Total Phase A rank of holder `h` for lock `l`. -/
noncomputable def holdRk (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) : Nat :=
  let c := s.cpu h
  if 257 ≤ c.pc ∧ c.pc ≤ 369 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D +
      (rank DEPTH s c + 3)
  else if c.pc = 370 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + 2
  else if c.pc = 371 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + 1
  else
    PHASE_B_MAX n + ht s h l * (HOLD_STEP S D + REL_TAIL n) + holdStepRank S D c

/-- Awaited CPU for Phase A holder `h`. -/
def holdAw (s : Sys n) (h m : Fin n) : Prop :=
  if 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369 then LAw h s m else m = h

theorem holdRk_rel (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n)
    (hp : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + (rank DEPTH s (s.cpu h) + 3) := by
  unfold holdRk; dsimp only; simp only [eq_true hp, ↓reduceIte]

theorem holdRk_370 (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) (hp : (s.cpu h).pc = 370) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + 2 := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) by omega),
    eq_true hp, ↓reduceIte]

theorem holdRk_371 (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) (hp : (s.cpu h).pc = 371) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + 1 := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) by omega),
    eq_false (show (s.cpu h).pc ≠ 370 by omega), eq_true hp, ↓reduceIte]

theorem holdRk_step (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n)
    (hp : ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 371)) :
    holdRk S D s l h = PHASE_B_MAX n + ht s h l * (HOLD_STEP S D + REL_TAIL n) +
      holdStepRank S D (s.cpu h) := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) by omega),
    eq_false (show (s.cpu h).pc ≠ 370 by omega),
    eq_false (show (s.cpu h).pc ≠ 371 by omega), ↓reduceIte]

theorem holdStepRank_bd (S D : Nat) (c : Cpu) :
    0 < holdStepRank S D c ∧ holdStepRank S D c ≤ HOLD_STEP S D := by
  have hb := hsrBase_bd c.pc
  unfold holdStepRank HOLD_STEP
  split
  · exact ⟨by omega, by omega⟩
  · split <;> exact ⟨by omega, by omega⟩

/-- Key properties of a holder `h` of lock `l` under `NoNest s l`:
1. `l` is alive (`cls[l] < NCLASS`),
2. `topOf (s.cpu h)` is alive (`cls[topOf] < NCLASS`),
3. `cls[l] ≤ cls[topOf]` (and strictly `<` when `257 ≤ pc ≤ 371`),
4. `h` is never in `0..4`, `386..396`, or `8..243 \ pushing`. -/
theorem holder_props (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (hnn : NoNest s l) :
    s.g "gets" l % 2 = 0 ∧
    s.g "gets" (topOf (s.cpu h)) % 2 = 0 ∧
    s.g "cls" l ≤ s.g "cls" (topOf (s.cpu h)) ∧
    s.g "cls" (topOf (s.cpu h)) < NCLASS ∧
    (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 371 → s.g "cls" l < s.g "cls" (topOf (s.cpu h))) ∧
    ¬ ((s.cpu h).pc ≤ 4 ∨ (386 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 396)) := by
  have hI := inv_reach hr
  have hC := hI.cpu h
  have hid := hI.ids h
  have ho' : s.g "owner" l = (s.cpu h).id + 1 := by rw [hid]; exact ho
  have halL : s.g "gets" l % 2 = 0 := owned_alive hI (by omega)
  have hnotIR : ¬ ((s.cpu h).pc ≤ 4 ∨ (386 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 396)) := fun hir => by
    have htz := top_zero_ir hr h hir
    have htop := (hC.ownsA (by rcases hir with h1 | h1 <;> omega) l ho').1
    exact htop htz
  have hnotNest := hnn h ho
  have htopAlive : s.g "gets" (topOf (s.cpu h)) % 2 = 0 ∧
      s.g "cls" l ≤ s.g "cls" (topOf (s.cpu h)) ∧
      (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 371 → s.g "cls" l < s.g "cls" (topOf (s.cpu h))) := by
    by_cases hp : pushing (s.cpu h)
    · have htopEq : topOf (s.cpu h) = (s.cpu h).l "l" := by unfold topOf; simp [hp]
      rw [htopEq]
      have hwon : s.g "owner" ((s.cpu h).l "l") = (s.cpu h).id + 1 := by
        rcases hp with ⟨h1, h2⟩ | h1 | h1 | h1 | h1
        · exact hC.wonB h1 h2
        · exact hC.wonA (Or.inl h1)
        · exact hC.wonA (Or.inr (Or.inl h1))
        · exact hC.wonA (Or.inr (Or.inr (Or.inl h1)))
        · exact hC.wonA (Or.inr (Or.inr (Or.inr h1)))
      have halT := owned_alive hI (by rw [hwon]; omega)
      have hle : s.g "cls" l ≤ s.g "cls" ((s.cpu h).l "l") := by
        rcases hC.ownsB (by unfold pushing at hp; omega) l ho' with rfl | ⟨ht0, hle1, _⟩
        · exact Nat.le_refl _
        · have hnc := hC.ncK (by unfold pushing at hp; omega)
          have hlab := hC.lAbove (by unfold pushing at hp; omega)
          have htc := (hC.tcK (by unfold pushing at hp; omega)).2 ht0
          omega
      exact ⟨halT, hle, fun h257 => by unfold pushing at hp; omega⟩
    · by_cases h372 : (s.cpu h).pc = 372
      · have htopEq : topOf (s.cpu h) = (s.cpu h).l "nb" := by unfold topOf; simp [hp, h372]
        rw [htopEq]
        obtain ⟨_, hnbO, hnbA⟩ := hC.nbOwn (by omega)
        obtain ⟨hnb0, hle, _⟩ := hnbA l ho'
        exact ⟨owned_alive hI (by rw [hnbO hnb0]; omega), hle, fun h257 => by omega⟩
      · have htopEq : topOf (s.cpu h) = (s.cpu h).l "top" := by unfold topOf; simp [hp, h372]
        rw [htopEq]
        have hpcA : (s.cpu h).pc ≤ 18 ∨ (21 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 40) ∨
            (45 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 243) ∨
            (246 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 371) ∨ 373 ≤ (s.cpu h).pc := by
          unfold pushing at hp hnotNest; omega
        obtain ⟨ht0, hle, heq⟩ := hC.ownsA hpcA l ho'
        by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 371
        · have hrelL := hC.relL (by omega)
          have hgave := hC.gave (by omega)
          have halT : s.g "gets" ((s.cpu h).l "top") % 2 = 0 := by
            rw [← hrelL.1]; exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h257))))))
          have hlt : s.g "cls" l < s.g "cls" ((s.cpu h).l "top") := by
            by_cases e : s.g "cls" l = s.g "cls" ((s.cpu h).l "top")
            · have el := heq e; rw [hrelL.1, ← el] at hgave; exact absurd ho' hgave
            · omega
          exact ⟨halT, hle, fun _ => hlt⟩
        · have halT : s.g "gets" ((s.cpu h).l "top") % 2 = 0 := by
            by_cases h373 : 373 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 377
            · have htopNb := hC.nbTop h373
              have hnbO := (hC.nbOwn (by omega)).2.1 (by rw [← htopNb]; exact ht0)
              exact owned_alive hI (by rw [htopNb, hnbO]; omega)
            · exact owned_alive hI (by rw [hC.topOwned (by omega) ht0]; omega)
          exact ⟨halT, hle, fun h => absurd h h257⟩
  exact ⟨halL, htopAlive.1, htopAlive.2.1, hI.life.clsB _ htopAlive.1, htopAlive.2.2, hnotIR⟩

/-- `holdRk` is strictly above `PHASE_B_MAX n` and within `ACQ_MAX n S D`. -/
theorem holdRk_bd (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat} {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (hnn : NoNest s l) :
    PHASE_B_MAX n < holdRk S D s l h ∧ holdRk S D s l h ≤ ACQ_MAX n S D := by
  obtain ⟨_, _, _, hclsT, hlt, _⟩ := holder_props hr ho hnn
  have hht : ht s h l ≤ NCLASS - 1 := by unfold ht NCLASS at *; omega
  have hhs := holdStepRank_bd S D (s.cpu h)
  have htot : ∀ k, 1 ≤ k → k ≤ NCLASS - 1 →
      (k - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + REL_TAIL n ≤
        (NCLASS - 1) * (HOLD_STEP S D + REL_TAIL n) := by
    intro k hk1 hk2
    have h1 : (k - 1 + 1) * (HOLD_STEP S D + REL_TAIL n) =
        (k - 1) * (HOLD_STEP S D + REL_TAIL n) + (HOLD_STEP S D + REL_TAIL n) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [show k - 1 + 1 = k by omega] at h1
    have h2 := Nat.mul_le_mul_right (HOLD_STEP S D + REL_TAIL n) hk2
    omega
  unfold ACQ_MAX
  by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369
  · rw [holdRk_rel S D s l h h257]
    have hrel := rank_rel_le hn hr h h257
    have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu h).l "l") + 1) (by omega)
    have hrel' : rank DEPTH s (s.cpu h) + 3 ≤ REL_TAIL n := by unfold REL_TAIL; omega
    have hht1 : 1 ≤ ht s h l := by have := hlt ⟨h257.1, by omega⟩; unfold ht; omega
    have hle := htot (ht s h l) hht1 hht
    exact ⟨by omega, by omega⟩
  · by_cases h370 : (s.cpu h).pc = 370
    · rw [holdRk_370 S D s l h h370]
      have hrt : 2 ≤ REL_TAIL n := by unfold REL_TAIL; omega
      have hht1 : 1 ≤ ht s h l := by have := hlt (by omega); unfold ht; omega
      have hle := htot (ht s h l) hht1 hht
      exact ⟨by omega, by omega⟩
    · by_cases h371 : (s.cpu h).pc = 371
      · rw [holdRk_371 S D s l h h371]
        have hrt : 1 ≤ REL_TAIL n := by unfold REL_TAIL; omega
        have hht1 : 1 ≤ ht s h l := by have := hlt (by omega); unfold ht; omega
        have hle := htot (ht s h l) hht1 hht
        exact ⟨by omega, by omega⟩
      · rw [holdRk_step S D s l h (by omega)]
        have hmul : ht s h l * (HOLD_STEP S D + REL_TAIL n) ≤
            (NCLASS - 1) * (HOLD_STEP S D + REL_TAIL n) :=
          Nat.mul_le_mul_right _ hht
        exact ⟨by omega, by omega⟩

/-- Helper: a step by `k` never modifies `cls[y]` of any alive lock `y`. -/
theorem alive_keeps_cls (hI : Inv s) (k : Fin n) (v : Nat) {y : Nat}
    (hal : s.g "gets" y % 2 = 0) : (step prog s k v).g "cls" y = s.g "cls" y := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
  have hN : (s.cpu k).pc < 412 := by omega
  have hclsTbl : allPcs progL.1 412 (fun p => p == 404 || p == 408)
      (fun _ ins => execOK ins && ins.keepsW "cls") = true := by decide +kernel
  cases hx : ((s.cpu k).pc == 404 || (s.cpu k).pc == 408) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get hclsTbl hN hx
    rw [← progL.2] at hi; simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]; exact congrFun (exec_keepsW ho.2 _ _ _) y
  | true =>
    have hx' : (s.cpu k).pc = 404 ∨ (s.cpu k).pc = 408 := by simpa [Bool.or_eq_true, beq_iff_eq] using hx
    rcases hx' with hp | hp
    · have hdead := ((hI.cpu k).retB (by omega)).1
      have hne : y ≠ (s.cpu k).l "rl" := fun e => by rw [← e] at hdead; omega
      step_simp hp prog_eq; simp [Store.set_def, hne]
    · have hdead := ((hI.cpu k).retB (by omega)).1
      have hne : y ≠ (s.cpu k).l "rl" := fun e => by rw [← e] at hdead; omega
      step_simp hp prog_eq; simp [Store.set_def, hne]

/-- Helper: a step by `k ≠ h` never changes `owner[l]` when `owner[l] = h.val + 1`. -/
theorem owner_other_held (hr : Reach prog (init n) s) {l : Nat} {h k : Fin n} (v : Nat)
    (ho : s.g "owner" l = h.val + 1) (hkh : k ≠ h) :
    (step prog s k v).g "owner" l = h.val + 1 := by
  have hI := inv_reach hr
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ho
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : ((s.cpu k).pc == 18 || (s.cpu k).pc == 40 || (s.cpu k).pc == 256) with
  | false =>
    obtain ⟨ins, hi, hok⟩ := allPcs_get tblOwnW hN hx
    rw [← progL.2] at hi; simp only [ownW, Bool.and_eq_true] at hok
    rw [step_execOK hi hok.1]; dsimp only
    rw [congrFun (exec_keepsW hok.2 _ _ _) l]; exact ho
  | true =>
    have hx' : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 256 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp
    · by_cases el : (s.cpu k).l "l" = l
      · step_simp hp prog_eq; simp [el, ho]
      · step_simp hp prog_eq; by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>
          simp [h0, Store.set_def, Ne.symm el, ho]
    · by_cases el : (s.cpu k).l "l" = l
      · step_simp hp prog_eq; simp [el, ho]
      · step_simp hp prog_eq; by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>
          simp [h0, Store.set_def, Ne.symm el, ho]
    · have hne : (s.cpu k).l "l" ≠ l := fun el => by
        have hownK := release_by_owner hr k hp
        rw [el, ho] at hownK; exact hkh (Fin.ext (by omega))
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, ho]

/-- Decidable check for every non-release holder step (outside `7, 19, 41, 245, 251, 252, 255,
256, 372, 379, 382, 385` and outside `257..371, 0..4, 8..243\pushing, 386..396`):
`holdStepRank S D` strictly drops and `topOf` (`top`) is unchanged and `owner` is untouched. -/
private def hsrConst (p : Nat) : Nat :=
  if p = 256 then 1 else if p = 255 then 2 else if p = 254 then 3 else if p = 252 then 4
  else if p = 251 then 5 else if p = 7 then 6 else if p = 6 then 7 else if p = 5 then 8
  else if p = 411 then 9
  else if p = 250 ∨ p = 378 ∨ p = 383 ∨ p = 397 ∨ p = 410 then 10
  else if p = 249 ∨ p = 253 ∨ p = 375 ∨ p = 377 ∨ p = 409 then 11
  else if p = 247 ∨ p = 248 ∨ p = 374 ∨ p = 376 ∨ p = 408 then 12
  else if p = 246 ∨ p = 373 ∨ p = 407 then 13
  else if p = 245 ∨ p = 372 ∨ p = 406 then 14
  else if p = 244 ∨ p = 405 then 15
  else if p = 20 ∨ p = 44 ∨ p = 404 then 16
  else if p = 19 ∨ p = 43 ∨ p = 403 then 17
  else if p = 42 ∨ p = 402 then 18
  else if p = 41 ∨ p = 401 then 19
  else if p = 400 then 20 else if p = 399 then 21 else if p = 398 then 22
  else if p = 385 then 23 else if p = 384 then 24
  else if p = 382 then 100 else if p = 381 then 101 else if p = 380 then 102 else 115

private def holdPlainP (p : Nat) : Bool :=
  p == 6 || p == 20 || p == 42 || p == 43 || p == 44 || p == 244 ||
  rg 246 250 p || p == 253 || rg 373 378 p ||
  p == 380 || p == 381 || p == 383 || p == 384 || rg 397 411 p

private def holdPlainOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner" &&
  ins.def? != some "top" && ins.def? != some "l" && ins.def? != some "nb" &&
  (ins.nextPcs p).all fun q =>
    !rg 257 371 q && q != 372 &&
    ((p == 20 || p == 42 || p == 43 || p == 44 || p == 244) ==
      (q == 20 || q == 42 || q == 43 || q == 44 || q == 244 || q == 245)) &&
    decide (hsrConst q < hsrConst p)

set_option maxRecDepth 100000 in
private theorem tblHoldPlain :
    allPcs progL.1 412 (fun p => !holdPlainP p) holdPlainOK = true := by
  decide +kernel

private theorem tblHoldHsr :
    (List.range 412).all (fun p0 => !holdPlainP p0 ||
      match progL.1[p0]? with
      | some ins => (ins.nextPcs p0).all fun q0 =>
          decide (holdStepRank 1 1 { pc := q0, id := 0, l := fun _ => 0 } <
            holdStepRank 1 1 { pc := p0, id := 0, l := fun _ => 0 }) &&
          ((p0 == 380 || p0 == 381) == (q0 == 381 || q0 == 382)) &&
          q0 != 256 && q0 != 379 && q0 != 380 && q0 != 19 && q0 != 41
      | none => false) = true := by decide +kernel

private theorem holdStepRank_lt_of_const {S D : Nat}
    {p q : Nat} (hp : holdPlainP p = true)
    (hnext : q ∈ match progL.1[p]? with | some ins => ins.nextPcs p | none => [])
    {c c' : Cpu} (ep : c.pc = p) (eq : c'.pc = q) :
    holdStepRank S D c' < holdStepRank S D c := by
  have hltp : p < 412 := by
    simp only [holdPlainP, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    omega
  have hd := List.all_eq_true.1 tblHoldHsr p (List.mem_range.2 hltp)
  simp only [hp, Bool.not_true, Bool.false_or] at hd
  cases hget : progL.1[p]? with
  | none => simp [hget] at hnext
  | some ins =>
    rw [hget] at hd hnext
    have hq := List.all_eq_true.1 hd q hnext
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hq
    have hlin : ∀ (S0 D0 : Nat) (x : Cpu),
        holdStepRank S0 D0 x =
          (if x.pc = 256 then 1 else
           if x.pc = 380 ∨ x.pc = 381 ∨ x.pc = 382 ∨ x.pc = 379 then
             S0 + D0 + (holdStepRank 1 1 x - 2)
           else S0 + (holdStepRank 1 1 x - 1)) := by
      intro S0 D0 x
      unfold holdStepRank
      by_cases h256 : x.pc = 256
      · simp [h256]
      · simp only [h256, ↓reduceIte]
        by_cases hD : x.pc = 380 ∨ x.pc = 381 ∨ x.pc = 382 ∨ x.pc = 379
        · simp only [eq_true hD, ↓reduceIte]; omega
        · simp only [eq_false hD, ↓reduceIte]; omega
    have hne256p : p ≠ 256 := by simp [holdPlainP, rg] at hp; omega
    have hne379p : p ≠ 379 ∧ p ≠ 382 := by simp [holdPlainP, rg] at hp; omega
    have hne256q : q ≠ 256 := hq.1.1.1.1.2
    have hne379q : q ≠ 379 ∧ q ≠ 380 := ⟨hq.1.1.1.2, hq.1.1.2⟩
    have h11p : holdStepRank 1 1 c = holdStepRank 1 1 { pc := p, id := 0, l := fun _ => 0 } := by
      unfold holdStepRank; rw [ep]
    have h11q : holdStepRank 1 1 c' = holdStepRank 1 1 { pc := q, id := 0, l := fun _ => 0 } := by
      unfold holdStepRank; rw [eq]
    rw [hlin S D c', hlin S D c, ep, eq]
    simp only [hne256p, hne256q, ↓reduceIte, h11p, h11q]
    have hge2 : ∀ x : Cpu, x.pc = 380 ∨ x.pc = 381 ∨ x.pc = 382 ∨ x.pc = 379 →
        2 ≤ holdStepRank 1 1 x := by
      intro x hx; unfold holdStepRank; rcases hx with h | h | h | h <;> simp [h]
    have hge1 : ∀ x : Cpu, 1 ≤ holdStepRank 1 1 x := fun x => (holdStepRank_bd 1 1 x).1
    by_cases hD1 : p = 380 ∨ p = 381
    · have hD2 : q = 381 ∨ q = 382 := by
        have h1 : (p == 380 || p == 381) = true := by simp [hD1]
        have h2 : (q == 381 || q == 382) = true := by rw [← hq.1.1.1.1.1.2, h1]
        simpa [Bool.or_eq_true, beq_iff_eq] using h2
      have h1 : p = 380 ∨ p = 381 ∨ p = 382 ∨ p = 379 := by omega
      have h2 : q = 380 ∨ q = 381 ∨ q = 382 ∨ q = 379 := by omega
      simp only [h1, h2, ↓reduceIte]
      have := hge2 { pc := p, id := 0, l := fun _ => 0 } h1
      have := hge2 { pc := q, id := 0, l := fun _ => 0 } h2
      have := hq.1.1.1.1.1.1; omega
    · have hD2 : ¬ (q = 381 ∨ q = 382) := fun h => hD1 (by
        have h2 : (q == 381 || q == 382) = true := by simp [h]
        have h1 : (p == 380 || p == 381) = true := by rw [hq.1.1.1.1.1.2, h2]
        simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      have h1 : ¬ (p = 380 ∨ p = 381 ∨ p = 382 ∨ p = 379) := by omega
      have h2 : ¬ (q = 380 ∨ q = 381 ∨ q = 382 ∨ q = 379) := by omega
      simp only [h1, h2, ↓reduceIte]
      have := hge1 { pc := p, id := 0, l := fun _ => 0 }
      have := hge1 { pc := q, id := 0, l := fun _ => 0 }
      have := hq.1.1.1.1.1.1; omega

/-- Every reachable CPU PC is `< 412` (the only target `412` is the dead branch of `5: br tt 412`). -/
theorem pc_lt_412 (hr : Reach prog (init n) s) (c : Fin n) : (s.cpu c).pc < 412 := by
  have htbl : allPcs progL.1 412 (fun p => p == 5)
      (fun p ins => execOK ins && (ins.nextPcs p).all fun q => decide (q < 412)) = true := by
    decide +kernel
  induction hr generalizing c with
  | refl => simp [init]
  | @next s' k v hr ih =>
    by_cases hck : c = k
    · subst hck
      have hN := ih c
      by_cases h5 : (s'.cpu c).pc = 5
      · step_simp h5 prog_eq; simp
      · obtain ⟨ins, hi, ho⟩ := allPcs_get htbl hN (by simp [h5])
        rw [← progL.2] at hi
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
        rw [step_execOK hi ho.1]; simp only [upd_same]
        exact ho.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
    · rw [step_other k c v hck]; exact ih c

/-- **Phase A step lemma**: from holder `h` of `l` under `Want s l`, any step keeping
`Want s' l` either keeps `h` as holder with non-increasing `holdRk` (strictly dropping
under `holdAw s h k`), or clears `owner[l]` to `0` (entering Phase B with strictly smaller rank). -/
theorem hold_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {S D : Nat}
    (hS : 0 < S) (hD : 0 < D) {l : Nat} (hW : Want s l) {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (k : Fin n) (v : Nat)
    (hW' : Want (step prog s k v) l) :
    ((step prog s k v).g "owner" l = h.val + 1 ∧
      holdRk S D (step prog s k v) l h ≤ holdRk S D s l h ∧
      (holdAw s h k → holdRk S D (step prog s k v) l h < holdRk S D s l h)) ∨
    ((step prog s k v).g "owner" l = 0 ∧
      ∃ c' : Fin n, bcand (step prog s k v) l c' ∧
        brk (step prog s k v) ((step prog s k v).cpu c') < holdRk S D s l h) := by
  have hI := inv_reach hr
  obtain ⟨halL, halT, hleCls, hclsT, hlt257, hnotIR⟩ := holder_props hr ho hW.nest
  have hclsL' := alive_keeps_cls hI k v halL
  have hclsT' := alive_keeps_cls hI k v halT
  by_cases hkh : k ≠ h
  · -- Other CPU steps: owner[l] = h+1, h's CPU unchanged, ht unchanged!
    left
    have ho' := owner_other_held hr v ho hkh
    have hstepH := Model.step_cpu_other prog s k h v (fun e => hkh e.symm)
    have hht' : ht (step prog s k v) h l = ht s h l := by
      unfold ht; rw [hstepH, hclsL', hclsT']
    refine ⟨ho', ?_, ?_⟩
    · by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369
      · rw [holdRk_rel S D _ l h (by rw [hstepH]; exact h257), holdRk_rel S D s l h h257, hht']
        have hrs := (rank_step hn hr k v DEPTH h (Or.inr (Or.inr h257))).1
        omega
      · by_cases h370 : (s.cpu h).pc = 370
        · rw [holdRk_370 S D _ l h (by rw [hstepH]; exact h370), holdRk_370 S D s l h h370, hht']
          exact Nat.le_refl _
        · by_cases h371 : (s.cpu h).pc = 371
          · rw [holdRk_371 S D _ l h (by rw [hstepH]; exact h371), holdRk_371 S D s l h h371, hht']
            exact Nat.le_refl _
          · rw [holdRk_step S D _ l h (by rw [hstepH]; omega), holdRk_step S D s l h (by omega), hht', hstepH]
            exact Nat.le_refl _
    · intro haw
      unfold holdAw at haw
      by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369
      · simp only [eq_true h257, ↓reduceIte] at haw
        rw [holdRk_rel S D _ l h (by rw [hstepH]; exact h257), holdRk_rel S D s l h h257, hht']
        have hrs := (rank_step hn hr k v DEPTH h (Or.inr (Or.inr h257))).2 haw
        omega
      · simp only [eq_false h257, ↓reduceIte] at haw; exact absurd haw hkh
  · -- k = h: holder itself steps!
    have ekh : k = h := Classical.byContradiction hkh
    subst k
    by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369
    · -- 257..369: releasing a higher lock above l (`ht ≥ 1`)
      left
      have h257Tbl : allPcs progL.1 412 (fun p => !rg 257 369 p)
          (fun p ins => execOK ins && ins.keepsW "owner" && ins.def? != some "top" &&
            (ins.nextPcs p).all fun q => rg 257 371 q) = true := by decide +kernel
      obtain ⟨ins, hi, hok⟩ := allPcs_get h257Tbl (p := (s.cpu h).pc) (by omega) (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
      have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
        rw [step_execOK hi hok.1.1.1]; dsimp only
        rw [congrFun (exec_keepsW hok.1.1.2 _ _ _) l]; exact ho
      have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu h) v ins)
      have hpc' : 257 ≤ ((step prog s h v).cpu h).pc ∧ ((step prog s h v).cpu h).pc ≤ 371 := by
        rw [step_execOK hi hok.1.1.1]; simp only [upd_same]; simpa [rg] using hq
      have htop' : topOf ((step prog s h v).cpu h) = topOf (s.cpu h) := by
        have hnpush : ¬ pushing (s.cpu h) := fun hp => by unfold pushing at hp; omega
        have hnpush' : ¬ pushing ((step prog s h v).cpu h) := fun hp => by unfold pushing at hp; omega
        unfold topOf; simp only [hnpush, hnpush', show (s.cpu h).pc ≠ 372 by omega,
          show ((step prog s h v).cpu h).pc ≠ 372 by omega, ↓reduceIte]
        rw [step_execOK hi hok.1.1.1]; simp only [upd_same]
        exact exec_frame _ _ _ _ "top" hok.1.2
      have hht' : ht (step prog s h v) h l = ht s h l := by
        unfold ht; rw [htop', hclsL', hclsT']
      have hrs := rank_step hn hr h v DEPTH h (Or.inr (Or.inr h257))
      have hpos := rank_pos DEPTH s (c := s.cpu h) (Or.inr (Or.inr h257))
      refine ⟨ho', ?_, ?_⟩
      · rw [holdRk_rel S D s l h h257]
        by_cases h369' : ((step prog s h v).cpu h).pc ≤ 369
        · rw [holdRk_rel S D _ l h ⟨hpc'.1, h369'⟩, hht']; omega
        · by_cases h370' : ((step prog s h v).cpu h).pc = 370
          · rw [holdRk_370 S D _ l h h370', hht']; omega
          · rw [holdRk_371 S D _ l h (by omega), hht']; omega
      · intro haw
        unfold holdAw at haw; simp only [eq_true h257, ↓reduceIte] at haw
        rw [holdRk_rel S D s l h h257]
        by_cases h369' : ((step prog s h v).cpu h).pc ≤ 369
        · rw [holdRk_rel S D _ l h ⟨hpc'.1, h369'⟩, hht']; have := hrs.2 haw; omega
        · by_cases h370' : ((step prog s h v).cpu h).pc = 370
          · rw [holdRk_370 S D _ l h h370', hht']; omega
          · rw [holdRk_371 S D _ l h (by omega), hht']; omega
    · by_cases h370 : (s.cpu h).pc = 370
      · -- 370 -> 371 (relTail drops 2 -> 1)
        left
        have hht' : ht (step prog s h v) h l = ht s h l := by
          unfold ht topOf; step_simp h370 prog_eq; simp [pushing, h370]
        have hpc371 : ((step prog s h v).cpu h).pc = 371 := by step_simp h370 prog_eq; simp
        refine ⟨by step_simp h370 prog_eq; exact ho, ?_, fun _ => ?_⟩
        · rw [holdRk_371 S D _ l h hpc371, holdRk_370 S D s l h h370, hht']; omega
        · rw [holdRk_371 S D _ l h hpc371, holdRk_370 S D s l h h370, hht']; omega
      · by_cases h371 : (s.cpu h).pc = 371
        · -- 371 -> 372: ht strictly drops (cls[nb] < cls[l] = cls[top])!
          left
          have hC := hI.cpu h
          have hrelL := hC.relL (by omega)
          have hgave := hC.gave (by omega)
          have hnb := hC.nbOK (by omega)
          have hltL : s.g "cls" l < s.g "cls" ((s.cpu h).l "l") := by
            have := hlt257 (by omega)
            unfold topOf at this; simp only [show ¬ pushing (s.cpu h) by unfold pushing; omega,
              show (s.cpu h).pc ≠ 372 by omega, ↓reduceIte] at this
            rw [hrelL.1]; exact this
          have hnb0 : (s.cpu h).l "nb" ≠ 0 := (hnb.2.2 l (by rw [hI.ids h]; exact ho) hltL).1
          have hnbCls : s.g "cls" ((s.cpu h).l "nb") < s.g "cls" ((s.cpu h).l "l") := (hnb.2.1 hnb0).2
          have hhtDrop : ht (step prog s h v) h l ≤ ht s h l - 1 := by
            have h1 : s.g "cls" ((s.cpu h).l "nb") < s.g "cls" ((s.cpu h).l "top") := by
              rw [← hrelL.1]; exact hnbCls
            have h2 : s.g "cls" l < s.g "cls" ((s.cpu h).l "top") := by
              rw [← hrelL.1]; exact hltL
            have htop0 : topOf (s.cpu h) = (s.cpu h).l "top" := by
              unfold topOf
              simp only [eq_false (show ¬ pushing (s.cpu h) by unfold pushing; omega),
                eq_false (show (s.cpu h).pc ≠ 372 by omega), ↓reduceIte]
            have htop1 : topOf ((step prog s h v).cpu h) = (s.cpu h).l "nb" := by
              unfold topOf; step_simp h371 prog_eq; simp [pushing, upd_apply]
            have hcls1 : (step prog s h v).g "cls" ((s.cpu h).l "nb") = s.g "cls" ((s.cpu h).l "nb") := by
              step_simp h371 prog_eq; simp [Store.set_def]
            have hcls2 : (step prog s h v).g "cls" l = s.g "cls" l := by
              step_simp h371 prog_eq; simp [Store.set_def]
            unfold ht; rw [htop0, htop1, hcls1, hcls2]; omega
          have hmul := Nat.mul_le_mul_right (HOLD_STEP S D + REL_TAIL n) hhtDrop
          have hhs := (holdStepRank_bd S D ((step prog s h v).cpu h)).2
          have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
            step_simp h371 prog_eq; simp [Store.set_def, ho]
          have hpc372 : ((step prog s h v).cpu h).pc = 372 := by step_simp h371 prog_eq; simp
          refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
            rw [holdRk_step S D _ l h (by rw [hpc372]; omega), holdRk_371 S D s l h h371]
            omega
          }
        · by_cases h256 : (s.cpu h).pc = 256
          · -- 256: owner[top] := 0! Either top = l (enter Phase B) or top ≠ l (enter 257 with ht ≥ 1)
            by_cases el : (s.cpu h).l "l" = l
            · right
              have ho0' : (step prog s h v).g "owner" l = 0 := by
                step_simp h256 prog_eq; simp [Store.set_def, el]
              obtain ⟨c', hc'⟩ := phaseB_exists hn (hr.next h v) hW' ho0'
              have hbr' := (brk_bd hn (hr.next h v) hc').2
              have hgt := (holdRk_bd hn hr S D ho hW.nest).1
              exact ⟨ho0', c', hc', by omega⟩
            · left
              have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
                step_simp h256 prog_eq; simp [Store.set_def, Ne.symm el, ho]
              have hht1 : 1 ≤ ht s h l := by
                have hrelL := (hI.cpu h).relL (by omega)
                obtain ⟨_, hle, heq⟩ := (hI.cpu h).ownsA (by omega) l (by rw [hI.ids h]; exact ho)
                have hneC : s.g "cls" l ≠ s.g "cls" ((s.cpu h).l "top") := fun e => el (by rw [hrelL.1]; exact (heq e).symm)
                unfold ht topOf; simp only [show ¬ pushing (s.cpu h) by unfold pushing; omega,
                  show (s.cpu h).pc ≠ 372 by omega, ↓reduceIte]; omega
              have hht' : ht (step prog s h v) h l = ht s h l := by
                unfold ht topOf; step_simp h256 prog_eq; simp [pushing, h256, Store.set_def, upd_apply]
              have hpc257 : ((step prog s h v).cpu h).pc = 257 := by step_simp h256 prog_eq; simp
              have hrel257 := rank_rel_le hn (hr.next h v) h (by rw [hpc257]; omega)
              have hwa := wait_anti n (a := 1) (b := (step prog s h v).g "cls" (((step prog s h v).cpu h).l "l") + 1) (by omega)
              have hrelLt : rank DEPTH (step prog s h v) ((step prog s h v).cpu h) + 3 ≤ REL_TAIL n := by
                unfold REL_TAIL; omega
              have hmul : ht s h l * (HOLD_STEP S D + REL_TAIL n) =
                  (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + REL_TAIL n := by
                have h1 : (ht s h l - 1 + 1) * (HOLD_STEP S D + REL_TAIL n) =
                    (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + (HOLD_STEP S D + REL_TAIL n) := by
                  rw [Nat.add_mul, Nat.one_mul]
                rw [show ht s h l - 1 + 1 = ht s h l by omega] at h1
                omega
              have hhs : holdStepRank S D (s.cpu h) = 1 := by unfold holdStepRank; simp [h256]
              refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
                rw [holdRk_rel S D _ l h (by rw [hpc257]; omega),
                  holdRk_step S D s l h (by omega), hht', hhs]
                omega
              }
          · -- All remaining holder PCs: holdPlainP or {5, 7, 19, 41, 245, 251, 252, 254, 255, 372, 379, 382, 385}!
            left
            have hRem : holdPlainP (s.cpu h).pc = true ∨
                (s.cpu h).pc = 5 ∨ (s.cpu h).pc = 7 ∨ (s.cpu h).pc = 19 ∨ (s.cpu h).pc = 41 ∨
                (s.cpu h).pc = 245 ∨ (s.cpu h).pc = 251 ∨ (s.cpu h).pc = 252 ∨
                (s.cpu h).pc = 254 ∨ (s.cpu h).pc = 255 ∨ (s.cpu h).pc = 372 ∨
                (s.cpu h).pc = 379 ∨ (s.cpu h).pc = 382 ∨ (s.cpu h).pc = 385 := by
              have hnn := hW.nest h ho
              have hpcN : (s.cpu h).pc < 412 := pc_lt_412 hr h
              unfold holdPlainP rg pushing at *
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              omega
            -- Generic helper: if owner[l] unchanged, topOf unchanged, next pc outside 257..371, and holdStepRank drops, done!
            have finish : (step prog s h v).g "owner" l = h.val + 1 →
                topOf ((step prog s h v).cpu h) = topOf (s.cpu h) →
                ¬ (257 ≤ ((step prog s h v).cpu h).pc ∧ ((step prog s h v).cpu h).pc ≤ 371) →
                holdStepRank S D ((step prog s h v).cpu h) < holdStepRank S D (s.cpu h) →
                (step prog s h v).g "owner" l = h.val + 1 ∧
                  holdRk S D (step prog s h v) l h ≤ holdRk S D s l h ∧
                  (holdAw s h h → holdRk S D (step prog s h v) l h < holdRk S D s l h) := by
              intro ho' htop' hno257' hltR
              have hht' : ht (step prog s h v) h l = ht s h l := by
                unfold ht; rw [htop', hclsL', hclsT']
              refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
                rw [holdRk_step S D _ l h hno257', holdRk_step S D s l h (by omega), hht']
                omega
              }
            rcases hRem with hpl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
            · -- holdPlainP: table-driven!
              have hlt412 : (s.cpu h).pc < 412 := by
                simp only [holdPlainP, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                  decide_eq_true_eq] at hpl; omega
              obtain ⟨ins, hi, hok⟩ := allPcs_get tblHoldPlain (p := (s.cpu h).pc) hlt412 (by simp [hpl])
              rw [← progL.2] at hi
              simp only [holdPlainOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
              obtain ⟨⟨⟨⟨⟨hek, kown⟩, dtop⟩, dl⟩, dnb⟩, hqAll⟩ := hok
              have hmem := Wait.exec_pc_mem s.g (s.cpu h) v ins
              have hq := hqAll _ hmem
              simp only [Bool.and_eq_true, Bool.not_eq_true', rg, Bool.and_eq_false_iff,
                decide_eq_false_iff_not, bne_iff_ne, ne_eq, beq_iff_eq] at hq
              apply finish
              · rw [step_execOK hi hek]; dsimp only
                rw [congrFun (exec_keepsW kown _ _ _) l]; exact ho
              · rw [step_execOK hi hek]; simp only [upd_same]
                have hne19 : (s.cpu h).pc ≠ 19 ∧ (s.cpu h).pc ≠ 41 ∧ (s.cpu h).pc ≠ 245 ∧ (s.cpu h).pc ≠ 372 := by
                  refine ⟨fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl,
                    fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl,
                    fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl,
                    fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl⟩
                have hne19' : (execInstr s.g (s.cpu h) v ins).2.pc ≠ 19 ∧
                    (execInstr s.g (s.cpu h) v ins).2.pc ≠ 41 := by
                  have h1 := List.all_eq_true.1 tblHoldHsr (s.cpu h).pc (List.mem_range.2 hlt412)
                  simp only [hpl, Bool.not_true, Bool.false_or] at h1
                  rw [← progL.2, hi] at h1
                  have h2 := List.all_eq_true.1 h1 _ hmem
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2; exact ⟨h2.1.2, h2.2⟩
                have hpushIff : pushing (execInstr s.g (s.cpu h) v ins).2 ↔ pushing (s.cpu h) := by
                  have hpe := eq_iff_iff.1 (congrArg (· = true) hq.1.2)
                  simp only [Bool.or_eq_true, beq_iff_eq] at hpe
                  unfold pushing; omega
                unfold topOf
                by_cases hp0 : pushing (s.cpu h)
                · simp only [hp0, hpushIff.2 hp0, ↓reduceIte]
                  exact exec_frame _ _ _ _ "l" dl
                · simp only [hp0, mt hpushIff.1 hp0, hne19.2.2.2, hq.1.1.2, ↓reduceIte]
                  exact exec_frame _ _ _ _ "top" dtop
              · rw [step_execOK hi hek]; simp only [upd_same]; omega
              · rw [step_execOK hi hek]; simp only [upd_same]
                refine holdStepRank_lt_of_const hpl ?_ rfl rfl
                rw [← progL.2, hi]; exact hmem
            · -- pc 5: br tt 412 -> 6
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 7: GoodOp gives op = 1, so 7 -> 251
              have htop := ((hI.cpu h).ownsA (Or.inl (by omega)) l (by rw [hI.ids h]; exact ho)).1
              have hop := hW.good h (Or.inl hp) htop
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [hop, pushing, hp]
              · step_simp hp prog_eq; simp [hop]
              · step_simp hp prog_eq; simp [hop, holdStepRank, hsrBase, hp]
            · -- pc 19: pushing -> old = 0 -> 20
              have h0 : (s.cpu h).l "old" = 0 := by
                have := hW.nest h ho; unfold pushing at this; omega
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [h0, pushing, hp]
              · step_simp hp prog_eq; simp [h0]
              · step_simp hp prog_eq; simp [h0, holdStepRank, hsrBase, hp]
            · -- pc 41: pushing -> old = 0 -> 42
              have h0 : (s.cpu h).l "old" = 0 := by
                have := hW.nest h ho; unfold pushing at this; omega
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [h0, pushing, hp]
              · step_simp hp prog_eq; simp [h0]
              · step_simp hp prog_eq; simp [h0, holdStepRank, hsrBase, hp]
            · -- pc 245: top := l, 245 -> 246 (topOf was l before and top' = l after!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 251: GoodOp gives op = 1 -> 252
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              have hop := hW.good h (Or.inr hp) htop
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [hop, pushing, hp]
              · step_simp hp prog_eq; simp [hop]
              · step_simp hp prog_eq; simp [hop, holdStepRank, hsrBase, hp]
            · -- pc 252: top ≠ 0 -> 254
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [htop, pushing, hp]
              · step_simp hp prog_eq; simp [htop]
              · step_simp hp prog_eq; simp [htop, holdStepRank, hsrBase, hp]
            · -- pc 254: l := top, 254 -> 255
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 255: nb := below[l], 255 -> 256 (drops by S > 0!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]; omega
            · -- pc 372: top := nb, 372 -> 373 (topOf was nb before and top' = nb after!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 379: br (op = 2) 384 -> 380 or 384 (both < S + D + 24!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2, pushing, hp]
              · step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2]
              · step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2, holdStepRank, hsrBase, hp] <;> omega
            · -- pc 382: state := 1, 382 -> 383 (drops by D > 0!)
              apply finish
              · step_simp hp prog_eq; simp [Store.set_def, ho]
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]; omega
            · -- pc 385: top ≠ 0 -> 397
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [htop, pushing, hp]
              · step_simp hp prog_eq; simp [htop]
              · step_simp hp prog_eq; simp [htop, holdStepRank, hsrBase, hp]

/-! ## Section 6: Combined measure (`AMeas`), awaited CPU (`AAw`), and `Live` -/

/-- Combined ranking measure for taking lock `l`:
- Phase A (`owner[l] = h + 1`): `holdRk S D s l h ≤ r`,
- Phase B (`owner[l] = 0`): some `c` with `bcand s l c` has `brk s c ≤ r`. -/
def AMeas (S D l : Nat) (s : Sys n) (r : Nat) : Prop :=
  (∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ holdRk S D s l h ≤ r) ∨
  (s.g "owner" l = 0 ∧ ∃ c : Fin n, bcand s l c ∧ brk s (s.cpu c) ≤ r)

/-- Which CPU `m` is awaited on for lock `l` to be taken. -/
def AAw (_ _ l : Nat) (s : Sys n) (m : Fin n) : Prop :=
  (∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ holdAw s h m) ∨
  (s.g "owner" l = 0 ∧ ∃ c : Fin n, bcand s l c ∧
    (∀ c', bcand s l c' → brk s (s.cpu c) ≤ brk s (s.cpu c')) ∧ baw s c m)

/-- Every `Want s l` state has an awaited CPU (`AAw`). -/
theorem acq_awaited (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    (hW : Want s l) : ∃ m : Fin n, AAw S D l s m := by
  by_cases h0 : s.g "owner" l = 0
  · obtain ⟨c, hc, hmin⟩ := exists_min_fin (fun c => brk s (s.cpu c)) (phaseB_exists hn hr hW h0)
    by_cases hbusy : (26 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) ∨
        (257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 361)
    · obtain ⟨m, hm⟩ := awaited_exists hn hr c
      exact ⟨m, Or.inr ⟨h0, c, hc, hmin, by unfold baw; simp [hbusy, LAw, hm]⟩⟩
    · exact ⟨c, Or.inr ⟨h0, c, hc, hmin, by unfold baw; simp [hbusy]⟩⟩
  · obtain ⟨h, hh⟩ := owner_real hr l h0
    by_cases h257 : 257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369
    · obtain ⟨m, hm⟩ := awaited_exists hn hr h
      exact ⟨m, Or.inl ⟨h, hh, by unfold holdAw; simp [h257, LAw, hm]⟩⟩
    · exact ⟨h, Or.inl ⟨h, hh, by unfold holdAw; simp [h257]⟩⟩

theorem ranked_acquire (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D) (l : Nat) :
    Ranked prog (init n) (fun s => Want s l) (AAw S D l) (AMeas S D l) where
  pos := by
    intro s r hr hW hm
    rcases hm with ⟨h, hh, hle⟩ | ⟨_, c, hc, hle⟩
    · have := (holdRk_bd hn hr S D hh hW.nest).1; omega
    · have := (brk_bd hn hr hc).1; omega
  step := by
    intro s r k v hr hW hm hW'
    rcases hm with ⟨h, hh, hle⟩ | ⟨h0, c0, hc0, hle0⟩
    · rcases hold_step hn hr hS hD hW hh k v hW' with
        ⟨ho', h1, h2⟩ | ⟨ho0', c', hc', hlt⟩
      · refine ⟨holdRk S D (step prog s k v) l h, Or.inl ⟨h, ho', Nat.le_refl _⟩,
          Nat.le_trans h1 hle, fun haw => ?_⟩
        rcases haw with ⟨h1', hh1, haw1⟩ | ⟨h0, _⟩
        · have eh : h1' = h := Fin.ext (by omega)
          subst eh; exact Nat.lt_of_lt_of_le (h2 haw1) hle
        · omega
      · exact ⟨brk (step prog s k v) ((step prog s k v).cpu c'),
          Or.inr ⟨ho0', c', hc', Nat.le_refl _⟩, by omega, fun _ => by omega⟩
    · have h0' := owner_stays k v hW'.fresh h0
      by_cases haw : AAw S D l s k
      · rcases haw with ⟨_, hh, _⟩ | ⟨_, c1, hc1, hmin1, hbaw1⟩
        · omega
        · obtain ⟨c', hc', _, hlt⟩ := bcand_step hn hr hW h0 hc1 k v hW'
          have h1 := hmin1 c0 hc0
          have h2 := hlt hbaw1
          exact ⟨brk (step prog s k v) ((step prog s k v).cpu c'),
            Or.inr ⟨h0', c', hc', Nat.le_refl _⟩, by omega, fun _ => by omega⟩
      · obtain ⟨c', hc', h1, _⟩ := bcand_step hn hr hW h0 hc0 k v hW'
        exact ⟨brk (step prog s k v) ((step prog s k v).cpu c'),
          Or.inr ⟨h0', c', hc', Nat.le_refl _⟩, by omega, fun ha => absurd ha haw⟩

/-- **Bounded lock-taking liveness (`Live`) for `lendlock2.prog`.**
From any reachable state `s0` on `n ≤ MAX_CPUS` CPUs, while lock `l` is wanted
(`Want s l`), the CPUs awaited by `AAw S D l` take at most `ACQ_MAX n S D` steps
between them before `l` is taken. -/
theorem acquire_bounded_from :
    Concurrency.Adaptive.Spec.Live prog (Sound (n := n)) Want AAw (ACQ_MAX n) := by
  intro S D s0 s hS0 hS hD l σ c hr ha
  have hrInit : Reach prog (init n) s := reach_trans hS0.2 hr
  by_cases hW : Want s l
  · refine (ranked_acquire hS0.1 hS hD l).bound hrInit ?_ ha
    by_cases h0 : s.g "owner" l = 0
    · obtain ⟨c0, hc0⟩ := phaseB_exists hS0.1 hrInit hW h0
      have hbd := (brk_bd hS0.1 hrInit hc0).2
      exact Or.inr ⟨h0, c0, hc0, by unfold ACQ_MAX; omega⟩
    · obtain ⟨h, hh⟩ := owner_real hrInit l h0
      exact Or.inl ⟨h, hh, (holdRk_bd hS0.1 hrInit S D hh hW.nest).2⟩
  · have := ha.zero_of_done hW; omega

/-! ## Section 7: Non-vacuity witness on 2 CPUs (`block_reached`, `asleep_want`) -/

/-- A 2-CPU trace reaching a state where CPU 1 holds lock 1 off-CPU (`pc = 382`,
`state[2] = RUNNABLE`) and CPU 0 has walked/lent priority `0` to CPU 1 and is
asleep on lock 1 (`pc = 238`, `state[1] = BLOCKED`, `on[1] = 1`). -/
def trAsleep : Trace 2 :=
  List.replicate 29 (⟨1, by omega⟩, 0) ++
  [(⟨1, by omega⟩, 2)] ++
  List.replicate 5 (⟨1, by omega⟩, 0) ++
  List.replicate 98 (⟨0, by omega⟩, 0)

def sAsleep : Sys 2 := runTrace prog (init 2) trAsleep

theorem sAsleep_reach : Reach prog (init 2) sAsleep :=
  Reach.runTrace .refl trAsleep

set_option maxRecDepth 200000 in
/-- **Non-vacuity**: CPU 0 reaches the sleep loop (`pc = 238`, `BLOCKED`, `on[1] = 1`)
while CPU 1 holds lock 1 off-CPU (`pc = 382`, `owner[1] = 2`, `inh[1] = 2`). -/
theorem block_reached :
    (sAsleep.cpu ⟨0, by omega⟩).pc = 238 ∧
    (sAsleep.cpu ⟨0, by omega⟩).l "l" = 1 ∧
    sAsleep.g "state" 1 = BLOCKED ∧
    sAsleep.g "on" 1 = 1 ∧
    (sAsleep.cpu ⟨1, by omega⟩).pc = 382 ∧
    sAsleep.g "owner" 1 = 2 ∧
    sAsleep.g "state" 2 = RUNNABLE ∧
    sAsleep.g "inh" 1 = 2 := by
  decide +kernel

/-- The witness state `sAsleep` satisfies `Sound sAsleep ∧ Want sAsleep 1`. -/
theorem asleep_want : Sound sAsleep ∧ Want sAsleep 1 := by
  obtain ⟨hp0, hl0, _, _, hp1, ho1, _, _⟩ := block_reached
  refine ⟨⟨by decide, sAsleep_reach⟩, ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro c hp _
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega
  · intro c hown ⟨h8, h243, _⟩
    match c with
    | ⟨0, _⟩ => simp only [ho1] at hown; omega
    | ⟨1, _⟩ => simp only [hp1] at h243; omega
  · exact ⟨⟨0, by omega⟩, hl0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
  · rintro ⟨c, _, hp, _⟩
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega

/-- info: 'Concurrency.LendLock2.cov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_reach
/-- info: 'Concurrency.LendLock2.want_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms want_exit
/-- info: 'Concurrency.LendLock2.acq_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acq_awaited
/-- info: 'Concurrency.LendLock2.acquire_bounded_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_bounded_from
/-- info: 'Concurrency.LendLock2.asleep_want' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asleep_want

end Concurrency.LendLock2

