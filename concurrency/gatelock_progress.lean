-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock_bound
import concurrency.adaptive_contract

/-!
# concurrency/gatelock_progress.lean

Bounded lock-taking liveness (`Live` in `concurrency/adaptive_contract.lean`)
for `concurrency/gatelock.lean`'s 443-instruction priority-lending adaptive
lock with a gate word (Linear PEB-1144): `concurrency/lendlock2_progress.lean`
redone for the gate. The lock is TAKEN by the compare-and-swap of its owner
word at `254`, which only the thread its gate names runs and which never
loses (`concurrency/gatelock_gate.lean`, `owner_cas_wins`); what is raced
for, freed and handed on is the gate.

## What is proved

For any number of CPUs `n ≤ MAX_CPUS = 8` (`Sound s := n ≤ MAX_CPUS ∧ Reach prog (init n) s`),
positive section bound `S > 0` and off-CPU bound `D > 0`, and any lock `l`:

* `cov_reach`: **No lost wakeups (`Cover`)** — whenever a thread is enrolled on
  lock `l` (`on[τ] = l`) or about to enrol (`49` having lost, `54..56`), either
  `l`'s gate names a thread (`gate[l] ≠ 0`: its holder, a release that has not
  freed it, a thread that has won it, or a sleeper handed it), a releaser of `l`
  is between its free of the gate and its wake of a sleeper (`relActive`), or a
  thread is awake on its way to the gate's compare-and-swap (`com`).
* `no_owe_reach` (`NoOwe`), new with the gate: a release on its
  empty-turnstile exit (`308..310`), where it frees a gate it still holds,
  finds its lock owing no wake: no thread enrols under the release's chain.
* `hand_pend_reach` (`HandPend`), new with the gate: a sleeper its lock's gate
  names is `WAKING`, or the release that handed it the gate stands between the
  hand (`388`) and its wake (`392`).
* `want_exit`: any step from a `Want s l` state that preserves `GoodOp` and
  ends `Want` is the compare-and-swap of the owner word (pc `254`) that takes
  `l` (`acq`).
* `acq_awaited`: every `Want s l` state names a real awaited CPU `m`
  (`AAw S D l s m`).
* `acquire_bounded_from`: **`Live prog Sound Want AAw (ACQ_MAX n)`** — while
  `Want s l` holds, the CPUs awaited by `AAw S D l` take at most `ACQ_MAX n S D`
  steps between them.
* `block_reached` / `asleep_want`: concrete 2-CPU witness showing non-vacuity —
  a reachable state `sAsleep` satisfying `Sound sAsleep ∧ Want sAsleep 1` with
  CPU 0 asleep on lock 1 at pc `247` and CPU 1 holding lock 1 off-CPU at pc `413`.

## The three phases of the measure (`AMeas`, `AAw`)

1. The lock held (`owner[l] = h + 1`): the holder's rank `holdRk`, to its
   clear of the owner word at `271`, as in lendlock2.
2. The owner word clear and the gate naming a thread `g` (`gRk`, `gAw`,
   `gate_step`), which lendlock2 has not: `g` is the release that has not yet
   freed or handed the gate (awaited: itself, or on its slow path whom its
   chain rank awaits); or a thread between winning the gate and the owner
   word (awaited: itself, at most `GA_MAX` steps); or a sleeper handed the
   gate (awaited: the handing release until it has woken it, then itself).
3. Both clear (`bcand`, `brk`, `bcand_step`): the least-ranked candidate, a
   thread awake on its way to the gate or an active release, as lendlock2's
   free phase with the gate's compare-and-swap for the owner word's.

A release that still holds the gate ranks above the free phase, which ranks
above a thread on its way from the gate to the owner word: `PHASE_B_MAX n`
bounds phases 2 and 3 together.

## What this is not

`Live` is that SOME thread takes the wanted lock within the bound. It is
not a bound for a particular waiter: a thread that has not lost may still
be passed. The bound for the waiter that has lost is the next module's.

## Assumptions in `Want` (test-harness discipline & barging)

`gatelock.prog` is a free-choice `while (1)` test loop (`pc 6: choose op 5`)
supporting nested lock acquisition (`op = 0`), release (`op = 1`), off-CPU
(`op = 2`), record recycle (`op = 3`), and dead-lock retirement (`op = 4`):

1. **`GoodOp`** (at pcs `7` and `266`): a CPU that already holds a lock
   (`top ≠ 0`) chooses `op = 1` (release its top lock) rather than looping
   indefinitely on non-release operations.
2. **`NoNest`** (for the wanted lock `l`): the holder of `l` is not itself
   blocked inside a nested `adaptive_acquire(l')` (`8..258` outside straight-line
   `pushing`). A thread that has not yet lost at `l'` can still be passed
   there, so a holder waiting inside a nested acquire is not bounded by this
   module. A holder that ALREADY holds a nested stack of higher-class locks
   (`cls[l] < cls[l₁] < ... < cls[top]`, up to `NCLASS = 3` deep) IS fully
   supported and unwinds its held stack in bounded steps to release `l`.

Both `GoodOp` and `NoNest` are strictly preserved by every step that keeps
`GoodOp` (`noNest_step`, `want_exit`).

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)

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
    allPcs progL.1 443 (fun p => p == 254 || p == 271) ownW = true := by
  decide +kernel

theorem owner_real (hr : Reach prog (init n) s) : OwnerReal s := by
  induction hr with
  | refl => intro y h; simp [init] at h
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 443 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 443 := by omega
    cases hx : ((s'.cpu k).pc == 254 || (s'.cpu k).pc == 271) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwnW hN hx
      rw [← progL.2] at hi
      simp only [ownW, Bool.and_eq_true] at ho
      rw [step_execOK hi ho.1]
      intro y hy
      have hkw := congrFun (exec_keepsW ho.2 s'.g (s'.cpu k) v) y
      dsimp only at hy ⊢; rw [hkw] at hy ⊢; exact ih y hy
    | true =>
      have hx' : (s'.cpu k).pc = 254 ∨ (s'.cpu k).pc = 271 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp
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

/-- In `initCpu` (`0..4`) and inside `recycle` (`417..427`), `top = 0`. -/
def TopZeroIR (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc ≤ 4 ∨ (417 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 427)) →
    (s.cpu c).l "top" = 0

private def irP (p : Nat) : Bool := rg 0 4 p || rg 417 427 p

private def irOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => !irP q || (irP p && ins.def? != some "top")

set_option maxRecDepth 100000 in
private theorem tblIR : allPcs progL.1 443 (fun p => p == 416) irOK = true := by
  decide +kernel

theorem top_zero_ir (hr : Reach prog (init n) s) : TopZeroIR s := by
  induction hr with
  | refl => intro c _; rfl
  | @next s' k v hr ih =>
    by_cases hN' : 443 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 443 := by omega
    cases hx : ((s'.cpu k).pc == 416) with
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
      have hp : (s'.cpu k).pc = 416 := by simpa [beq_iff_eq] using hx
      step_simp hp prog_eq
      intro c hc
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        by_cases ht : (s'.cpu c).l "top" = 0
        · exact ht
        · simp [ht] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ih c hc

/-- In `57..245` (between setting `on[self] := l` at `56` and entering the sleep loop
at `246`), `on[c+1] = l` (no popper can unlink a thread before `246`). -/
def OnBlock (s : Sys n) : Prop :=
  ∀ c : Fin n, 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245 →
    s.g "on" (c.val + 1) = (s.cpu c).l "l"

private def obOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" &&
  (!rg 57 245 p || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => !rg 57 245 q || rg 57 245 p

set_option maxRecDepth 100000 in
private theorem tblOB : allPcs progL.1 443 (fun p => p == 56 || p == 329) obOK = true := by
  decide +kernel

theorem on_block_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : OnBlock s := by
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 443 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 443 := by omega
    cases hx : ((s'.cpu k).pc == 56 || (s'.cpu k).pc == 329) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblOB hN hx
      rw [← progL.2] at hi
      simp only [obOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨⟨⟨hek, kon⟩, hnl⟩, h57⟩ := ho
      rw [step_execOK hi hek]
      have hon : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "on" τ = s'.g "on" τ :=
        congrFun (exec_keepsW kon _ _ _)
      intro c hc
      dsimp only
      rw [hon]
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc ⊢
        have h1 := h57 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
        have hq : rg 57 245 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := by simp [rg]; omega
        simp only [hq, Bool.not_true, Bool.false_or] at h1
        have h1' : 57 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 245 := by simpa [rg] using h1
        simp only [h1, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
        rw [exec_frame _ _ _ _ "l" hnl]
        exact ih c h1'
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact ih c hc
    | true =>
      have hx' : (s'.cpu k).pc = 56 ∨ (s'.cpu k).pc = 329 := by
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

/-- Every CPU in `57..250` either has `on[c+1] = l`, has been woken (`state[c+1] = WAKING`),
or has been popped by some releaser `r` at `330..392` with `pT r = c + 1` and `r.l "l" = l`. -/
def SleepOrPop (s : Sys n) : Prop :=
  ∀ c : Fin n, 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250 →
    s.g "on" (c.val + 1) = (s.cpu c).l "l" ∨
    s.g "state" (c.val + 1) = WAKING ∨
    ∃ r : Fin n, (330 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 392) ∧
      pT (s.cpu r) = c.val + 1 ∧ (s.cpu r).l "l" = (s.cpu c).l "l"

private def sopPcs : List Nat := [1, 56, 244, 251, 329, 339, 348, 392, 412, 413]

private def sopOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" && ins.keepsW "state" &&
  (!rg 57 250 p || ins.def? != some "l") &&
  (ins.nextPcs p).all (fun q => !rg 57 250 q || rg 57 250 p) &&
  (ins.nextPcs p).all (fun q => !rg 330 392 p ||
    (rg 330 392 q && (inW p == inW q) && ins.def? != some "l" &&
     ins.def? != some (if inW q then "wk" else "t")))

set_option maxRecDepth 100000 in
private theorem tblSOP : allPcs progL.1 443 (fun p => sopPcs.contains p) sopOK = true := by
  decide +kernel

theorem sleep_or_pop_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : SleepOrPop s := by
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    by_cases hN' : 443 ≤ (s'.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
    have hN : (s'.cpu k).pc < 443 := by omega
    cases hx : sopPcs.contains (s'.cpu k).pc with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblSOP hN hx
      rw [← progL.2] at hi
      simp only [sopOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨⟨⟨⟨⟨hek, kon⟩, kst⟩, hnl⟩, h57⟩, h330⟩ := ho
      rw [step_execOK hi hek]
      have hon : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "on" τ = s'.g "on" τ :=
        congrFun (exec_keepsW kon _ _ _)
      have hst : ∀ τ, (execInstr s'.g (s'.cpu k) v ins).1 "state" τ = s'.g "state" τ :=
        congrFun (exec_keepsW kst _ _ _)
      have hpcM := Wait.exec_pc_mem s'.g (s'.cpu k) v ins
      intro c hc
      have hcb : (57 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 250) ∧
          (upd s'.cpu k (execInstr s'.g (s'.cpu k) v ins).2 c).l "l" = (s'.cpu c).l "l" := by
        by_cases hck : c = k
        · subst hck
          simp only [upd_same] at hc ⊢
          have h1 := h57 _ hpcM
          have hq : rg 57 250 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := by simp [rg]; omega
          simp only [hq, Bool.not_true, Bool.false_or] at h1
          have h1' : 57 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 250 := by simpa [rg] using h1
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
          have h2 := h330 _ hpcM
          have hrp' : rg 330 392 (s'.cpu r).pc = true := by simp [rg]; omega
          simp only [hrp', Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
            ne_eq] at h2
          obtain ⟨⟨⟨hq, hiw⟩, hdl⟩, hdt⟩ := h2
          refine ⟨by simpa [rg] using hq, ?_, by rw [exec_frame _ _ _ _ "l" hdl]; exact hrl⟩
          unfold pT at hrpt ⊢
          by_cases hw : 340 ≤ (execInstr s'.g (s'.cpu r) v ins).2.pc ∧
              (execInstr s'.g (s'.cpu r) v ins).2.pc ≤ 348
          · have hw' : inW (execInstr s'.g (s'.cpu r) v ins).2.pc = true := by simp [inW, rg]; omega
            have hwp : 340 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 348 := by
              have : inW (s'.cpu r).pc = true := by rw [hiw, hw']
              simpa [inW, rg] using this
            rw [hw'] at hdt
            simp only [eq_true hw, eq_true hwp, ↓reduceIte] at hrpt ⊢
            rw [exec_frame _ _ _ _ "wk" (by simpa using hdt)]; exact hrpt
          · have hw' : inW (execInstr s'.g (s'.cpu r) v ins).2.pc = false := by simp [inW, rg]; omega
            have hwp : ¬ (340 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 348) := by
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
      · -- pc 56: on[self] := l, 56 -> 57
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
      · -- pc 244: state[self] := 0 (at 244, on[k+1] = l by on_block_reach)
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
      · -- pc 251: state[self] := 1, 251 -> 258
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
      · -- pc 329: on[t] := 0, 329 -> 330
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
      · -- pc 339: wk := t, 339 -> 340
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
            simp only [show ¬ (340 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 348) by omega, ↓reduceIte] at hrpt
            simp [upd_apply, hrpt, hrl]
          · simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩
      · -- pc 348: t := wk, 348 -> 349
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
            simp only [show 340 ≤ (s'.cpu r).pc ∧ (s'.cpu r).pc ≤ 348 by omega, ↓reduceIte] at hrpt
            refine ⟨by simp, ?_, by simp [upd_apply, hrl]⟩
            rw [ite_eq_right (by simp)]
            simpa [upd_apply] using hrpt
          · simp only [upd_ne _ _ _ _ hrk]; exact ⟨hrp, hrpt, hrl⟩
      · -- pc 392: cas state[t] 0 3, 392 -> 393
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
      · -- pc 412: state[self] := 2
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
      · -- pc 413: state[self] := 1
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

/-- The gate's compare-and-swap lost: the word named another thread. -/
def lostG (c : Cpu) : Prop := c.l "gt" ≠ 0 ∧ c.l "gt" ≠ c.l "self"

/-- About to enrol on `l`: the second compare-and-swap of the gate lost,
chain lock `oc` still held. -/
def ent (c : Cpu) : Prop :=
  (c.pc = 49 ∧ lostG c) ∨ c.pc = 54 ∨ c.pc = 55 ∨ c.pc = 56

/-- Releasing `l`, past the fast path's free of the gate (275) or on the
slow path, to its wake of a sleeper (392); not on a fast-path or
empty-turnstile exit. -/
def relActive (c : Cpu) : Prop :=
  (276 ≤ c.pc ∧ c.pc ≤ 277) ∨ (c.pc = 278 ∧ c.l "w" ≠ 0) ∨
  (281 ≤ c.pc ∧ c.pc ≤ 306) ∨ (c.pc = 307 ∧ c.l "tq" ≠ 0) ∨
  (313 ≤ c.pc ∧ c.pc ≤ 392)

/-- On its way to the compare-and-swap of `l`'s gate (22): woken or at
the acquire's entry. -/
def com (g : Store) (c : Cpu) : Prop :=
  (15 ≤ c.pc ∧ c.pc ≤ 22) ∨ (251 ≤ c.pc ∧ c.pc ≤ 253) ∨
  (246 ≤ c.pc ∧ c.pc ≤ 250 ∧ g "state" (c.id + 1) = WAKING)

/-- Lock `l` owes a wake: some thread is enrolled on `l` or about to enrol. -/
def owes (s : Sys n) (l : Nat) : Prop :=
  (∃ τ, s.g "on" τ = l) ∨ ∃ c : Fin n, ent (s.cpu c) ∧ (s.cpu c).l "l" = l

/-- A wake or a taking of `l` is on its way: `l`'s gate names a thread
(its holder, a release that has not freed it, a thread that has won it
or a sleeper handed it), a releaser is active, or a thread is awake
heading to the gate's compare-and-swap (22). -/
def pipe (s : Sys n) (l : Nat) : Prop :=
  s.g "gate" l ≠ 0 ∨ (∃ c : Fin n, relActive (s.cpu c) ∧ (s.cpu c).l "l" = l) ∨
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

/-- If lock `l ≥ 1` owes a wake and CPU `k` holds `l`'s chain in release (`295..322`,
e.g. pc `306`), then `lts[l] ≠ 0`. -/
theorem owes_lts (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n} {l : Nat}
    (hl : 1 ≤ l) (hrel : 295 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 322) (hkl : (s.cpu k).l "l" = l)
    (ho : owes s l) : s.g "lts" l ≠ 0 := by
  have hI := inv_reach hr
  have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
    rw [← hkl]; exact relHolds hI (by unfold relP; omega)
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
  · -- τ has on[τ] = l: in turnstile2, nobody is enrolling or unlinking τ (chain exclusion)
    obtain ⟨j, hj⟩ := on_real hn hr (by rw [hτ]; omega)
    have ⟨hjp, hjl⟩ := asleep_above hn hr j (by rw [hj, hτ]; omega)
    rw [hj, hτ] at hjl
    -- j cannot be in 57..245 (outerP holds l's chain, contradicting hI.chains.one with k)
    have hj246 : 246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250 := by
      by_cases h245 : (s.cpu j).pc ≤ 245
      · exfalso
        have hjH : Holds (s.cpu j) (s.g "cls" l + 1) := by
          rw [hjl]; exact outHolds hI (Or.inr ⟨by omega, h245⟩)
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
      have hp2 : (s2.cpu (aI j)).pc = (s.cpu j).pc - 205 := by
        rw [(hR.cpu j).apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
      omega
    have hnoUnl : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.unlinked (s2.cpu d) τ := by
      intro d ⟨hdt, hdp⟩
      rcases agent_cases d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- real agent m: m would be popping τ in turnstile2
        have hmN : (s.cpu m).pc < 443 := by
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
            have hdec : ∀ q, q < 443 → ¬ (107 ≤ phiA q ∧ phiA q ≤ 121) := by decide +kernel
            unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).apc] at h1
            exact hdec _ hmN ⟨by omega, by omega⟩
        have hdec2 : ∀ q, q < 443 →
            (phiA q = 64 ∨ (66 ≤ phiA q ∧ phiA q ≤ 92)) → 323 ≤ q ∧ q ≤ 392 := by
          decide +kernel
        have hmPop : popP (s.cpu m).pc := by
          unfold popP
          apply hdec2 _ hmN
          rw [← (hR.cpu m).apc]
          unfold Concurrency.Turnstile2.popping at hpop; omega
        have hpt : Concurrency.Turnstile2.poppedT (s2.cpu (aI m)) = pT (s.cpu m) := by
          unfold Concurrency.Turnstile2.poppedT pT
          have q2 : (81 ≤ phiA (s.cpu m).pc ∧ phiA (s.cpu m).pc ≤ 89) ↔
              (340 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 348) :=
            ⟨phiA_pop2 _ hmN hmPop.1 hmPop.2, fun h => phiA_pop3 _ hmN h.1 h.2⟩
          rw [← (hR.cpu m).apc] at q2
          by_cases hw : 340 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 348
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
            have hdec : ∀ q, q < 443 → ¬ (107 ≤ phiA q ∧ phiA q ≤ 121) := by decide +kernel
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
        have hmN : (s.cpu m).pc < 443 := by
          refine Classical.byContradiction fun hN => ?_
          have h3 : phiM (s.cpu m).pc = 3 := by
            simp only [phiM]
            repeat (first | rfl | (rw [ite_eq_right (fun h => by omega)]))
          rcases hdp with h1 | h1 | h1
          · rw [(hR.cpu m).mpc, h3] at h1; omega
          · rw [(hR.cpu m).mpc, h3] at h1; omega
          · unfold Concurrency.Turnstile2.moving at h1
            rw [(hR.cpu m).mpc, h3] at h1; omega
        have hdec : ∀ q, q < 443 →
            (phiM q = 64 ∨ (66 ≤ phiM q ∧ phiM q ≤ 70) ∨ (107 ≤ phiM q ∧ phiM q ≤ 121)) →
            215 ≤ q ∧ q ≤ 238 := by
          decide +kernel
        have hm215 : 215 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 238 := by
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
        have hJ := joining_line hn hr m (Or.inr ⟨hm215.1, by omega⟩)
        have hml2 : (s.cpu m).l "l2" = l := by rw [← hJ.1, hmo, hτ]
        have hmH : Holds (s.cpu m) (s.g "cls" l + 1) :=
          Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨hm215.1, by omega⟩), by rw [← hml2]; exact hJ.2.1.symm⟩)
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

private def entB (p : Nat) : Bool := p == 49 || rg 54 56 p
private def relB (p : Nat) : Bool := rg 276 278 p || rg 281 307 p || rg 313 392 p
private def comB (p : Nat) : Bool := rg 15 22 p || rg 246 253 p

private def covPcs : List Nat :=
  [1, 19, 21, 22, 48, 49, 56, 244, 251, 275, 277, 278, 306, 307, 310, 329, 388, 390, 392,
   412, 413]

private def covOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" && ins.keepsW "gate" && ins.keepsW "state" &&
  (!(entB p || relB p || comB p) || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q =>
    (!entB q || entB p) &&
    (!relB p || relB q) &&
    (!comB p || comB q) &&
    (!rg 246 250 q || !rg 15 22 p)

set_option maxRecDepth 100000 in
private theorem tblCov : allPcs progL.1 443 (fun p => covPcs.contains p) covOK = true := by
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

/-! ### No enrolment under the release's chain (`NoOwe`) -/

private def oweOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "on" &&
  (!(entB p || rg 47 50 p) || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => !entB q || entB p || rg 47 50 p

set_option maxRecDepth 100000 in
private theorem tblOwe : allPcs progL.1 443 (fun p => p == 56 || p == 329) oweOK = true := by
  decide +kernel

/-- A lock comes to owe a wake only by a step of a thread under its
chain (`outerP`). -/
theorem owes_new (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {l : Nat} (hl : 1 ≤ l)
    (h : owes (step prog s k v) l) :
    owes s l ∨ (outerP (s.cpu k).pc ∧ (s.cpu k).l "l" = l) := by
  have hI := inv_reach hr
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at h; exact Or.inl h
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 329) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwe hN hx
    rw [← progL.2] at hi
    simp only [oweOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨⟨hek, kon⟩, hnl⟩, hq⟩ := ho
    rw [step_execOK hi hek] at h
    have hon : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "on" τ = s.g "on" τ :=
      congrFun (exec_keepsW kon _ _ _)
    have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
    · exact Or.inl (Or.inl ⟨τ, by rw [← hon]; exact hτ⟩)
    · by_cases hck : c = k
      · subst hck
        simp only [upd_same] at hc hlc
        have heq : entB (execInstr s.g (s.cpu c) v ins).2.pc = true := by
          unfold ent at hc; simp only [entB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq]; omega
        simp only [heq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
        have hdl : ins.def? ≠ some "l" := by
          have : (entB (s.cpu c).pc || rg 47 50 (s.cpu c).pc) = true := by
            simpa [Bool.or_eq_true] using h1
          simp only [this, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
          exact hnl
        rw [exec_frame _ _ _ _ "l" hdl] at hlc
        by_cases h47 : 47 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 50
        · exact Or.inr ⟨Or.inl h47, hlc⟩
        · have hp : 54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56 := by
            simp only [entB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at h1
            omega
          exact Or.inl (Or.inr ⟨c, by unfold ent; omega, hlc⟩)
      · simp only [upd_ne _ _ _ _ hck] at hc hlc
        exact Or.inl (Or.inr ⟨c, hc, hlc⟩)
  | true =>
    have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 329 := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hx
    rcases hx' with hp | hp
    · revert h; step_simp hp prog_eq; intro h
      rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · simp only [Store.set_def] at hτ
        by_cases eτ : τ = (s.cpu k).l "self"
        · simp [eτ] at hτ
          exact Or.inr ⟨Or.inr (by omega), hτ⟩
        · simp [eτ] at hτ
          exact Or.inl (Or.inl ⟨τ, hτ⟩)
      · by_cases hck : c = k
        · subst hck; simp [upd_same, ent] at hc
        · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inl (Or.inr ⟨c, hc, hlc⟩)
    · revert h; step_simp hp prog_eq; intro h
      rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · simp only [Store.set_def] at hτ
        by_cases eτ : τ = (s.cpu k).l "t"
        · simp [eτ] at hτ; omega
        · simp [eτ] at hτ; exact Or.inl (Or.inl ⟨τ, hτ⟩)
      · by_cases hck : c = k
        · subst hck; simp [upd_same, ent] at hc
        · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inl (Or.inr ⟨c, hc, hlc⟩)

/-- A release on its empty-turnstile exit (`308..310`), under its lock's
chain, finds the lock owing no wake; at the test before (`307`), a lock
that owes one has a turnstile. -/
def NoOwe (s : Sys n) : Prop :=
  ∀ c : Fin n, 1 ≤ (s.cpu c).l "l" →
    ((s.cpu c).pc = 307 → owes s ((s.cpu c).l "l") → (s.cpu c).l "tq" ≠ 0) ∧
    ((308 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 310) → ¬ owes s ((s.cpu c).l "l"))

private def noOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => !rg 307 310 q

set_option maxRecDepth 100000 in
private theorem tblNo : allPcs progL.1 443 (fun p => rg 306 309 p) noOK = true := by
  decide +kernel

theorem no_owe_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (ih : NoOwe s)
    (k : Fin n) (v : Nat) : NoOwe (step prog s k v) := by
  have hI := inv_reach hr
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases hN' : 443 ≤ (s.cpu c).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih c
    have hN : (s.cpu c).pc < 443 := by omega
    cases hx : rg 306 309 (s.cpu c).pc with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblNo hN hx
      rw [← progL.2] at hi
      simp only [noOK, Bool.and_eq_true, List.all_eq_true] at ho
      rw [step_execOK hi ho.1]
      have h1 := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      simp only [rg, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
      intro _
      simp only [upd_same]
      exact ⟨fun h => by omega, fun h => by omega⟩
    | true =>
      have hp : (s.cpu c).pc = 306 ∨ (s.cpu c).pc = 307 ∨ (s.cpu c).pc = 308 ∨
          (s.cpu c).pc = 309 := by
        simp only [rg, Bool.and_eq_true, decide_eq_true_eq] at hx; omega
      rcases hp with hp | hp | hp | hp
      · have hlt := fun (hl : 1 ≤ (s.cpu c).l "l") (ho : owes s ((s.cpu c).l "l")) =>
          owes_lts hn hr hl (k := c) (by omega) rfl ho
        step_simp hp prog_eq
        intro hl
        simp only [upd_same, upd_apply] at hl ⊢
        refine ⟨fun _ ho' => ?_, fun h => by simp at h⟩
        have ho : owes s ((s.cpu c).l "l") := owes_back (fun _ => rfl) (by simp [ent]) ho'
        simpa using hlt (by simpa using hl) ho
      · have h0 := ih c
        step_simp hp prog_eq
        intro hl
        by_cases htq : (s.cpu c).l "tq" = 0
        · simp only [htq, upd_same] at hl ⊢
          refine ⟨fun h => by simp [htq] at h, fun _ ho' => ?_⟩
          have ho : owes s ((s.cpu c).l "l") := owes_back (fun _ => rfl) (by simp [ent]) ho'
          exact (h0 (by simpa using hl)).1 hp ho htq
        · simp only [htq, upd_same] at hl ⊢
          exact ⟨fun h => by simp [htq] at h, fun h => by simp [htq] at h⟩
      · have h0 := ih c
        step_simp hp prog_eq
        intro hl
        simp only [upd_same, upd_apply] at hl ⊢
        refine ⟨fun h => by simp at h, fun _ ho' => ?_⟩
        have ho : owes s ((s.cpu c).l "l") := owes_back (fun _ => rfl) (by simp [ent]) ho'
        exact (h0 (by simpa using hl)).2 (by omega) ho
      · have h0 := ih c
        step_simp hp prog_eq
        intro hl
        by_cases hhg : (s.cpu c).l "hg" = 0
        · simp only [hhg, upd_same] at hl ⊢
          exact ⟨fun h => by simp [hhg] at h, fun h => by simp [hhg] at h⟩
        · simp only [hhg, upd_same] at hl ⊢
          refine ⟨fun h => by simp [hhg] at h, fun _ ho' => ?_⟩
          have ho : owes s ((s.cpu c).l "l") := owes_back (fun _ => rfl) (by simp [ent, hhg]) ho'
          exact (h0 (by simpa using hl)).2 (by omega) ho
  · have e : (step prog s k v).cpu c = s.cpu c := Model.step_cpu_other prog s k c v hck
    rw [e]
    intro hl
    have hnew : (307 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 310) →
        owes (step prog s k v) ((s.cpu c).l "l") → owes s ((s.cpu c).l "l") := by
      intro hp ho'
      rcases owes_new hr k v hl ho' with ho | ⟨hko, hkl⟩
      · exact ho
      · exfalso
        have hkH : Holds (s.cpu k) (s.g "cls" ((s.cpu c).l "l") + 1) := by
          rw [← hkl]; exact outHolds hI hko
        have hcH : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) :=
          relHolds hI (by unfold relP; omega)
        exact hck (hI.chains.one c k _ hcH hkH)
    exact ⟨fun hp ho' => (ih c hl).1 hp (hnew (by omega) ho'),
      fun hp ho' => (ih c hl).2 hp (hnew (by omega) ho')⟩

theorem no_owe_init : NoOwe (init n) := fun c _ =>
  ⟨fun h => by simp [init] at h, fun h => by simp [init] at h⟩

theorem no_owe_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : NoOwe s := by
  induction hr with
  | refl => exact no_owe_init
  | next k v hr ih => exact no_owe_step hn hr ih k v

private theorem pipe_keep {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (l : Nat)
    (hown : s.g "gate" l ≠ 0 → pipe { s with g := g', cpu := upd s.cpu k c' } l)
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
      rcases hc with h1 | h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, h2, hst c hck h3⟩)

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
    allPcs progL.1 443 (fun p => covPcs.contains p)
      (fun p ins => (ins.nextPcs p).all (fun q => q != 49 && q != 278 && q != 307)) = true := by
  decide +kernel

theorem cov_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hC : Cover s)
    (k : Fin n) (v : Nat) : Cover (step prog s k v) := by
  have hI := inv_reach hr
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hC
  have hN : (s.cpu k).pc < 443 := by omega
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
    obtain ⟨⟨⟨hEnt, hRel⟩, hCom⟩, h246⟩ := h1
    have hon : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "on" τ = s.g "on" τ :=
      congrFun (exec_keepsW kon _ _ _)
    have hown : ∀ l, (execInstr s.g (s.cpu k) v ins).1 "gate" l = s.g "gate" l :=
      congrFun (exec_keepsW kown _ _ _)
    have hst : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "state" τ = s.g "state" τ :=
      congrFun (exec_keepsW kst _ _ _)
    have hpcNe : (s.cpu k).pc ≠ 49 ∧ (s.cpu k).pc ≠ 278 ∧ (s.cpu k).pc ≠ 307 := by
      have hne49 : (s.cpu k).pc ≠ 49 := fun e => by rw [e] at hx; simp [covPcs] at hx
      have hne274 : (s.cpu k).pc ≠ 278 := fun e => by rw [e] at hx; simp [covPcs] at hx
      have hne307 : (s.cpu k).pc ≠ 307 := fun e => by rw [e] at hx; simp [covPcs] at hx
      exact ⟨hne49, hne274, hne307⟩
    have hpcNe' : (execInstr s.g (s.cpu k) v ins).2.pc ≠ 49 ∧
        (execInstr s.g (s.cpu k) v ins).2.pc ≠ 278 ∧
        (execInstr s.g (s.cpu k) v ins).2.pc ≠ 307 := by
      have hq' := List.all_eq_true.1 hne _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq'
      exact ⟨hq'.1.1, hq'.1.2, hq'.2⟩
    intro l hl ho'
    have ho : owes s l := owes_back hon (fun he => by
      have heq : entB (execInstr s.g (s.cpu k) v ins).2.pc = true := by
        unfold ent at he; simp only [entB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]; omega
      simp only [heq, Bool.not_true, Bool.false_or] at hEnt
      have hdl : ins.def? ≠ some "l" := by
        simp only [hEnt, Bool.true_or, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
        exact hnl
      refine ⟨?_, exec_frame _ _ _ _ "l" hdl⟩
      simp only [entB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hEnt
      have hne49' := hpcNe'.1
      unfold ent at he ⊢; omega) ho'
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
      rcases hCom with h15 | h246'
      · exact Or.inl h15
      · by_cases h50 : 251 ≤ (execInstr s.g (s.cpu k) v ins).2.pc
        · exact Or.inr (Or.inl ⟨h50, by omega⟩)
        · have hq246 : rg 246 250 (execInstr s.g (s.cpu k) v ins).2.pc = true := by
            simp [rg]; omega
          have hnot15 : ¬ (15 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 22) := by
            intro h15
            have hr15 : rg 15 22 (s.cpu k).pc = true := by simp [rg]; omega
            simp [hq246, hr15] at h246
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases hck with h1 | h1 | ⟨_, _, h1⟩
            · exact absurd h1 hnot15
            · exfalso
              have hback : ∀ p, 251 ≤ p ∧ p ≤ 253 → ∀ i, prog[p]? = some i →
                  (i.nextPcs p).all (fun q => !rg 246 250 q) = true := by
                intro p hp i hi
                have : p = 251 ∨ p = 252 ∨ p = 253 := by omega
                rcases this with e | e | e <;> subst e <;> rw [prog_eq] at hi <;>
                  simp at hi <;> subst hi <;> decide
              have := List.all_eq_true.1 (hback _ h1 ins hi) _
                (Wait.exec_pc_mem s.g (s.cpu k) v ins)
              simp [hq246] at this
            · exact h1
          exact Or.inr (Or.inr ⟨by omega, by omega, by rw [hst, hid']; exact hstW⟩)
  | true =>
    simp only [covPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · -- 1: state[k+1] := 1
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun c hck hw => ?_) (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id ≠ (s.cpu k).id := by
        rw [hI.ids c, hI.ids k]; intro e; exact hck (Fin.ext e)
      simp [Store.set_def, hne, hw]
    · -- 19: br tt 259 -> 20 (stays in com)
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
        (fun _ hkl => pipe_self (Or.inr (Or.inl (by simp))) hkl) (hC l hl ho)
    · -- 21: br (go = 0) 254: to the compare-and-swap, or the gate is held
      have hG := (ginv_reach hr).cpu k
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (fun he => by exfalso; unfold ent at he; dsimp only at he; rcases he with ⟨h, -⟩ | h | h | h <;> split at h <;> omega) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun _ hkl => ?_) (hC l hl ho)
      by_cases hgo : (s.cpu k).l "go" = 0
      · exact pipe_self (Or.inr (Or.inl (by simp [hgo]))) hkl
      · refine Or.inl ?_
        have hg := (hG.gateG (Or.inl hp) hgo).1
        show s.g "gate" l ≠ 0
        rw [← hkl, hg]; omega
    · -- 22: the gate's compare-and-swap
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        have ho : owes s l := owes_back (fun _ => by simp [Store.set_def])
          (by simp [ent, lostG, upd_apply]) ho'
        exact pipe_keep l (fun h => Or.inl (by
            show (s.g.set "gate" ((s.cpu k).l "l") ((s.cpu k).l "self")) "gate" l ≠ 0
            rw [Store.set_def]; split
            · rw [hself]; omega
            · exact h))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => Or.inl (by rw [← hkl]; simp [Store.set_def, hself])) (hC l hl ho)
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
            (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 48: the gate's compare-and-swap
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · step_simp hp prog_eq
        simp only [h0, ↓reduceIte]
        intro l hl ho'
        have ho : owes s l := owes_back (fun _ => by simp [Store.set_def])
          (by simp [ent, lostG, upd_apply]) ho'
        exact pipe_keep l (fun h => Or.inl (by
            show (s.g.set "gate" ((s.cpu k).l "l") ((s.cpu k).l "self")) "gate" l ≠ 0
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
            (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 49: the test of the second compare-and-swap
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (fun he => by
        by_cases g0 : (s.cpu k).l "gt" = 0
        · simp [ent, g0] at he
        · by_cases gs : (s.cpu k).l "gt" = (s.cpu k).l "self"
          · simp [ent, gs] at he
          · exact ⟨Or.inl ⟨hp, g0, gs⟩, rfl⟩) ho'
      exact pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw)
        (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 56: on[self] := l
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := by
        rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · simp only [Store.set_def] at hτ
          by_cases eτ : τ = (s.cpu k).l "self"
          · simp [eτ] at hτ
            exact Or.inr ⟨k, Or.inr (Or.inr (Or.inr hp)), hτ⟩
          · simp [eτ] at hτ
            exact Or.inl ⟨τ, hτ⟩
        · by_cases hck : c = k
          · subst hck; simp [upd_same, ent] at hc
          · simp only [upd_ne _ _ _ _ hck] at hc hlc; exact Or.inr ⟨c, hc, hlc⟩
      exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun _ _ hw => by simp [Store.set_def]; exact hw)
        (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
    · -- 244: a store to `state[self]`
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 251: a store to `state[self]`
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun _ hkl => pipe_self (Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)))
          (by simp [upd_apply, hkl])) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 275: a store to the gate; the release stays active
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      by_cases e : l = (s.cpu k).l "l"
      · exact pipe_self (Or.inl (by unfold relActive; dsimp only; omega)) (by simp [upd_apply, e])
      · exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def, e, h]))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 277: w := waiters[l], the second look
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun _ hkl => ?_) (hC l hl ho)
      have hw : s.g "waiters" ((s.cpu k).l "l") = 1 := by
        rw [hkl]; exact owes_waiters hn hr hl ho
      exact pipe_self (Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩)))
        (by simp [upd_apply, hkl])
    · -- 278: br (w = 0) 281
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (fun he => by exfalso; unfold ent at he; dsimp only at he; rcases he with ⟨h, -⟩ | h | h | h <;> split at h <;> omega) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun hrc hkl => ?_) (hC l hl ho)
      have hw : (s.cpu k).l "w" ≠ 0 := by
        rcases hrc with h | h
        · unfold relActive at h; omega
        · unfold com at h; omega
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inl (by simp [hw]))))) hkl
    · -- 306: tq := lts[l]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun _ hkl => ?_) (hC l hl ho)
      have hlts : s.g "lts" ((s.cpu k).l "l") ≠ 0 := by
        rw [hkl]; exact owes_lts hn hr hl (by omega) hkl ho
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hlts]⟩)))))
        (by simp [upd_apply, hkl])
    · -- 307: br (tq = 0) 313
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => rfl) (fun he => by exfalso; unfold ent at he; dsimp only at he; rcases he with ⟨h, -⟩ | h | h | h <;> split at h <;> omega) ho'
      refine pipe_keep l (fun h => Or.inl h) (fun _ _ hw => hw) (fun hrc hkl => ?_) (hC l hl ho)
      have htq : (s.cpu k).l "tq" ≠ 0 := by
        rcases hrc with h | h
        · unfold relActive at h; omega
        · unfold com at h; omega
      exact pipe_self (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by simp [htq])))))) hkl
    · -- 310: the empty-turnstile exit frees the gate: the lock owes nothing
      have hNo := no_owe_reach hn hr k
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      by_cases e : l = (s.cpu k).l "l"
      · subst e; exact absurd ho ((hNo hl).2 (by omega))
      · exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def, e, h]))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 329: on[t] := 0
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
    · -- 388: a store to the gate; the release stays active
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      by_cases e : l = (s.cpu k).l "l"
      · exact pipe_self (Or.inl (by unfold relActive; dsimp only; omega)) (by simp [upd_apply, e])
      · exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def, e, h]))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 390: a store to the gate; the release stays active
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      by_cases e : l = (s.cpu k).l "l"
      · exact pipe_self (Or.inl (by unfold relActive; dsimp only; omega)) (by simp [upd_apply, e])
      · exact pipe_keep l (fun h => Or.inl (by simp [Store.set_def, e, h]))
          (fun _ _ hw => by simp [Store.set_def]; exact hw)
          (fun _ hkl => absurd hkl.symm e) (hC l hl ho)
    · -- 392: cas state[t] 0 3 (wakes j into com)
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
        exact Or.inr (Or.inr ⟨hjp.1, hjp.2, by rw [hI.ids j]; simp [Store.set_def, hj, WAKING]⟩)
    · -- 412: a store to `state[self]`
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
      have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hI.ids c, hself]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne, hw]
    · -- 413: a store to `state[self]`
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      intro l hl ho'
      have ho : owes s l := owes_back (fun _ => by simp [Store.set_def]) (by simp [ent]) ho'
      refine pipe_keep l (fun h => Or.inl (by simp [Store.set_def]; exact h))
        (fun c hck hw => ?_) (fun h _ => by rcases h with h | h <;> (try unfold relActive at h) <;> (try unfold com at h) <;> omega) (hC l hl ho)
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

/-- A sound starting state of `gatelock.prog`: `n ≤ MAX_CPUS` and reachable from `init n`. -/
def Sound (s : Sys n) : Prop :=
  n ≤ MAX_CPUS ∧ Reach prog (init n) s

/-- Lock `l` was just taken: a CPU's compare-and-swap of the owner word
(pc `254`), which it comes to holding the gate and which never loses
(`concurrency/gatelock_gate.lean`, `owner_cas_wins`), has run. -/
def acq (s : Sys n) (l : Nat) : Prop :=
  ∃ c : Fin n, (s.cpu c).l "l" = l ∧ (s.cpu c).pc = 255

/-- CPU `c` is inside `adaptive_acquire(l)` and has not yet taken the
lock: from the entry through the compare-and-swap of the owner word. -/
def wants (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (15 ≤ c.pc ∧ c.pc ≤ 254)

/-- Test-harness discipline: a CPU holding a lock (`top ≠ 0`) chooses `op = 1`
(release its top lock) rather than looping on non-release operations. -/
def GoodOp (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc = 7 ∨ (s.cpu c).pc = 266) →
    (s.cpu c).l "top" ≠ 0 → (s.cpu c).l "op" = 1

/-- A holder of `l` is not blocked inside a nested `acquire` (`8..258` outside
straight-line `pushing`). -/
def NoNest (s : Sys n) (l : Nat) : Prop :=
  ∀ c : Fin n, s.g "owner" l = c.val + 1 →
    ¬ (8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 258 ∧ ¬ pushing (s.cpu c))

/-- Lock `l` is wanted and not yet taken, under `GoodOp` and `NoNest`. -/
structure Want (s : Sys n) (l : Nat) : Prop where
  lock : 1 ≤ l ∧ l ≤ NLOCKS
  good : GoodOp s
  nest : NoNest s l
  some : ∃ c : Fin n, wants (s.cpu c) l
  fresh : ¬ acq s l

/-- A free lock stays free until the owner word's compare-and-swap takes
it (`acq`). -/
theorem owner_stays (k : Fin n) (v : Nat) {l : Nat} (hna : ¬ acq (step prog s k v) l)
    (h0 : s.g "owner" l = 0) : (step prog s k v).g "owner" l = 0 := by
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h0
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 254 || (s.cpu k).pc == 271) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwnW hN hx
    rw [← progL.2] at hi
    simp only [ownW, Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    dsimp only
    rw [congrFun (exec_keepsW ho.2 s.g (s.cpu k) v) l]
    exact h0
  | true =>
    have hx' : (s.cpu k).pc = 254 ∨ (s.cpu k).pc = 271 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp
    · by_cases e : (s.cpu k).l "l" = l
      · exfalso
        refine hna ⟨k, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, e]
        · step_simp hp prog_eq; simp
      · step_simp hp prog_eq
        by_cases h1 : s.g "owner" ((s.cpu k).l "l") = 0
        · simp [h1, Store.set_def, Ne.symm e, h0]
        · simp [h1, h0]
    · step_simp hp prog_eq
      simp only [Store.set_def]
      split
      · rfl
      · exact h0

private def wB (p : Nat) : Bool := rg 15 254 p

private def wantsOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (!wB p || (ins.def? != some "l" && (ins.nextPcs p).all fun q => wB q))

set_option maxRecDepth 100000 in
private theorem tblW :
    allPcs progL.1 443 (fun p => p == 19 || p == 254) wantsOK = true := by
  decide +kernel

/-- Stepping out of `wants c l` is the compare-and-swap of the owner word
at `254`, which takes `l` (`acq`). -/
theorem wants_step {l : Nat} {c : Fin n} (hw : wants (s.cpu c) l) (k : Fin n) (v : Nat) :
    wants ((step prog s k v).cpu c) l ∨ acq (step prog s k v) l := by
  by_cases hck : c = k
  · subst hck
    have hN : (s.cpu c).pc < 443 := by unfold wants at hw; omega
    cases hx : ((s.cpu c).pc == 19 || (s.cpu c).pc == 254) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblW hN hx
      rw [← progL.2] at hi
      simp only [wantsOK, Bool.and_eq_true] at ho
      have hwb : wB (s.cpu c).pc = true := by
        unfold wants at hw; simp only [wB, rg, Bool.and_eq_true, decide_eq_true_eq]; omega
      have ho2 := ho.2
      simp only [hwb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true] at ho2
      rw [step_execOK hi ho.1]
      simp only [upd_same]
      have hq := ho2.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      simp only [wB, rg, Bool.and_eq_true, decide_eq_true_eq] at hq
      left
      exact ⟨by rw [exec_frame _ _ _ _ "l" ho2.1]; exact hw.1, hq⟩
    | true =>
      have hx' : (s.cpu c).pc = 19 ∨ (s.cpu c).pc = 254 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · left; step_simp hp prog_eq; simp [wants, hw.1]
      · right
        refine ⟨c, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, hw.1]
        · step_simp hp prog_eq; simp
  · left; rw [step_other k c v hck]; exact hw

private def nnOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner" &&
  (ins.nextPcs p).all fun q => !rg 8 258 q || rg 8 258 p

set_option maxRecDepth 100000 in
private theorem tblNN :
    allPcs progL.1 443 (fun p => p == 7 || p == 254 || p == 255 || p == 256 || p == 271)
      nnOK = true := by
  decide +kernel

/-- `NoNest` is preserved by every step from a `GoodOp` state. -/
theorem noNest_step (hr : Reach prog (init n) s) {l : Nat} (hg : GoodOp s)
    (hn : NoNest s l) (k : Fin n) (v : Nat) : NoNest (step prog s k v) l := by
  have hI := inv_reach hr
  have hG := (ginv_reach hr).cpu k
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hn
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 7 || (s.cpu k).pc == 254 || (s.cpu k).pc == 255 ||
      (s.cpu k).pc == 256 || (s.cpu k).pc == 271) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblNN hN hx
    rw [← progL.2] at hi
    simp only [nnOK, Bool.and_eq_true, List.all_eq_true] at ho
    rw [step_execOK hi ho.1.1]
    have hown : (execInstr s.g (s.cpu k) v ins).1 "owner" l = s.g "owner" l :=
      congrFun (exec_keepsW ho.1.2 _ _ _) l
    intro c hco ⟨h8, h258, hnp⟩
    dsimp only at hco
    rw [hown] at hco
    by_cases hck : c = k
    · subst hck
      simp only [upd_same] at h8 h258 hnp
      have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      have hqr : rg 8 258 (execInstr s.g (s.cpu c) v ins).2.pc = true := by simp [rg]; omega
      simp only [hqr, Bool.not_true, Bool.false_or] at hq
      have hq' : 8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 258 := by simpa [rg] using hq
      have hnp0 : ¬ pushing (s.cpu c) := fun hp0 => by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
        unfold pushing at hp0; omega
      exact hn c hco ⟨hq'.1, hq'.2, hnp0⟩
    · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp
      exact hn c hco ⟨h8, h258, hnp⟩
  | true =>
    have hx' : (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 254 ∨ (s.cpu k).pc = 255 ∨
        (s.cpu k).pc = 256 ∨ (s.cpu k).pc = 271 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp | hp | hp
    · -- pc 7: if owner[l] = k+1, ownsA gives top ≠ 0, GoodOp gives op = 1, so 7 -> 266
      step_simp hp prog_eq
      intro c hco ⟨h8, h258, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same] at h8 h258
        have htop : (s.cpu c).l "top" ≠ 0 :=
          ((hI.cpu c).ownsA (Or.inl (by omega)) l (by rw [hI.ids c]; exact hco)).1
        have hop : (s.cpu c).l "op" = 1 := hg c (Or.inl hp) htop
        simp [hop] at h258
      · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp; exact hn c hco ⟨h8, h258, hnp⟩
    · -- pc 254: the owner word's compare-and-swap wins; its CPU is pushing
      have h0 : s.g "owner" ((s.cpu k).l "l") = 0 := (hG.gateH (by omega)).2
      step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      intro c hco ⟨h8, h258, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same, pushing, upd_apply] at hnp
        exact hnp (Or.inl ⟨trivial, trivial⟩)
      · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp
        simp only [Store.set_def] at hco
        by_cases el : l = (s.cpu k).l "l"
        · simp [el] at hco
          rw [(hI.cpu k).selfId (by omega), hI.ids k] at hco
          exact absurd (Fin.ext (by omega)) hck
        · simp [el] at hco; exact hn c hco ⟨h8, h258, hnp⟩
    · -- pc 255: it won
      have h0 := hG.oldZ hp
      step_simp hp prog_eq
      intro c hco ⟨h8, h258, hnp⟩
      by_cases hck : c = k
      · subst hck
        simp only [upd_same, h0, pushing] at hnp
        exact hnp (Or.inr (Or.inl (by simp)))
      · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp; exact hn c hco ⟨h8, h258, hnp⟩
    · -- pc 256 -> 259
      step_simp hp prog_eq
      intro c hco ⟨h8, h258, hnp⟩
      by_cases hck : c = k
      · subst hck; simp [upd_same] at h258
      · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp; exact hn c hco ⟨h8, h258, hnp⟩
    · -- pc 271: owner[l'] := 0
      step_simp hp prog_eq
      intro c hco ⟨h8, h258, hnp⟩
      simp only [Store.set_def] at hco
      by_cases el : l = (s.cpu k).l "l"
      · simp [el] at hco
      · simp [el] at hco
        by_cases hck : c = k
        · subst hck; simp [upd_same] at h258
        · simp only [upd_ne _ _ _ _ hck] at h8 h258 hnp; exact hn c hco ⟨h8, h258, hnp⟩

/-- **A step that ends `Want` (while `GoodOp` still holds) is a CAS that takes `l` (`acq`).** -/
theorem want_exit (hr : Reach prog (init n) s) {l : Nat} (hW : Want s l)
    (k : Fin n) (v : Nat) (hg : GoodOp (step prog s k v))
    (hd : ¬ Want (step prog s k v) l) : acq (step prog s k v) l := by
  refine Classical.byContradiction fun hna => hd ?_
  obtain ⟨c, hc⟩ := hW.some
  exact ⟨hW.lock, hg, noNest_step hr hW.good hW.nest k v,
    ⟨c, (wants_step hc k v).resolve_right hna⟩, hna⟩

/-! ## Section 4: whom the gate names while the lock is wanted -/

/-- A thread acquiring `l` does not own it: `l`'s class is above its top's. -/
theorem not_own_wanted (hI : Inv s) (c : Fin n) (hp : 15 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 254) :
    s.g "owner" ((s.cpu c).l "l") ≠ c.val + 1 := by
  intro ho
  have hC := hI.cpu c
  have h1 := hC.ownsA (Or.inl hp.2) _ (by rw [hI.ids c]; exact ho)
  have h2 := hC.ncK (by omega)
  have h3 := hC.lAbove (by omega)
  have h4 := (hC.tcK (Or.inl (by omega))).2 h1.1
  omega

/-- A thread on its block path, to its sleep (`54..245`), is not the one
its lock's gate names. -/
theorem blocked_not_named (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (c : Fin n)
    (hp : 54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245) :
    s.g "gate" ((s.cpu c).l "l") ≠ c.val + 1 := by
  intro hg
  rcases gate_back hn hr c _ hg with ho | ⟨_, hh⟩
  · exact not_own_wanted (inv_reach hr) c (by omega) ho
  · unfold holdP at hh; omega

/-- The release that handed its gate to thread `τ` on lock `l` stands
between the hand and its wake of `τ`. -/
def handing (c : Cpu) (τ l : Nat) : Prop :=
  (c.pc = 389 ∨ c.pc = 391 ∨ c.pc = 392) ∧ c.l "t" = τ ∧ c.l "l" = l

/-- **A sleeper handed the gate is woken, or about to be**: a thread in
its sleep loop that its lock's gate names is `WAKING`, or the release
that handed it the gate has not yet run its wake. -/
def HandPend (s : Sys n) : Prop :=
  ∀ j : Fin n, (246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250) →
    s.g "gate" ((s.cpu j).l "l") = j.val + 1 →
    s.g "state" (j.val + 1) = WAKING ∨
    ∃ r : Fin n, handing (s.cpu r) (j.val + 1) ((s.cpu j).l "l")

private def hpPcs : List Nat :=
  [1, 22, 48, 244, 245, 251, 275, 310, 388, 389, 390, 391, 392, 412, 413]

private def hpOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "gate" && ins.keepsW "state" &&
  (!rg 246 250 p || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => !rg 246 250 q || rg 246 250 p

set_option maxRecDepth 100000 in
private theorem tblHP : allPcs progL.1 443 (fun p => hpPcs.contains p) hpOK = true := by
  decide +kernel

/-- A step of `k` that leaves the gate and the state words alone, and
`k` neither in nor entering the sleep loop nor handing. -/
private theorem hp_other {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (ih : HandPend s)
    (hpc : ¬ (246 ≤ c'.pc ∧ c'.pc ≤ 250))
    (hk : ¬ ((s.cpu k).pc = 389 ∨ (s.cpu k).pc = 391 ∨ (s.cpu k).pc = 392))
    (hgate : ∀ (j : Fin n), j ≠ k → g' "gate" ((s.cpu j).l "l") = j.val + 1 →
      s.g "gate" ((s.cpu j).l "l") = j.val + 1)
    (hst : ∀ (j : Fin n), j ≠ k → s.g "state" (j.val + 1) = WAKING →
      g' "state" (j.val + 1) = WAKING) :
    HandPend { s with g := g', cpu := upd s.cpu k c' } := by
  intro j hp hg
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same] at hp; exact absurd hp hpc
  · simp only [upd_ne _ _ _ _ hjk] at hp hg ⊢
    rcases ih j hp (hgate j hjk hg) with hw | ⟨r, hr⟩
    · exact Or.inl (hst j hjk hw)
    · have hrk : r ≠ k := fun e => by subst e; exact hk hr.1
      exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩

theorem hand_pend_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (ih : HandPend s)
    (k : Fin n) (v : Nat) : HandPend (step prog s k v) := by
  have hI := inv_reach hr
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
  have hN : (s.cpu k).pc < 443 := by omega
  have hidne : ∀ j : Fin n, j ≠ k → j.val + 1 ≠ k.val + 1 := fun j hjk e =>
    hjk (Fin.ext (by omega))
  cases hx : hpPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblHP hN hx
    rw [← progL.2] at hi
    simp only [hpOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨⟨⟨hek, kg⟩, kst⟩, hnl⟩, hq⟩ := ho
    rw [step_execOK hi hek]
    have hgate : ∀ y, (execInstr s.g (s.cpu k) v ins).1 "gate" y = s.g "gate" y :=
      congrFun (exec_keepsW kg _ _ _)
    have hst : ∀ τ, (execInstr s.g (s.cpu k) v ins).1 "state" τ = s.g "state" τ :=
      congrFun (exec_keepsW kst _ _ _)
    have hkpc : ¬ ((s.cpu k).pc = 389 ∨ (s.cpu k).pc = 391 ∨ (s.cpu k).pc = 392) := by
      intro e; rcases e with e | e | e <;> rw [e] at hx <;> simp [hpPcs] at hx
    intro j hp hg
    dsimp only at hg ⊢
    rw [hgate] at hg; rw [hst]
    by_cases hjk : j = k
    · subst hjk
      simp only [upd_same] at hp hg ⊢
      have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu j) v ins)
      have hqr : rg 246 250 (execInstr s.g (s.cpu j) v ins).2.pc = true := by simp [rg]; omega
      simp only [hqr, Bool.not_true, Bool.false_or] at h1
      simp only [h1, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hnl
      rw [exec_frame _ _ _ _ "l" hnl] at hg ⊢
      rcases ih j (by simpa [rg] using h1) hg with hw | ⟨r, hr⟩
      · exact Or.inl hw
      · have hrk : r ≠ j := fun e => by subst e; exact hkpc hr.1
        exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · simp only [upd_ne _ _ _ _ hjk] at hp hg ⊢
      rcases ih j hp hg with hw | ⟨r, hr⟩
      · exact Or.inl hw
      · have hrk : r ≠ k := fun e => by subst e; exact hkpc hr.1
        exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
  | true =>
    simp only [hpPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have hselfA : (17 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 258) → (s.cpu k).l "self" = k.val + 1 :=
      fun h => by rw [(hI.cpu k).selfId h, hI.ids k]
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 1: state[k+1] := 1
      have hid := hI.ids k
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun _ _ h => h) (fun j hjk hw => by
        have hv : (j : Nat) ≠ k := fun e => hjk (Fin.ext e)
        simp [Store.set_def, hid, hv, hw])
    · -- 22: the gate's compare-and-swap writes the thread's own name
      have hself := hselfA (by omega)
      step_simp hp prog_eq
      refine hp_other ih (by simp) (by omega) (fun j hjk h => ?_) (fun j _ hw => by
        by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, hw])
      have := hidne j hjk
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte, Store.set_def] at h; split at h
        · omega
        · exact h
      · simpa [h0] using h
    · -- 48
      have hself := hselfA (by omega)
      step_simp hp prog_eq
      refine hp_other ih (by simp) (by omega) (fun j hjk h => ?_) (fun j _ hw => by
        by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, hw])
      have := hidne j hjk
      by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte, Store.set_def] at h; split at h
        · omega
        · exact h
      · simpa [h0] using h
    · -- 244: state[self] := 0
      have hself := hselfA (by omega)
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun _ _ h => by simpa [Store.set_def] using h)
        (fun j hjk hw => by
          have hv : (j : Nat) ≠ k := fun e => hjk (Fin.ext e)
          simp [Store.set_def, hself, hv, hw])
    · -- 245: into the sleep loop, not named
      have hnn := blocked_not_named hn hr k (by omega)
      step_simp hp prog_eq
      intro j hpj hg
      by_cases hjk : j = k
      · subst hjk
        simp only [upd_same, Store.set_def] at hg
        exact absurd (by simpa using hg) hnn
      · simp only [upd_ne _ _ _ _ hjk] at hpj hg ⊢
        rcases ih j hpj (by simpa [Store.set_def] using hg) with hw | ⟨r, hr⟩
        · exact Or.inl (by simpa [Store.set_def] using hw)
        · have hrk : r ≠ k := fun e => by subst e; have := hr.1; omega
          exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · -- 251: state[self] := 1
      have hself := hselfA (by omega)
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun _ _ h => by simpa [Store.set_def] using h)
        (fun j hjk hw => by
          have hv : (j : Nat) ≠ k := fun e => hjk (Fin.ext e)
          simp [Store.set_def, hself, hv, hw])
    · -- 275: gate[l] := 0
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun j _ h => by
        simp only [Store.set_def] at h; split at h
        · omega
        · exact h) (fun _ _ hw => by simpa [Store.set_def] using hw)
    · -- 310
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun j _ h => by
        simp only [Store.set_def] at h; split at h
        · omega
        · exact h) (fun _ _ hw => by simpa [Store.set_def] using hw)
    · -- 388: gate[l] := t: the release now hands
      step_simp hp prog_eq
      intro j hpj hg
      by_cases hjk : j = k
      · subst hjk; simp [upd_same] at hpj
      · simp only [upd_ne _ _ _ _ hjk] at hpj hg ⊢
        simp only [Store.set_def] at hg
        by_cases e : (s.cpu j).l "l" = (s.cpu k).l "l"
        · simp only [e, ↓reduceIte] at hg
          exact Or.inr ⟨k, by simp [upd_apply], by simpa [upd_apply] using hg,
            by simp [upd_apply, e]⟩
        · simp only [e, ↓reduceIte] at hg
          rcases ih j hpj hg with hw | ⟨r, hr⟩
          · exact Or.inl (by simpa [Store.set_def] using hw)
          · have hrk : r ≠ k := fun e => by subst e; have := hr.1; omega
            exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · -- 389 -> 391
      step_simp hp prog_eq
      intro j hpj hg
      by_cases hjk : j = k
      · subst hjk; simp [upd_same] at hpj
      · simp only [upd_ne _ _ _ _ hjk] at hpj hg ⊢
        rcases ih j hpj hg with hw | ⟨r, hr⟩
        · exact Or.inl hw
        · by_cases hrk : r = k
          · subst hrk; exact Or.inr ⟨r, by simp [handing, upd_apply, hr.2.1, hr.2.2]⟩
          · exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · -- 390: gate[l] := 0
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun j _ h => by
        simp only [Store.set_def] at h; split at h
        · omega
        · exact h) (fun _ _ hw => by simpa [Store.set_def] using hw)
    · -- 391 -> 392
      step_simp hp prog_eq
      intro j hpj hg
      by_cases hjk : j = k
      · subst hjk; simp [upd_same] at hpj
      · simp only [upd_ne _ _ _ _ hjk] at hpj hg ⊢
        rcases ih j hpj hg with hw | ⟨r, hr⟩
        · exact Or.inl hw
        · by_cases hrk : r = k
          · subst hrk; exact Or.inr ⟨r, by simp [handing, upd_apply, hr.2.1, hr.2.2]⟩
          · exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · -- 392: the wake
      have hbl := wake_finds_blocked hn hr k hp
      step_simp hp prog_eq
      simp only [hbl, BLOCKED, ↓reduceIte]
      intro j hpj hg
      by_cases hjk : j = k
      · subst hjk; simp [upd_same] at hpj
      · simp only [upd_ne _ _ _ _ hjk] at hpj hg ⊢
        rcases ih j hpj (by simpa [Store.set_def] using hg) with hw | ⟨r, hr⟩
        · refine Or.inl ?_
          simp only [Store.set_def]; split
          · rfl
          · exact hw
        · by_cases hrk : r = k
          · subst hrk
            exact Or.inl (by simp [Store.set_def, hr.2.1, WAKING])
          · exact Or.inr ⟨r, by simpa [upd_apply, hrk] using hr⟩
    · -- 412: state[self] := 2
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun _ _ h => by simpa [Store.set_def] using h)
        (fun j hjk hw => by
          have hv : (j : Nat) ≠ k := fun e => hjk (Fin.ext e)
          simp [Store.set_def, hself, hv, hw])
    · -- 413: state[self] := 1
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfOff (by omega), hI.ids k]
      step_simp hp prog_eq
      exact hp_other ih (by simp) (by omega) (fun _ _ h => by simpa [Store.set_def] using h)
        (fun j hjk hw => by
          have hv : (j : Nat) ≠ k := fun e => hjk (Fin.ext e)
          simp [Store.set_def, hself, hv, hw])

theorem hand_pend_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : HandPend s := by
  induction hr with
  | refl => intro j hp; simp [init] at hp
  | next k v hr ih => exact hand_pend_step hn hr ih k v

/-! ## Section 5: the free phase (`owner[l] = 0`, `gate[l] = 0`) — `awake`, `relReady`, `bcand`, `brk`, `baw` -/

/-- Upper bound on `rank DEPTH s c` for an awake thread in `34..48`. -/
def ACQ_SLOW (n : Nat) : Nat := LEND_WAIT n 1 + LEND_SECTION_MAX n 1

/-- Upper bound on a free-phase candidate's rank (`awake` or `relReady`). -/
def PHASE_FREE_MAX (n : Nat) : Nat := ACQ_SLOW n + 6 + LEND_WAIT n 1 + LEND_POP

/-- Upper bound on the rank of a thread that holds the gate on its way
to the owner word, or was handed the gate asleep. -/
def GA_MAX : Nat := 21

/-- Upper bound on the rank of a release that still holds the gate, on
its slow path. -/
def GREL (n : Nat) : Nat := GA_MAX + PHASE_FREE_MAX n + 5 + LEND_WAIT n 1 + LEND_POP

/-- Upper bound on the phases with the owner word clear: the gate named
(a release that has not freed it, a thread on its way to the owner word,
a sleeper handed it) or free. -/
def PHASE_B_MAX (n : Nat) : Nat := GREL n + 4

/-- Budget for releasing a higher-class nested lock (`272..402`). -/
def REL_TAIL (n : Nat) : Nat := LEND_WAIT n 1 + LEND_POP + 10

/-- Budget for holder non-release steps (`pushing`, `259..271`, `403..442`, `5..7`). -/
def HOLD_STEP (S D : Nat) : Nat := S + D + 24

/-- **Total symbolic bound on awaited steps to take a wanted lock.**
Up to `NCLASS - 1 = 2` nested locks above `l`, each taking at most
`HOLD_STEP S D + REL_TAIL n` steps to release, plus `HOLD_STEP S D` for `l`
itself, plus `PHASE_B_MAX n` for the phases with the owner word clear. -/
def ACQ_MAX (n S D : Nat) : Nat :=
  PHASE_B_MAX n + (NCLASS - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D

/-- Bound on `rank DEPTH s c` for `34 ≤ c.pc ≤ 48`. -/
theorem rank_acq_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (j : Fin n) (hp : 34 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 48) :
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
  by_cases h41 : (s.cpu j).pc ≤ 41
  · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    have hkP : kP (s.cpu j).pc = 1 := by unfold kP; split <;> omega
    have htP : tPre n (kP (s.cpu j).pc) s.g (s.cpu j) = LEND_WAIT n b := by
      rw [hkP]; rfl
    rw [rank_served hu, own_busy hb]; unfold dyn
    rw [htH, htP]
    unfold fut at hhf
    omega
  by_cases h46 : (s.cpu j).pc ≤ 46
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

/-- Awake candidate of the free phase for lock `l`: in `adaptive_acquire(l)`,
not blocked and not holding the gate. -/
def awake (g : Store) (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧
  ((15 ≤ c.pc ∧ c.pc ≤ 22) ∨
   (c.pc = 23 ∧ lostG c) ∨
   (26 ≤ c.pc ∧ c.pc ≤ 48) ∨
   (251 ≤ c.pc ∧ c.pc ≤ 253) ∨
   (246 ≤ c.pc ∧ c.pc ≤ 250 ∧ g "state" (c.id + 1) = WAKING))

/-- Active releaser candidate of the free phase for lock `l`: in `relActive`
and either `owes s l` holds or already past the empty-turnstile branch
(`313 ≤ pc`). -/
def relReady (s : Sys n) (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ relActive c ∧ (owes s l ∨ 313 ≤ c.pc)

/-- Candidate of the free phase (`owner[l] = 0`, `gate[l] = 0`). -/
def bcand (s : Sys n) (l : Nat) (c : Fin n) : Prop :=
  awake s.g (s.cpu c) l ∨ relReady s (s.cpu c) l

/-- Rank of a free-phase candidate `c`. -/
noncomputable def brk (s : Sys n) (c : Cpu) : Nat :=
  if 34 ≤ c.pc ∧ c.pc ≤ 48 then rank DEPTH s c
  else if c.pc = 22 then 1
  else if c.pc = 21 then 2
  else if c.pc = 20 ∨ c.pc = 253 then 3
  else if c.pc = 19 ∨ c.pc = 252 ∨ c.pc = 30 then 4
  else if c.pc = 18 ∨ c.pc = 251 ∨ c.pc = 29 then 5
  else if c.pc = 17 ∨ c.pc = 28 then 6
  else if c.pc = 16 then 7
  else if c.pc = 15 then 8
  else if c.pc = 247 then (if c.l "st2" = 0 then 10 else 6)
  else if c.pc = 250 then (if c.l "st2" = 0 then 11 else 7)
  else if c.pc = 249 then 8
  else if c.pc = 248 then 9
  else if c.pc = 246 then 12
  else if c.pc = 32 ∨ c.pc = 33 then ACQ_SLOW n + 1
  else if c.pc = 31 then ACQ_SLOW n + 2
  else if c.pc = 27 then ACQ_SLOW n + 3
  else if c.pc = 26 then ACQ_SLOW n + 4
  else if c.pc = 23 then ACQ_SLOW n + 5
  else ACQ_SLOW n + 6 + rank DEPTH s c

/-- Awaited CPU for a free-phase candidate `c`. -/
def baw (s : Sys n) (c m : Fin n) : Prop :=
  if (34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 48) ∨ (272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392) then
    LAw c s m
  else m = c

theorem brk_rel (s : Sys n) (c : Cpu) (hp : 272 ≤ c.pc ∧ c.pc ≤ 392) :
    brk s c = ACQ_SLOW n + 6 + rank DEPTH s c := by
  unfold brk
  simp only [show ¬ (34 ≤ c.pc ∧ c.pc ≤ 48) by omega, show c.pc ≠ 22 by omega,
    show c.pc ≠ 21 by omega, show ¬ (c.pc = 20 ∨ c.pc = 253) by omega,
    show ¬ (c.pc = 19 ∨ c.pc = 252 ∨ c.pc = 30) by omega,
    show ¬ (c.pc = 18 ∨ c.pc = 251 ∨ c.pc = 29) by omega,
    show ¬ (c.pc = 17 ∨ c.pc = 28) by omega, show c.pc ≠ 16 by omega, show c.pc ≠ 15 by omega,
    show c.pc ≠ 247 by omega, show c.pc ≠ 250 by omega, show c.pc ≠ 249 by omega,
    show c.pc ≠ 248 by omega, show c.pc ≠ 246 by omega,
    show ¬ (c.pc = 32 ∨ c.pc = 33) by omega, show c.pc ≠ 31 by omega, show c.pc ≠ 27 by omega,
    show c.pc ≠ 26 by omega, show c.pc ≠ 23 by omega, ↓reduceIte]

/-- Bounds on `brk`: positive and within `PHASE_FREE_MAX n`. -/
theorem brk_bd (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {c : Fin n}
    (hb : bcand s l c) : 0 < brk s (s.cpu c) ∧ brk s (s.cpu c) ≤ PHASE_FREE_MAX n := by
  have hslowGe : 12 ≤ ACQ_SLOW n := by
    have := ten_ge n 1; unfold ACQ_SLOW LEND_OWN at *; omega
  unfold PHASE_FREE_MAX
  rcases hb with ⟨_, ha⟩ | ⟨_, hrel, _⟩
  · by_cases h34 : 34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 48
    · have hbr34 : brk s (s.cpu c) = rank DEPTH s (s.cpu c) := by
        unfold brk; simp only [eq_true h34, ↓reduceIte]
      rw [hbr34]
      have hpos := rank_pos DEPTH s (c := s.cpu c) (Or.inl ⟨h34.1, by omega⟩)
      have hle := rank_acq_le hn hr c h34
      exact ⟨hpos, by omega⟩
    · have hfin : (s.cpu c).pc = 15 ∨ (s.cpu c).pc = 16 ∨ (s.cpu c).pc = 17 ∨ (s.cpu c).pc = 18 ∨
        (s.cpu c).pc = 19 ∨ (s.cpu c).pc = 20 ∨ (s.cpu c).pc = 21 ∨ (s.cpu c).pc = 22 ∨
        (s.cpu c).pc = 23 ∨ (s.cpu c).pc = 26 ∨ (s.cpu c).pc = 27 ∨ (s.cpu c).pc = 28 ∨
        (s.cpu c).pc = 29 ∨ (s.cpu c).pc = 30 ∨ (s.cpu c).pc = 31 ∨ (s.cpu c).pc = 32 ∨
        (s.cpu c).pc = 33 ∨ (s.cpu c).pc = 246 ∨ (s.cpu c).pc = 247 ∨ (s.cpu c).pc = 248 ∨
        (s.cpu c).pc = 249 ∨ (s.cpu c).pc = 250 ∨ (s.cpu c).pc = 251 ∨ (s.cpu c).pc = 252 ∨
        (s.cpu c).pc = 253 := by
        rcases ha with h | h | h | h | h <;> omega
      unfold brk
      rcases hfin with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
        simp [hp] <;> (try split) <;> omega
  · -- relActive: 276..392
    have hpc : 272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392 := by unfold relActive at hrel; omega
    have hle := rank_rel_le hn hr c ⟨hpc.1, by omega⟩
    have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu c).l "l") + 1) (by omega)
    rw [brk_rel s _ hpc]
    omega

/-- A CPU that wants `l` and whose own compare-and-swap of the gate has
won, or that the gate was handed to and has seen it: `l`'s gate is its. -/
theorem wants_gate_free (hr : Reach prog (init n) s) {l : Nat} {c : Fin n}
    (hw : wants (s.cpu c) l) (hg0 : s.g "gate" l = 0) :
    ((s.cpu c).pc = 23 → lostG (s.cpu c)) ∧ ((s.cpu c).pc = 49 → lostG (s.cpu c)) ∧
    ¬ ((s.cpu c).pc = 24 ∨ (s.cpu c).pc = 25 ∨ (50 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 53) ∨
      (s.cpu c).pc = 254) := by
  have hG := (ginv_reach hr).cpu c
  have hI := inv_reach hr
  have hid := hI.ids c
  have hne : ¬ GHeld s.g (s.cpu c) := fun h => by
    have := h.1; rw [hw.1, hg0] at this; omega
  have hlost : ((s.cpu c).pc = 23 ∨ (s.cpu c).pc = 49) → lostG (s.cpu c) := by
    intro hp
    have hself := (hI.cpu c).selfId (by omega)
    unfold lostG
    refine ⟨fun e => hne (hG.gateW hp (Or.inl e)), fun e => hne (hG.gateW hp (Or.inr ?_))⟩
    rw [e, hself]
  exact ⟨fun hp => hlost (Or.inl hp), fun hp => hlost (Or.inr hp), fun hp => hne (hG.gateH hp)⟩

/-- In the free phase (`owner[l] = 0`, `gate[l] = 0`) under `Want s l`, a
candidate exists. -/
theorem phaseB_exists (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hW : Want s l) (hg0 : s.g "gate" l = 0) : ∃ c : Fin n, bcand s l c := by
  have hI := inv_reach hr
  obtain ⟨c0, hc0⟩ := hW.some
  by_cases ha : awake s.g (s.cpu c0) l
  · exact ⟨c0, Or.inl ha⟩
  · have h1 := hc0.1
    have h2 := hc0.2
    obtain ⟨g23, g49, gno⟩ := wants_gate_free hr hc0 hg0
    -- c0 is not awake: at 49 having lost, or in 54..250 and not woken
    have h49 : ((s.cpu c0).pc = 49 ∧ lostG (s.cpu c0)) ∨
        (54 ≤ (s.cpu c0).pc ∧ (s.cpu c0).pc ≤ 250) := by
      by_cases a1 : 15 ≤ (s.cpu c0).pc ∧ (s.cpu c0).pc ≤ 22
      · exact absurd ⟨h1, Or.inl a1⟩ ha
      · by_cases a2 : (s.cpu c0).pc = 23
        · exact absurd ⟨h1, Or.inr (Or.inl ⟨a2, g23 a2⟩)⟩ ha
        · by_cases a3 : 26 ≤ (s.cpu c0).pc ∧ (s.cpu c0).pc ≤ 48
          · exact absurd ⟨h1, Or.inr (Or.inr (Or.inl a3))⟩ ha
          · by_cases a4 : 251 ≤ (s.cpu c0).pc ∧ (s.cpu c0).pc ≤ 253
            · exact absurd ⟨h1, Or.inr (Or.inr (Or.inr (Or.inl a4)))⟩ ha
            · by_cases a5 : (s.cpu c0).pc = 49
              · exact Or.inl ⟨a5, g49 a5⟩
              · exact Or.inr ⟨by omega, by omega⟩
    have howes_or_pop : owes s l ∨ ∃ r : Fin n, relReady s (s.cpu r) l := by
      rcases h49 with h49 | h54
      · exact Or.inl (Or.inr ⟨c0, Or.inl h49, h1⟩)
      · by_cases h56 : (s.cpu c0).pc ≤ 56
        · exact Or.inl (Or.inr ⟨c0, by unfold ent; omega, h1⟩)
        · by_cases h245 : (s.cpu c0).pc ≤ 245
          · have hon := on_block_reach hn hr c0 ⟨by omega, h245⟩
            exact Or.inl (Or.inl ⟨c0.val + 1, by rw [hon, h1]⟩)
          · rcases sleep_or_pop_reach hn hr c0 ⟨by omega, h54.2⟩ with hon | hst | ⟨r, hrp, _, hrl⟩
            · exact Or.inl (Or.inl ⟨c0.val + 1, by rw [hon, h1]⟩)
            · exfalso
              exact ha ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, h54.2, by rw [hI.ids c0]; exact hst⟩)))⟩
            · exact Or.inr ⟨r, hrl.trans h1,
                Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hrp.2⟩))), Or.inr (by omega)⟩
    rcases howes_or_pop with ho | ⟨r, hr⟩
    · rcases cov_reach hn hr l hW.lock.1 ho with hown | ⟨c, hrel, hcl⟩ | ⟨c, hcom, hcl⟩
      · exact absurd hg0 hown
      · exact ⟨c, Or.inr ⟨hcl, hrel, Or.inl ho⟩⟩
      · refine ⟨c, Or.inl ⟨hcl, ?_⟩⟩
        rcases hcom with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact ⟨r, Or.inr hr⟩

/-- No other CPU `k ≠ c` ever changes `state[c.id + 1]` away from `WAKING` (= 3). -/
theorem state_waking_other (hr : Reach prog (init n) s) (k c : Fin n) (v : Nat)
    (hkc : k ≠ c) (hw : s.g "state" ((s.cpu c).id + 1) = WAKING) :
    (step prog s k v).g "state" ((s.cpu c).id + 1) = WAKING := by
  have hI := inv_reach hr
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hw
  have hN : (s.cpu k).pc < 443 := by omega
  have hstTbl : allPcs progL.1 443 (fun p => p == 1 || p == 244 || p == 251 ||
      p == 392 || p == 412 || p == 413) (fun _ ins => execOK ins && ins.keepsW "state") = true := by
    decide +kernel
  cases hx : ((s.cpu k).pc == 1 || (s.cpu k).pc == 244 || (s.cpu k).pc == 251 ||
      (s.cpu k).pc == 392 || (s.cpu k).pc == 412 || (s.cpu k).pc == 413) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get hstTbl hN hx
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    dsimp only
    rw [congrFun (exec_keepsW ho.2 _ _ _) _]
    exact hw
  | true =>
    have hx' : (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 244 ∨ (s.cpu k).pc = 251 ∨
        (s.cpu k).pc = 392 ∨ (s.cpu k).pc = 412 ∨ (s.cpu k).pc = 413 := by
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

/-- Helper: `owes s l` can only become false when some CPU executes pc `329` on `l`. -/
theorem owes_lost_329 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hl : 1 ≤ l) (ho : owes s l) (k : Fin n) (v : Nat) (hno' : ¬ owes (step prog s k v) l) :
    (s.cpu k).pc = 329 ∧ (s.cpu k).l "l" = l := by
  have hI := inv_reach hr
  by_cases h329 : (s.cpu k).pc = 329
  · refine ⟨h329, ?_⟩
    obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr k (by omega)
    have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by unfold pT; simp [h329]
    rw [hpt] at hj
    rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
    · by_cases eτ : τ = (s.cpu k).l "t"
      · have hon := asleep_above hn hr j (by rw [hj, ← eτ, hτ]; omega)
        rw [hj, ← eτ, hτ, hjl] at hon; exact hon.2.symm
      · exfalso; apply hno'; left; refine ⟨τ, ?_⟩
        step_simp h329 prog_eq; simp [Store.set_def, eτ, hτ]
    · exfalso; apply hno'; right
      have hck : c ≠ k := fun e => by subst e; unfold ent at hc; omega
      refine ⟨c, ?_, ?_⟩ <;> (step_simp h329 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
  · exfalso; apply hno'
    -- Any step other than 329 preserves owes s l!
    by_cases h56 : (s.cpu k).pc = 56
    · have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · by_cases eτ : τ = (s.cpu k).l "self"
        · -- k was at 56, woke says on[k+1] = 0!
          have hw := woke hn hr k (Or.inl (by omega))
          rw [eτ, hself, hw] at hτ; omega
        · left; refine ⟨τ, ?_⟩; step_simp h56 prog_eq; simp [Store.set_def, eτ, hτ]
      · by_cases hck : c = k
        · subst hck; left; refine ⟨(s.cpu c).l "self", ?_⟩
          step_simp h56 prog_eq; simp [Store.set_def, hlc]
        · right; refine ⟨c, ?_, ?_⟩ <;> (step_simp h56 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
    · by_cases h49 : (s.cpu k).pc = 49
      · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · left; refine ⟨τ, ?_⟩; step_simp h49 prog_eq; exact hτ
        · by_cases hck : c = k
          · subst hck
            have hne : lostG (s.cpu c) := by
              unfold ent at hc; rcases hc with ⟨_, h⟩ | h | h | h
              · exact h
              all_goals omega
            right; refine ⟨c, ?_, ?_⟩
            · step_simp h49 prog_eq; simp [hne.1, hne.2, ent]
            · step_simp h49 prog_eq; simp [hne.1, hne.2, hlc]
          · right; refine ⟨c, ?_, ?_⟩ <;> (step_simp h49 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
      · by_cases h55 : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 55
        · rcases h55 with h55 | h55
          · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
            · left; refine ⟨τ, ?_⟩; step_simp h55 prog_eq; simpa [Store.set_def] using hτ
            · by_cases hck : c = k
              · subst hck; right; refine ⟨c, ?_, ?_⟩
                · step_simp h55 prog_eq; simp [ent]
                · step_simp h55 prog_eq; simp [upd_apply, hlc]
              · right; refine ⟨c, ?_, ?_⟩ <;>
                  (step_simp h55 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
          · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
            · left; refine ⟨τ, ?_⟩; step_simp h55 prog_eq; simpa [Store.set_def] using hτ
            · by_cases hck : c = k
              · subst hck; right; refine ⟨c, ?_, ?_⟩
                · step_simp h55 prog_eq; simp [ent]
                · step_simp h55 prog_eq; simp [upd_apply, hlc]
              · right; refine ⟨c, ?_, ?_⟩ <;>
                  (step_simp h55 prog_eq; simp only [upd_ne _ _ _ _ hck]; assumption)
        · -- Not 49, 54, 55, 56, 329: keepsW "on" and k is not in ent!
          by_cases hN' : 443 ≤ (s.cpu k).pc
          · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ho
          have hN : (s.cpu k).pc < 443 := by omega
          have honTbl : allPcs progL.1 443 (fun p => p == 56 || p == 329)
              (fun _ ins => execOK ins && ins.keepsW "on") = true := by decide +kernel
          have hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 329) = false := by
            simp [h56, h329]
          obtain ⟨ins, hi, hok⟩ := allPcs_get honTbl hN hx
          rw [← progL.2] at hi
          simp only [Bool.and_eq_true] at hok
          rw [step_execOK hi hok.1]
          rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
          · left; refine ⟨τ, ?_⟩; dsimp only; rw [congrFun (exec_keepsW hok.2 _ _ _) τ]; exact hτ
          · have hck : c ≠ k := fun e => by subst e; unfold ent at hc; omega
            right; refine ⟨c, ?_, ?_⟩ <;> (simp only [upd_ne _ _ _ _ hck]; assumption)

/-- **The free phase's step**: from any candidate `c` with `gate[l] = 0`,
any step that keeps `Want s' l` and leaves the gate free produces a
candidate `c'` whose rank never rises and strictly drops if `baw s c k`. -/
theorem bcand_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hW : Want s l) (hg0 : s.g "gate" l = 0) {c : Fin n} (hc : bcand s l c)
    (k : Fin n) (v : Nat) (hg0' : (step prog s k v).g "gate" l = 0) :
    ∃ c' : Fin n, bcand (step prog s k v) l c' ∧
      brk (step prog s k v) ((step prog s k v).cpu c') ≤ brk s (s.cpu c) ∧
      (baw s c k → brk (step prog s k v) ((step prog s k v).cpu c') < brk s (s.cpu c)) := by
  have hI := inv_reach hr
  have hslowGe : 12 ≤ ACQ_SLOW n := by
    have := ten_ge n 1; unfold ACQ_SLOW LEND_OWN at *; omega
  rcases hc with ⟨hcl, ha⟩ | ⟨hcl, hrel, hro⟩
  · -- Case 1: awake s.g (s.cpu c) l
    by_cases h34 : 34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 48
    · -- 34..48: rank DEPTH strictly drops under LAw c
      have hbr0 : brk s (s.cpu c) = rank DEPTH s (s.cpu c) := by unfold brk; simp [h34]
      have hbaw : baw s c k ↔ LAw c s k := by unfold baw; simp [h34]
      by_cases hck : c = k
      · subst hck
        by_cases h48 : (s.cpu c).pc = 48
        · -- at pc 48 with the gate free: the compare-and-swap wins it
          exfalso
          have hself : (s.cpu c).l "self" = c.val + 1 := by
            rw [(hI.cpu c).selfId (by omega), hI.ids c]
          have : (step prog s c v).g "gate" l ≠ 0 := by
            step_simp h48 prog_eq; simp [hcl, hg0, Store.set_def, hself]
          exact this hg0'
        · -- 34..47: stays in 34..48 and keeps "l"
          have h2639Tbl : allPcs progL.1 443 (fun p => !rg 34 47 p)
              (fun p ins => execOK ins && ins.def? != some "l" &&
                (ins.nextPcs p).all fun q => rg 34 48 q) = true := by decide +kernel
          obtain ⟨ins, hi, ho⟩ := allPcs_get h2639Tbl (p := (s.cpu c).pc) (by omega) (by simp [rg]; omega)
          rw [← progL.2] at hi
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
          have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
          have hq' : 34 ≤ ((step prog s c v).cpu c).pc ∧ ((step prog s c v).cpu c).pc ≤ 48 := by
            rw [step_execOK hi ho.1.1]; simp only [upd_same]; simpa [rg] using hq
          have hl' : ((step prog s c v).cpu c).l "l" = l := by
            rw [step_execOK hi ho.1.1]; simp only [upd_same]
            rw [exec_frame _ _ _ _ "l" ho.1.2]; exact hcl
          have hrs := rank_step hn hr c v DEPTH c (Or.inl ⟨h34.1, by omega⟩)
          refine ⟨c, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl ⟨by omega, hq'.2⟩))⟩, ?_, ?_⟩
          · rw [hbr0]; unfold brk; simp [hq']; exact hrs.1
          · intro haw; rw [hbr0]; unfold brk; simp [hq']; exact hrs.2 (hbaw.1 haw)
      · -- k ≠ c: c stays at same pc in 34..48, rank_step applies
        have hstep := Model.step_cpu_other prog s k c v hck
        have hrs := rank_step hn hr k v DEPTH c (Or.inl ⟨h34.1, by omega⟩)
        rw [hstep] at hrs
        refine ⟨c, Or.inl ⟨by rw [hstep]; exact hcl,
          Or.inr (Or.inr (Or.inl ⟨by rw [hstep]; omega, by rw [hstep]; omega⟩))⟩, ?_, ?_⟩
        · rw [hbr0]; unfold brk; rw [hstep]; simp [h34]; exact hrs.1
        · intro haw; rw [hbr0]; unfold brk; rw [hstep]; simp [h34]; exact hrs.2 (hbaw.1 haw)
    · -- Awake outside 34..48: baw s c k ↔ k = c
      have hnotRel : ¬ (272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392) := by
        rcases ha with h | h | h | h | h <;> omega
      have hbaw : baw s c k ↔ k = c := by unfold baw; simp [h34, hnotRel]
      by_cases hck : k = c
      · subst hck
        have hpcCases : (s.cpu k).pc = 15 ∨
            (s.cpu k).pc = 16 ∨
            (s.cpu k).pc = 17 ∨
            (s.cpu k).pc = 18 ∨
            (s.cpu k).pc = 19 ∨
            (s.cpu k).pc = 20 ∨
            (s.cpu k).pc = 21 ∨
            (s.cpu k).pc = 22 ∨
            (s.cpu k).pc = 23 ∨
            (s.cpu k).pc = 26 ∨
            (s.cpu k).pc = 27 ∨
            (s.cpu k).pc = 28 ∨
            (s.cpu k).pc = 29 ∨
            (s.cpu k).pc = 30 ∨
            (s.cpu k).pc = 31 ∨
            (s.cpu k).pc = 32 ∨
            (s.cpu k).pc = 33 ∨
            (s.cpu k).pc = 246 ∨
            (s.cpu k).pc = 247 ∨
            (s.cpu k).pc = 248 ∨
            (s.cpu k).pc = 249 ∨
            (s.cpu k).pc = 250 ∨
            (s.cpu k).pc = 251 ∨
            (s.cpu k).pc = 252 ∨
            (s.cpu k).pc = 253 := by
          rcases ha with h | h | h | h | h <;> omega
        rcases hpcCases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
        · -- 15
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 16
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 17
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 18
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 19
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 20
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 21
          have hgo : (s.cpu k).l "go" = 0 := Classical.byContradiction fun h => by
            have := (((ginv_reach hr).cpu k).gateG (Or.inl hp) h).1
            rw [hcl, hg0] at this; omega
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hgo]
          · step_simp hp prog_eq; simp [brk, hp, hgo]
          · intro _; step_simp hp prog_eq; simp [brk, hp, hgo]
        · -- 22: the gate is free, so the compare-and-swap wins it
          exfalso
          have hself : (s.cpu k).l "self" = k.val + 1 := by
            rw [(hI.cpu k).selfId (by omega), hI.ids k]
          have : (step prog s k v).g "gate" l ≠ 0 := by
            step_simp hp prog_eq; simp [hcl, hg0, Store.set_def, hself]
          exact this hg0'
        · -- 23
          have hlg := (wants_gate_free hr (c := k) ⟨hcl, by omega⟩ hg0).1 hp
          have hl1 := hlg.1
          have hl2 := hlg.2
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hl1, hl2]
          · step_simp hp prog_eq; simp [brk, hp, hl1, hl2]
          · intro _; step_simp hp prog_eq; simp [brk, hp, hl1, hl2]
        · -- 26
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 27: a branch, to 28 or 31
          have hpc' : ((step prog s k v).cpu k).pc = 28 ∨ ((step prog s k v).cpu k).pc = 31 := by
            step_simp hp prog_eq; simp only [upd_same]; split <;> simp
          have hl' : ((step prog s k v).cpu k).l "l" = l := by
            step_simp hp prog_eq; simp [hcl]
          have hb0 : brk s (s.cpu k) = ACQ_SLOW n + 3 := by unfold brk; simp [hp]
          rcases hpc' with h' | h'
          · have hb' : brk (step prog s k v) ((step prog s k v).cpu k) = 6 := by
              unfold brk; simp [h']
            exact ⟨k, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl (by omega)))⟩, by omega, fun _ => by omega⟩
          · have hb' : brk (step prog s k v) ((step prog s k v).cpu k) = ACQ_SLOW n + 2 := by
              unfold brk; simp [h']
            exact ⟨k, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl (by omega)))⟩, by omega, fun _ => by omega⟩
        · -- 28
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 29
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 30
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 31: a branch, to 32 or 33
          have hpc' : ((step prog s k v).cpu k).pc = 32 ∨ ((step prog s k v).cpu k).pc = 33 := by
            step_simp hp prog_eq; simp only [upd_same]; split <;> simp
          have hl' : ((step prog s k v).cpu k).l "l" = l := by
            step_simp hp prog_eq; simp [hcl]
          have hb0 : brk s (s.cpu k) = ACQ_SLOW n + 2 := by unfold brk; simp [hp]
          rcases hpc' with h' | h'
          · have hb' : brk (step prog s k v) ((step prog s k v).cpu k) = ACQ_SLOW n + 1 := by
              unfold brk; simp [h']
            exact ⟨k, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl (by omega)))⟩, by omega, fun _ => by omega⟩
          · have hb' : brk (step prog s k v) ((step prog s k v).cpu k) = ACQ_SLOW n + 1 := by
              unfold brk; simp [h']
            exact ⟨k, Or.inl ⟨hl', Or.inr (Or.inr (Or.inl (by omega)))⟩, by omega, fun _ => by omega⟩
        · -- 32 -> 34 (rank DEPTH ≤ ACQ_SLOW n)
          have h34' : ((step prog s k v).cpu k).pc = 34 := by
            step_simp hp prog_eq; simp
          have hle := rank_acq_le hn (hr.next k v) k (by rw [h34']; omega)
          have hbr' : brk (step prog s k v) ((step prog s k v).cpu k) =
              rank DEPTH (step prog s k v) ((step prog s k v).cpu k) := by
            unfold brk; simp [h34']
          have hbr0 : brk s (s.cpu k) = ACQ_SLOW n + 1 := by unfold brk; simp [hp]
          refine ⟨k, Or.inl ?_, by rw [hbr', hbr0]; omega, fun _ => by rw [hbr', hbr0]; omega⟩
          step_simp hp prog_eq; simp [awake, upd_apply, hcl]
        · -- 33 -> 34 (rank DEPTH ≤ ACQ_SLOW n)
          have h34' : ((step prog s k v).cpu k).pc = 34 := by
            step_simp hp prog_eq; simp
          have hle := rank_acq_le hn (hr.next k v) k (by rw [h34']; omega)
          have hbr' : brk (step prog s k v) ((step prog s k v).cpu k) =
              rank DEPTH (step prog s k v) ((step prog s k v).cpu k) := by
            unfold brk; simp [h34']
          have hbr0 : brk s (s.cpu k) = ACQ_SLOW n + 1 := by unfold brk; simp [hp]
          refine ⟨k, Or.inl ?_, by rw [hbr', hbr0]; omega, fun _ => by rw [hbr', hbr0]; omega⟩
          step_simp hp prog_eq; simp [awake, upd_apply, hcl]
        · -- 246: st2 := state[self], which is WAKING
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
          · intro _; step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
        · -- 247: in the sleep loop, woken
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          by_cases hs0 : (s.cpu k).l "st2" = 0
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl, hstW]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl, hstW]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
        · -- 248
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp, hstW]
          · intro _; step_simp hp prog_eq; simp [brk, hp, hstW]
        · -- 249: st2 := state[self], which is WAKING
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl, hstW]
          · step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
          · intro _; step_simp hp prog_eq; simp [brk, hp, upd_apply, hself, hstW, WAKING]
        · -- 250: in the sleep loop, woken
          have hstW : s.g "state" ((s.cpu k).id + 1) = WAKING := by
            rcases ha with h | h | h | h | h <;> omega
          have hself := (hI.cpu k).selfId (by omega)
          by_cases hs0 : (s.cpu k).l "st2" = 0
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl, hstW]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
          · refine ⟨k, Or.inl ?_, ?_, ?_⟩
            · step_simp hp prog_eq; simp [hs0, awake, hcl, hstW]
            · step_simp hp prog_eq; simp [hs0, brk, hp]
            · intro _; step_simp hp prog_eq; simp [hs0, brk, hp]
        · -- 251
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 252
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
        · -- 253
          refine ⟨k, Or.inl ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp [awake, upd_apply, hcl]
          · step_simp hp prog_eq; simp [brk, hp]
          · intro _; step_simp hp prog_eq; simp [brk, hp]
      · -- k ≠ c: c is unchanged, brk unchanged, baw false
        have hstep := Model.step_cpu_other prog s k c v (fun e => hck e.symm)
        have ha' : awake (step prog s k v).g ((step prog s k v).cpu c) l := by
          rw [hstep]
          refine ⟨hcl, ?_⟩
          rcases ha with h | h | h | h | ⟨h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h1, h2, state_waking_other hr k c v hck h3⟩)))
        have hbrEq : brk (step prog s k v) ((step prog s k v).cpu c) = brk s (s.cpu c) := by
          rw [hstep]
          unfold brk
          have hpc : (s.cpu c).pc = 15 ∨
            (s.cpu c).pc = 16 ∨
            (s.cpu c).pc = 17 ∨
            (s.cpu c).pc = 18 ∨
            (s.cpu c).pc = 19 ∨
            (s.cpu c).pc = 20 ∨
            (s.cpu c).pc = 21 ∨
            (s.cpu c).pc = 22 ∨
            (s.cpu c).pc = 23 ∨
            (s.cpu c).pc = 26 ∨
            (s.cpu c).pc = 27 ∨
            (s.cpu c).pc = 28 ∨
            (s.cpu c).pc = 29 ∨
            (s.cpu c).pc = 30 ∨
            (s.cpu c).pc = 31 ∨
            (s.cpu c).pc = 32 ∨
            (s.cpu c).pc = 33 ∨
            (s.cpu c).pc = 246 ∨
            (s.cpu c).pc = 247 ∨
            (s.cpu c).pc = 248 ∨
            (s.cpu c).pc = 249 ∨
            (s.cpu c).pc = 250 ∨
            (s.cpu c).pc = 251 ∨
            (s.cpu c).pc = 252 ∨
            (s.cpu c).pc = 253 := by
            rcases ha with h | h | h | h | h <;> omega
          rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;> simp [hp]
        exact ⟨c, Or.inl ha', by rw [hbrEq]; exact Nat.le_refl _, fun haw => absurd (hbaw.1 haw) hck⟩
  · -- Case 2: relReady s (s.cpu c) l
    have hpc : 272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392 := by unfold relActive at hrel; omega
    have hbrOf : ∀ (s1 : Sys n) (c1 : Cpu), 272 ≤ c1.pc ∧ c1.pc ≤ 392 →
        brk s1 c1 = ACQ_SLOW n + 6 + rank DEPTH s1 c1 := fun s1 c1 h1 => brk_rel s1 c1 h1
    have hbr0 := hbrOf s (s.cpu c) hpc
    have hbaw : baw s c k ↔ LAw c s k := by unfold baw; simp [hpc]
    have hrs := rank_step hn hr k v DEPTH c (Or.inr (Or.inr ⟨hpc.1, by omega⟩))
    by_cases hck : c = k
    · subst hck
      by_cases h392 : (s.cpu c).pc = 392
      · -- pc 392: wakes sleeper j into awake (brk ≤ 11 < ACQ_SLOW + 4)!
        have hbl := wake_finds_blocked hn hr c h392
        obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr c (by omega)
        have hpt : pT (s.cpu c) = (s.cpu c).l "t" := by unfold pT; simp [h392]
        rw [hpt] at hj
        have hjc : j ≠ c := fun e => by subst e; omega
        have hstepJ := Model.step_cpu_other prog s c j v hjc
        have hawJ : awake (step prog s c v).g ((step prog s c v).cpu j) l := by
          rw [hstepJ]
          refine ⟨hjl.trans hcl, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hjp.1, hjp.2, ?_⟩)))⟩
          step_simp h392 prog_eq
          simp [hbl, BLOCKED, Store.set_def, hI.ids j, hj, WAKING]
        have hbrJ : brk (step prog s c v) ((step prog s c v).cpu j) ≤ 12 := by
          rw [hstepJ]; unfold brk
          have : (s.cpu j).pc = 246 ∨ (s.cpu j).pc = 247 ∨ (s.cpu j).pc = 248 ∨
              (s.cpu j).pc = 249 ∨ (s.cpu j).pc = 250 := by omega
          rcases this with hp | hp | hp | hp | hp <;> simp [hp] <;> (try split) <;> omega
        have hslow : 12 < ACQ_SLOW n + 6 := by
          unfold ACQ_SLOW; have := ten_ge n 1; unfold LEND_OWN at this; omega
        exact ⟨j, Or.inl hawJ, by omega, fun _ => by omega⟩
      · -- 272..384: stays in relReady!
        have hkeep : relReady (step prog s c v) ((step prog s c v).cpu c) l := by
          by_cases h277 : (s.cpu c).pc = 277
          · have ho : owes s l := hro.resolve_right (by omega)
            have hw := owes_waiters hn hr hW.lock.1 ho
            have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
              have := (owes_lost_329 hn hr hW.lock.1 ho c v hno').1; omega
            refine ⟨by step_simp h277 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
            step_simp h277 prog_eq; simp [relActive, upd_apply, hcl, hw]
          · by_cases h278 : (s.cpu c).pc = 278
            · have ho : owes s l := hro.resolve_right (by omega)
              have hw : (s.cpu c).l "w" ≠ 0 := by unfold relActive at hrel; omega
              have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                have := (owes_lost_329 hn hr hW.lock.1 ho c v hno').1; omega
              refine ⟨by step_simp h278 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
              step_simp h278 prog_eq; simp [hw, relActive]
            · by_cases h306 : (s.cpu c).pc = 306
              · have ho : owes s l := hro.resolve_right (by omega)
                have hlts := owes_lts hn hr hW.lock.1 (by omega) hcl ho
                have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                  have := (owes_lost_329 hn hr hW.lock.1 ho c v hno').1; omega
                refine ⟨by step_simp h306 prog_eq; simp [upd_apply, hcl], ?_, Or.inl ho'⟩
                step_simp h306 prog_eq; simp [relActive, upd_apply, hcl, hlts]
              · by_cases h307 : (s.cpu c).pc = 307
                · have htq : (s.cpu c).l "tq" ≠ 0 := by unfold relActive at hrel; omega
                  refine ⟨by step_simp h307 prog_eq; simp [upd_apply, hcl], ?_,
                    Or.inr (by step_simp h307 prog_eq; simp [htq])⟩
                  step_simp h307 prog_eq; simp [htq, relActive]
                · -- 276, 281..305 or 313..391
                  have hrelTbl : allPcs progL.1 443
                      (fun p => !(p == 276 || rg 281 305 p || rg 313 391 p))
                      (fun p ins => execOK ins && ins.def? != some "l" &&
                        (ins.nextPcs p).all fun q =>
                          (if p == 276 then q == 277
                           else if rg 281 305 p then rg 281 306 q else rg 313 392 q)) = true := by
                    decide +kernel
                  have hin : ((s.cpu c).pc == 276 || rg 281 305 (s.cpu c).pc ||
                      rg 313 391 (s.cpu c).pc) = true := by
                    unfold relActive at hrel
                    simp only [rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                      beq_iff_eq]; omega
                  obtain ⟨ins, hi, ho⟩ := allPcs_get hrelTbl (p := (s.cpu c).pc) (by omega)
                    (by simp [hin])
                  rw [← progL.2] at hi
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
                  have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
                  rw [step_execOK hi ho.1.1]
                  simp only [upd_same]
                  have hl' : (execInstr s.g (s.cpu c) v ins).2.l "l" = l := by
                    rw [exec_frame _ _ _ _ "l" ho.1.2]; exact hcl
                  by_cases h305 : (s.cpu c).pc ≤ 305
                  · have ho0 : owes s l := hro.resolve_right (by omega)
                    have ho' : owes (step prog s c v) l := Classical.byContradiction fun hno' => by
                      have := (owes_lost_329 hn hr hW.lock.1 ho0 c v hno').1; omega
                    rw [step_execOK hi ho.1.1] at ho'
                    by_cases h276 : (s.cpu c).pc = 276
                    · have hq' : (execInstr s.g (s.cpu c) v ins).2.pc = 277 := by
                        simpa [h276] using hq
                      exact ⟨hl', Or.inl (by omega), Or.inl ho'⟩
                    · have h281 : 281 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 305 := by
                        unfold relActive at hrel; omega
                      have hq' : 281 ≤ (execInstr s.g (s.cpu c) v ins).2.pc ∧
                          (execInstr s.g (s.cpu c) v ins).2.pc ≤ 306 := by
                        simpa [h276, h281, rg] using hq
                      exact ⟨hl', Or.inr (Or.inr (Or.inl hq')), Or.inl ho'⟩
                  · have h281 : ¬ (281 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 305) := by omega
                    have h276 : (s.cpu c).pc ≠ 276 := by omega
                    have hq' : 313 ≤ (execInstr s.g (s.cpu c) v ins).2.pc ∧
                        (execInstr s.g (s.cpu c) v ins).2.pc ≤ 392 := by
                      simpa [h276, h281, rg] using hq
                    exact ⟨hl', Or.inr (Or.inr (Or.inr (Or.inr hq'))), Or.inr hq'.1⟩
        have hpc' : 272 ≤ ((step prog s c v).cpu c).pc ∧ ((step prog s c v).cpu c).pc ≤ 392 := by
          have := hkeep.2.1; unfold relActive at this; omega
        refine ⟨c, Or.inr hkeep, ?_, ?_⟩
        · rw [hbr0, hbrOf _ _ hpc']; omega
        · intro haw; rw [hbr0, hbrOf _ _ hpc']; have := hrs.2 (hbaw.1 haw); omega
    · -- k ≠ c: either c stays in relReady, or k at 329 cleared the last owes on l!
      have hstepC := Model.step_cpu_other prog s k c v hck
      by_cases hro' : owes (step prog s k v) l ∨ 313 ≤ (s.cpu c).pc
      · refine ⟨c, Or.inr ⟨by rw [hstepC]; exact hcl, by rw [hstepC]; exact hrel, by rw [hstepC]; exact hro'⟩, ?_, ?_⟩
        · rw [hbr0, hbrOf _ _ (by rw [hstepC]; exact hpc)]; omega
        · intro haw; rw [hbr0, hbrOf _ _ (by rw [hstepC]; exact hpc)]
          have := hrs.2 (hbaw.1 haw); omega
      · -- ¬ owes s' l and c.pc < 313: k MUST be at 329 on l, and brk s' k < brk s c!
        have ho : owes s l := hro.resolve_right (by omega)
        have hno' : ¬ owes (step prog s k v) l := fun h => hro' (Or.inl h)
        obtain ⟨h329, hkl⟩ := owes_lost_329 hn hr hW.lock.1 ho k v hno'
        have hk330 : ((step prog s k v).cpu k).pc = 330 := by step_simp h329 prog_eq; simp
        have hkl' : ((step prog s k v).cpu k).l "l" = l := by
          step_simp h329 prog_eq; simp [upd_apply, hkl]
        have hrrK : relReady (step prog s k v) ((step prog s k v).cpu k) l :=
          ⟨hkl', Or.inr (Or.inr (Or.inr (Or.inr (by rw [hk330]; omega)))), Or.inr (by rw [hk330]; omega)⟩
        have hbrK : brk (step prog s k v) ((step prog s k v).cpu k) =
            ACQ_SLOW n + 6 + rank DEPTH (step prog s k v) ((step prog s k v).cpu k) :=
          hbrOf _ _ (by rw [hk330]; omega)
        -- Chain exclusion: k holds relP on l, so c ≠ k cannot be in relP (295..400); thus c ≤ 294!
        have hc294 : (s.cpu c).pc ≤ 294 := by
          refine Classical.byContradiction fun h295 => ?_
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
          by_cases hc289 : (s.cpu c).pc ≤ 289
          · -- c in 272..289: own c ≥ tPre = LEND_WAIT n (cls[l]+1) ≥ 2 * LEND_OWN > LEND_POP ≥ rank s' k
            have hPOP : rank DEPTH (step prog s k v) ((step prog s k v).cpu k) ≤ LEND_POP := by
              have hnu : ¬ unserved (step prog s k v).g ((step prog s k v).cpu k) := fun u => by
                have := u.1; unfold waitP at this; rw [hk330] at this; omega
              rw [rank_served hnu]
              exact own_pop_le (ple_reach (hr.next k v)) k (by unfold relP; rw [hk330]; omega)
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
            have hNP : LEND_POP = 326 := by decide
            unfold LEND_OWN at hmul; rw [hNP] at hPOP
            omega
          · -- c in 290..294: waitP on wch c = cls[l]+1 which k holds!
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

/-! ## Section 6: the lock held (`owner[l] = h.val + 1`) — unwinding the held stack -/

instance (c : Cpu) : Decidable (pushing c) := by unfold pushing; infer_instance

/-- The active top lock of a holder CPU `c`:
- during `pushing` (`255 ∧ old = 0`, `256`, `259..260`): `c.l "l"` (just won),
- at `403` (between `puts[l] += 2` and `top := nb`): `c.l "nb"`,
- everywhere else: `c.l "top"`. -/
def topOf (c : Cpu) : Nat :=
  if pushing c then c.l "l" else if c.pc = 403 then c.l "nb" else c.l "top"

/-- Height of holder `h`'s active stack top above lock `l` (in `0..NCLASS-1`). -/
def ht (s : Sys n) (h : Fin n) (l : Nat) : Nat :=
  s.g "cls" (topOf (s.cpu h)) - s.g "cls" l

/-- Pure PC offset for `holdStepRank` (always in `1..24`). -/
def hsrBase (p : Nat) : Nat :=
  if p = 270 then 1
  else if p = 269 then 2
  else if p = 267 then 3
  else if p = 266 then 4
  else if p = 7 then 5
  else if p = 6 then 6
  else if p = 5 then 7
  else if p = 442 then 8
  else if p = 265 ∨ p = 409 ∨ p = 414 ∨ p = 428 ∨ p = 441 then 9
  else if p = 264 ∨ p = 268 ∨ p = 406 ∨ p = 408 ∨ p = 440 then 10
  else if p = 262 ∨ p = 263 ∨ p = 405 ∨ p = 407 ∨ p = 439 then 11
  else if p = 261 ∨ p = 404 ∨ p = 438 then 12
  else if p = 260 ∨ p = 403 ∨ p = 437 then 13
  else if p = 259 ∨ p = 436 then 14
  else if p = 256 ∨ p = 435 then 15
  else if p = 255 ∨ p = 434 then 16
  else if p = 433 then 17
  else if p = 432 then 18
  else if p = 431 then 19
  else if p = 430 then 20
  else if p = 429 then 21
  else if p = 416 then 22
  else if p = 415 then 23
  else if p = 413 then 9
  else if p = 412 then 10
  else if p = 411 then 11
  else if p = 410 then 24
  else 1

theorem hsrBase_bd (p : Nat) : 1 ≤ hsrBase p ∧ hsrBase p ≤ 24 := by
  by_cases h443 : p < 443
  · have hdec : (List.range 443).all (fun q => decide (1 ≤ hsrBase q ∧ hsrBase q ≤ 24)) = true := by
      decide +kernel
    simpa using List.all_eq_true.1 hdec p (List.mem_range.2 h443)
  · have heq : hsrBase p = 1 := by
      unfold hsrBase
      repeat (rw [ite_eq_right (by omega)])
    omega

/-- Step rank for holder `h` outside `272..402` (`≤ HOLD_STEP S D = S + D + 24`). -/
def holdStepRank (S D : Nat) (c : Cpu) : Nat :=
  if c.pc = 271 then 1
  else if c.pc = 411 ∨ c.pc = 412 ∨ c.pc = 413 ∨ c.pc = 410 then S + D + hsrBase c.pc
  else S + hsrBase c.pc

/-- Total Phase A rank of holder `h` for lock `l`. -/
noncomputable def holdRk (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) : Nat :=
  let c := s.cpu h
  if 272 ≤ c.pc ∧ c.pc ≤ 400 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D +
      (rank DEPTH s c + 3)
  else if c.pc = 401 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + 2
  else if c.pc = 402 then
    PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) + HOLD_STEP S D + 1
  else
    PHASE_B_MAX n + ht s h l * (HOLD_STEP S D + REL_TAIL n) + holdStepRank S D c

/-- Awaited CPU for Phase A holder `h`. -/
def holdAw (s : Sys n) (h m : Fin n) : Prop :=
  if 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400 then LAw h s m else m = h

theorem holdRk_rel (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n)
    (hp : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + (rank DEPTH s (s.cpu h) + 3) := by
  unfold holdRk; dsimp only; simp only [eq_true hp, ↓reduceIte]

theorem holdRk_401 (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) (hp : (s.cpu h).pc = 401) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + 2 := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400) by omega),
    eq_true hp, ↓reduceIte]

theorem holdRk_402 (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n) (hp : (s.cpu h).pc = 402) :
    holdRk S D s l h = PHASE_B_MAX n + (ht s h l - 1) * (HOLD_STEP S D + REL_TAIL n) +
      HOLD_STEP S D + 1 := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400) by omega),
    eq_false (show (s.cpu h).pc ≠ 401 by omega), eq_true hp, ↓reduceIte]

theorem holdRk_step (S D : Nat) (s : Sys n) (l : Nat) (h : Fin n)
    (hp : ¬ (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 402)) :
    holdRk S D s l h = PHASE_B_MAX n + ht s h l * (HOLD_STEP S D + REL_TAIL n) +
      holdStepRank S D (s.cpu h) := by
  unfold holdRk; dsimp only
  simp only [eq_false (show ¬ (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400) by omega),
    eq_false (show (s.cpu h).pc ≠ 401 by omega),
    eq_false (show (s.cpu h).pc ≠ 402 by omega), ↓reduceIte]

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
3. `cls[l] ≤ cls[topOf]` (and strictly `<` when `272 ≤ pc ≤ 402`),
4. `h` is never in `0..4`, `417..427`, or `8..243 \ pushing`. -/
theorem holder_props (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (hnn : NoNest s l) :
    s.g "gets" l % 2 = 0 ∧
    s.g "gets" (topOf (s.cpu h)) % 2 = 0 ∧
    s.g "cls" l ≤ s.g "cls" (topOf (s.cpu h)) ∧
    s.g "cls" (topOf (s.cpu h)) < NCLASS ∧
    (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 402 → s.g "cls" l < s.g "cls" (topOf (s.cpu h))) ∧
    ¬ ((s.cpu h).pc ≤ 4 ∨ (417 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 427)) := by
  have hI := inv_reach hr
  have hC := hI.cpu h
  have hid := hI.ids h
  have ho' : s.g "owner" l = (s.cpu h).id + 1 := by rw [hid]; exact ho
  have halL : s.g "gets" l % 2 = 0 := owned_alive hI (by omega)
  have hnotIR : ¬ ((s.cpu h).pc ≤ 4 ∨ (417 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 427)) := fun hir => by
    have htz := top_zero_ir hr h hir
    have htop := (hC.ownsA (by rcases hir with h1 | h1 <;> omega) l ho').1
    exact htop htz
  have hnotNest := hnn h ho
  have htopAlive : s.g "gets" (topOf (s.cpu h)) % 2 = 0 ∧
      s.g "cls" l ≤ s.g "cls" (topOf (s.cpu h)) ∧
      (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 402 → s.g "cls" l < s.g "cls" (topOf (s.cpu h))) := by
    by_cases hp : pushing (s.cpu h)
    · have htopEq : topOf (s.cpu h) = (s.cpu h).l "l" := by unfold topOf; simp [hp]
      rw [htopEq]
      have hwon : s.g "owner" ((s.cpu h).l "l") = (s.cpu h).id + 1 := by
        rcases hp with ⟨h1, h2⟩ | h1 | h1 | h1
        · exact hC.wonB h1 h2
        · exact hC.wonA (by omega)
        · exact hC.wonA (by omega)
        · exact hC.wonA (by omega)
      have halT := owned_alive hI (by rw [hwon]; omega)
      have hle : s.g "cls" l ≤ s.g "cls" ((s.cpu h).l "l") := by
        rcases hC.ownsB (by unfold pushing at hp; omega) l ho' with rfl | ⟨ht0, hle1, _⟩
        · exact Nat.le_refl _
        · have hnc := hC.ncK (by unfold pushing at hp; omega)
          have hlab := hC.lAbove (by unfold pushing at hp; omega)
          have htc := (hC.tcK (by unfold pushing at hp; omega)).2 ht0
          omega
      exact ⟨halT, hle, fun h273 => by unfold pushing at hp; omega⟩
    · by_cases h403 : (s.cpu h).pc = 403
      · have htopEq : topOf (s.cpu h) = (s.cpu h).l "nb" := by unfold topOf; simp [hp, h403]
        rw [htopEq]
        obtain ⟨_, hnbO, hnbA⟩ := hC.nbOwn (by omega)
        obtain ⟨hnb0, hle, _⟩ := hnbA l ho'
        exact ⟨owned_alive hI (by rw [hnbO hnb0]; omega), hle, fun h273 => by omega⟩
      · have htopEq : topOf (s.cpu h) = (s.cpu h).l "top" := by unfold topOf; simp [hp, h403]
        rw [htopEq]
        have hpcA : (s.cpu h).pc ≤ 254 ∨ (s.cpu h).pc = 257 ∨ (s.cpu h).pc = 258 ∨
            (261 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 402) ∨ 404 ≤ (s.cpu h).pc := by
          unfold pushing at hp hnotNest; omega
        obtain ⟨ht0, hle, heq⟩ := hC.ownsA hpcA l ho'
        by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 402
        · have hrelL := hC.relL (by omega)
          have hgave := hC.gave (by omega)
          have halT : s.g "gets" ((s.cpu h).l "top") % 2 = 0 := by
            rw [← hrelL.1]; exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h273))))))
          have hlt : s.g "cls" l < s.g "cls" ((s.cpu h).l "top") := by
            by_cases e : s.g "cls" l = s.g "cls" ((s.cpu h).l "top")
            · have el := heq e; rw [hrelL.1, ← el] at hgave; exact absurd ho' hgave
            · omega
          exact ⟨halT, hle, fun _ => hlt⟩
        · have halT : s.g "gets" ((s.cpu h).l "top") % 2 = 0 := by
            by_cases h404 : 404 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 408
            · have htopNb := hC.nbTop h404
              have hnbO := (hC.nbOwn (by omega)).2.1 (by rw [← htopNb]; exact ht0)
              exact owned_alive hI (by rw [htopNb, hnbO]; omega)
            · exact owned_alive hI (by rw [hC.topOwned (by omega) ht0]; omega)
          exact ⟨halT, hle, fun h => absurd h h273⟩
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
  by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400
  · rw [holdRk_rel S D s l h h273]
    have hrel := rank_rel_le hn hr h h273
    have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu h).l "l") + 1) (by omega)
    have hrel' : rank DEPTH s (s.cpu h) + 3 ≤ REL_TAIL n := by unfold REL_TAIL; omega
    have hht1 : 1 ≤ ht s h l := by have := hlt ⟨h273.1, by omega⟩; unfold ht; omega
    have hle := htot (ht s h l) hht1 hht
    exact ⟨by omega, by omega⟩
  · by_cases h401 : (s.cpu h).pc = 401
    · rw [holdRk_401 S D s l h h401]
      have hrt : 2 ≤ REL_TAIL n := by unfold REL_TAIL; omega
      have hht1 : 1 ≤ ht s h l := by have := hlt (by omega); unfold ht; omega
      have hle := htot (ht s h l) hht1 hht
      exact ⟨by omega, by omega⟩
    · by_cases h402 : (s.cpu h).pc = 402
      · rw [holdRk_402 S D s l h h402]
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
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
  have hN : (s.cpu k).pc < 443 := by omega
  have hclsTbl : allPcs progL.1 443 (fun p => p == 435 || p == 439)
      (fun _ ins => execOK ins && ins.keepsW "cls") = true := by decide +kernel
  cases hx : ((s.cpu k).pc == 435 || (s.cpu k).pc == 439) with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get hclsTbl hN hx
    rw [← progL.2] at hi; simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]; exact congrFun (exec_keepsW ho.2 _ _ _) y
  | true =>
    have hx' : (s.cpu k).pc = 435 ∨ (s.cpu k).pc = 439 := by simpa [Bool.or_eq_true, beq_iff_eq] using hx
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
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ho
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 254 || (s.cpu k).pc == 271) with
  | false =>
    obtain ⟨ins, hi, hok⟩ := allPcs_get tblOwnW hN hx
    rw [← progL.2] at hi; simp only [ownW, Bool.and_eq_true] at hok
    rw [step_execOK hi hok.1]; dsimp only
    rw [congrFun (exec_keepsW hok.2 _ _ _) l]; exact ho
  | true =>
    have hx' : (s.cpu k).pc = 254 ∨ (s.cpu k).pc = 271 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp
    · by_cases el : (s.cpu k).l "l" = l
      · step_simp hp prog_eq; simp [el, ho]
      · step_simp hp prog_eq; by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;>
          simp [h0, Store.set_def, Ne.symm el, ho]
    · have hne : (s.cpu k).l "l" ≠ l := fun el => by
        have hownK := release_by_owner hr k hp
        rw [el, ho] at hownK; exact hkh (Fin.ext (by omega))
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, ho]

/-- Decidable check for every plain holder step: `holdStepRank S D` strictly
drops, `topOf` is unchanged and `owner` is untouched. -/
private def hsrConst (p : Nat) : Nat :=
  if p = 271 then 1 else if p = 270 then 2 else if p = 269 then 3 else if p = 267 then 4
  else if p = 266 then 5 else if p = 7 then 6 else if p = 6 then 7 else if p = 5 then 8
  else if p = 442 then 9
  else if p = 265 ∨ p = 409 ∨ p = 414 ∨ p = 428 ∨ p = 441 then 10
  else if p = 264 ∨ p = 268 ∨ p = 406 ∨ p = 408 ∨ p = 440 then 11
  else if p = 262 ∨ p = 263 ∨ p = 405 ∨ p = 407 ∨ p = 439 then 12
  else if p = 261 ∨ p = 404 ∨ p = 438 then 13
  else if p = 260 ∨ p = 403 ∨ p = 437 then 14
  else if p = 259 ∨ p = 436 then 15
  else if p = 256 ∨ p = 435 then 16
  else if p = 255 ∨ p = 434 then 17
  else if p = 433 then 18
  else if p = 432 then 19
  else if p = 431 then 20 else if p = 430 then 21 else if p = 429 then 22
  else if p = 416 then 23 else if p = 415 then 24
  else if p = 413 then 100 else if p = 412 then 101 else if p = 411 then 102 else 115

private def holdPlainP (p : Nat) : Bool :=
  p == 6 || p == 256 || p == 259 ||
  rg 261 265 p || p == 268 || rg 404 409 p ||
  p == 411 || p == 412 || p == 414 || p == 415 || rg 428 442 p

private def holdPlainOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner" &&
  ins.def? != some "top" && ins.def? != some "l" && ins.def? != some "nb" &&
  (ins.nextPcs p).all fun q =>
    !rg 272 402 q && q != 403 &&
    ((p == 256 || p == 259) == (q == 256 || q == 259 || q == 260)) &&
    decide (hsrConst q < hsrConst p)

set_option maxRecDepth 100000 in
private theorem tblHoldPlain :
    allPcs progL.1 443 (fun p => !holdPlainP p) holdPlainOK = true := by
  decide +kernel

private theorem tblHoldHsr :
    (List.range 443).all (fun p0 => !holdPlainP p0 ||
      match progL.1[p0]? with
      | some ins => (ins.nextPcs p0).all fun q0 =>
          decide (holdStepRank 1 1 { pc := q0, id := 0, l := fun _ => 0 } <
            holdStepRank 1 1 { pc := p0, id := 0, l := fun _ => 0 }) &&
          ((p0 == 411 || p0 == 412) == (q0 == 412 || q0 == 413)) &&
          q0 != 271 && q0 != 410 && q0 != 411 && q0 != 255
      | none => false) = true := by decide +kernel

private theorem holdStepRank_lt_of_const {S D : Nat}
    {p q : Nat} (hp : holdPlainP p = true)
    (hnext : q ∈ match progL.1[p]? with | some ins => ins.nextPcs p | none => [])
    {c c' : Cpu} (ep : c.pc = p) (eq : c'.pc = q) :
    holdStepRank S D c' < holdStepRank S D c := by
  have hltp : p < 443 := by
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
          (if x.pc = 271 then 1 else
           if x.pc = 411 ∨ x.pc = 412 ∨ x.pc = 413 ∨ x.pc = 410 then
             S0 + D0 + (holdStepRank 1 1 x - 2)
           else S0 + (holdStepRank 1 1 x - 1)) := by
      intro S0 D0 x
      unfold holdStepRank
      by_cases h271 : x.pc = 271
      · simp [h271]
      · simp only [h271, ↓reduceIte]
        by_cases hD : x.pc = 411 ∨ x.pc = 412 ∨ x.pc = 413 ∨ x.pc = 410
        · simp only [eq_true hD, ↓reduceIte]; omega
        · simp only [eq_false hD, ↓reduceIte]; omega
    have hne271p : p ≠ 271 := by simp [holdPlainP, rg] at hp; omega
    have hne410p : p ≠ 410 ∧ p ≠ 413 := by simp [holdPlainP, rg] at hp; omega
    have hne271q : q ≠ 271 := hq.1.1.1.2
    have hne410q : q ≠ 410 ∧ q ≠ 411 := ⟨hq.1.1.2, hq.1.2⟩
    have h11p : holdStepRank 1 1 c = holdStepRank 1 1 { pc := p, id := 0, l := fun _ => 0 } := by
      unfold holdStepRank; rw [ep]
    have h11q : holdStepRank 1 1 c' = holdStepRank 1 1 { pc := q, id := 0, l := fun _ => 0 } := by
      unfold holdStepRank; rw [eq]
    rw [hlin S D c', hlin S D c, ep, eq]
    simp only [hne271p, hne271q, ↓reduceIte, h11p, h11q]
    have hge2 : ∀ x : Cpu, x.pc = 411 ∨ x.pc = 412 ∨ x.pc = 413 ∨ x.pc = 410 →
        2 ≤ holdStepRank 1 1 x := by
      intro x hx; unfold holdStepRank; rcases hx with h | h | h | h <;> simp [h]
    have hge1 : ∀ x : Cpu, 1 ≤ holdStepRank 1 1 x := fun x => (holdStepRank_bd 1 1 x).1
    by_cases hD1 : p = 411 ∨ p = 412
    · have hD2 : q = 412 ∨ q = 413 := by
        have h1 : (p == 411 || p == 412) = true := by simp [hD1]
        have h2 : (q == 412 || q == 413) = true := by rw [← hq.1.1.1.1.2, h1]
        simpa [Bool.or_eq_true, beq_iff_eq] using h2
      have h1 : p = 411 ∨ p = 412 ∨ p = 413 ∨ p = 410 := by omega
      have h2 : q = 411 ∨ q = 412 ∨ q = 413 ∨ q = 410 := by omega
      simp only [h1, h2, ↓reduceIte]
      have := hge2 { pc := p, id := 0, l := fun _ => 0 } h1
      have := hge2 { pc := q, id := 0, l := fun _ => 0 } h2
      have := hq.1.1.1.1.1; omega
    · have hD2 : ¬ (q = 412 ∨ q = 413) := fun h => hD1 (by
        have h2 : (q == 412 || q == 413) = true := by simp [h]
        have h1 : (p == 411 || p == 412) = true := by rw [hq.1.1.1.1.2, h2]
        simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      have h1 : ¬ (p = 411 ∨ p = 412 ∨ p = 413 ∨ p = 410) := by omega
      have h2 : ¬ (q = 411 ∨ q = 412 ∨ q = 413 ∨ q = 410) := by omega
      simp only [h1, h2, ↓reduceIte]
      have := hge1 { pc := p, id := 0, l := fun _ => 0 }
      have := hge1 { pc := q, id := 0, l := fun _ => 0 }
      have := hq.1.1.1.1.1; omega

/-- Every reachable CPU PC is `< 443` (the only target `443` is the dead branch of `5: br tt 443`). -/
theorem pc_lt_443 (hr : Reach prog (init n) s) (c : Fin n) : (s.cpu c).pc < 443 := by
  have htbl : allPcs progL.1 443 (fun p => p == 5)
      (fun p ins => execOK ins && (ins.nextPcs p).all fun q => decide (q < 443)) = true := by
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

/-- **The holder's step**: from holder `h` of `l` under `Want s l`, any step keeping
`Want s' l` either keeps `h` as holder with non-increasing `holdRk` (strictly dropping
under `holdAw s h k`), or is `h`'s clear of `owner[l]` at `271`, which leaves the gate
`h`'s at `272`. -/
theorem hold_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {S D : Nat}
    (hS : 0 < S) (hD : 0 < D) {l : Nat} (hW : Want s l) {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (k : Fin n) (v : Nat)
    (hW' : Want (step prog s k v) l) :
    ((step prog s k v).g "owner" l = h.val + 1 ∧
      holdRk S D (step prog s k v) l h ≤ holdRk S D s l h ∧
      (holdAw s h k → holdRk S D (step prog s k v) l h < holdRk S D s l h)) ∨
    ((step prog s k v).g "owner" l = 0 ∧ (step prog s k v).g "gate" l = h.val + 1 ∧
      ((step prog s k v).cpu h).pc = 272 ∧ ((step prog s k v).cpu h).l "l" = l) := by
  have hI := inv_reach hr
  obtain ⟨halL, halT, hleCls, hclsT, hlt273, hnotIR⟩ := holder_props hr ho hW.nest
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
    · by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400
      · rw [holdRk_rel S D _ l h (by rw [hstepH]; exact h273), holdRk_rel S D s l h h273, hht']
        have hrs := (rank_step hn hr k v DEPTH h (Or.inr (Or.inr h273))).1
        omega
      · by_cases h401 : (s.cpu h).pc = 401
        · rw [holdRk_401 S D _ l h (by rw [hstepH]; exact h401), holdRk_401 S D s l h h401, hht']
          exact Nat.le_refl _
        · by_cases h402 : (s.cpu h).pc = 402
          · rw [holdRk_402 S D _ l h (by rw [hstepH]; exact h402), holdRk_402 S D s l h h402, hht']
            exact Nat.le_refl _
          · rw [holdRk_step S D _ l h (by rw [hstepH]; omega), holdRk_step S D s l h (by omega), hht', hstepH]
            exact Nat.le_refl _
    · intro haw
      unfold holdAw at haw
      by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400
      · simp only [eq_true h273, ↓reduceIte] at haw
        rw [holdRk_rel S D _ l h (by rw [hstepH]; exact h273), holdRk_rel S D s l h h273, hht']
        have hrs := (rank_step hn hr k v DEPTH h (Or.inr (Or.inr h273))).2 haw
        omega
      · simp only [eq_false h273, ↓reduceIte] at haw; exact absurd haw hkh
  · -- k = h: holder itself steps!
    have ekh : k = h := Classical.byContradiction hkh
    subst k
    by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400
    · -- 272..400: releasing a higher lock above l (`ht ≥ 1`)
      left
      have h273Tbl : allPcs progL.1 443 (fun p => !rg 272 400 p)
          (fun p ins => execOK ins && ins.keepsW "owner" && ins.def? != some "top" &&
            (ins.nextPcs p).all fun q => rg 272 402 q) = true := by decide +kernel
      obtain ⟨ins, hi, hok⟩ := allPcs_get h273Tbl (p := (s.cpu h).pc) (by omega) (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
      have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
        rw [step_execOK hi hok.1.1.1]; dsimp only
        rw [congrFun (exec_keepsW hok.1.1.2 _ _ _) l]; exact ho
      have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu h) v ins)
      have hpc' : 272 ≤ ((step prog s h v).cpu h).pc ∧ ((step prog s h v).cpu h).pc ≤ 402 := by
        rw [step_execOK hi hok.1.1.1]; simp only [upd_same]; simpa [rg] using hq
      have htop' : topOf ((step prog s h v).cpu h) = topOf (s.cpu h) := by
        have hnpush : ¬ pushing (s.cpu h) := fun hp => by unfold pushing at hp; omega
        have hnpush' : ¬ pushing ((step prog s h v).cpu h) := fun hp => by unfold pushing at hp; omega
        unfold topOf; simp only [hnpush, hnpush', show (s.cpu h).pc ≠ 403 by omega,
          show ((step prog s h v).cpu h).pc ≠ 403 by omega, ↓reduceIte]
        rw [step_execOK hi hok.1.1.1]; simp only [upd_same]
        exact exec_frame _ _ _ _ "top" hok.1.2
      have hht' : ht (step prog s h v) h l = ht s h l := by
        unfold ht; rw [htop', hclsL', hclsT']
      have hrs := rank_step hn hr h v DEPTH h (Or.inr (Or.inr h273))
      have hpos := rank_pos DEPTH s (c := s.cpu h) (Or.inr (Or.inr h273))
      refine ⟨ho', ?_, ?_⟩
      · rw [holdRk_rel S D s l h h273]
        by_cases h400' : ((step prog s h v).cpu h).pc ≤ 400
        · rw [holdRk_rel S D _ l h ⟨hpc'.1, h400'⟩, hht']; omega
        · by_cases h401' : ((step prog s h v).cpu h).pc = 401
          · rw [holdRk_401 S D _ l h h401', hht']; omega
          · rw [holdRk_402 S D _ l h (by omega), hht']; omega
      · intro haw
        unfold holdAw at haw; simp only [eq_true h273, ↓reduceIte] at haw
        rw [holdRk_rel S D s l h h273]
        by_cases h400' : ((step prog s h v).cpu h).pc ≤ 400
        · rw [holdRk_rel S D _ l h ⟨hpc'.1, h400'⟩, hht']; have := hrs.2 haw; omega
        · by_cases h401' : ((step prog s h v).cpu h).pc = 401
          · rw [holdRk_401 S D _ l h h401', hht']; omega
          · rw [holdRk_402 S D _ l h (by omega), hht']; omega
    · by_cases h401 : (s.cpu h).pc = 401
      · -- 401 -> 402 (relTail drops 2 -> 1)
        left
        have hht' : ht (step prog s h v) h l = ht s h l := by
          unfold ht topOf; step_simp h401 prog_eq; simp [pushing, h401]
        have hpc402 : ((step prog s h v).cpu h).pc = 402 := by step_simp h401 prog_eq; simp
        refine ⟨by step_simp h401 prog_eq; exact ho, ?_, fun _ => ?_⟩
        · rw [holdRk_402 S D _ l h hpc402, holdRk_401 S D s l h h401, hht']; omega
        · rw [holdRk_402 S D _ l h hpc402, holdRk_401 S D s l h h401, hht']; omega
      · by_cases h402 : (s.cpu h).pc = 402
        · -- 402 -> 403: ht strictly drops (cls[nb] < cls[l] = cls[top])!
          left
          have hC := hI.cpu h
          have hrelL := hC.relL (by omega)
          have hgave := hC.gave (by omega)
          have hnb := hC.nbOK (by omega)
          have hltL : s.g "cls" l < s.g "cls" ((s.cpu h).l "l") := by
            have := hlt273 (by omega)
            unfold topOf at this; simp only [show ¬ pushing (s.cpu h) by unfold pushing; omega,
              show (s.cpu h).pc ≠ 403 by omega, ↓reduceIte] at this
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
                eq_false (show (s.cpu h).pc ≠ 403 by omega), ↓reduceIte]
            have htop1 : topOf ((step prog s h v).cpu h) = (s.cpu h).l "nb" := by
              unfold topOf; step_simp h402 prog_eq; simp [pushing, upd_apply]
            have hcls1 : (step prog s h v).g "cls" ((s.cpu h).l "nb") = s.g "cls" ((s.cpu h).l "nb") := by
              step_simp h402 prog_eq; simp [Store.set_def]
            have hcls2 : (step prog s h v).g "cls" l = s.g "cls" l := by
              step_simp h402 prog_eq; simp [Store.set_def]
            unfold ht; rw [htop0, htop1, hcls1, hcls2]; omega
          have hmul := Nat.mul_le_mul_right (HOLD_STEP S D + REL_TAIL n) hhtDrop
          have hhs := (holdStepRank_bd S D ((step prog s h v).cpu h)).2
          have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
            step_simp h402 prog_eq; simp [Store.set_def, ho]
          have hpc403 : ((step prog s h v).cpu h).pc = 403 := by step_simp h402 prog_eq; simp
          refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
            rw [holdRk_step S D _ l h (by rw [hpc403]; omega), holdRk_402 S D s l h h402]
            omega
          }
        · by_cases h271 : (s.cpu h).pc = 271
          · -- 271: owner[top] := 0: top = l (the gate phase) or top ≠ l (272 with ht ≥ 1)
            by_cases el : (s.cpu h).l "l" = l
            · right
              have hgz := (ginv_reach hr).gz l (by omega)
              refine ⟨?_, ?_, ?_, ?_⟩
              · step_simp h271 prog_eq; simp [Store.set_def, el]
              · step_simp h271 prog_eq; simp [Store.set_def, hgz, ho]
              · step_simp h271 prog_eq; simp
              · step_simp h271 prog_eq; simp [upd_apply, el]
            · left
              have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
                step_simp h271 prog_eq; simp [Store.set_def, Ne.symm el, ho]
              have hht1 : 1 ≤ ht s h l := by
                have hrelL := (hI.cpu h).relL (by omega)
                obtain ⟨_, hle, heq⟩ := (hI.cpu h).ownsA (by omega) l (by rw [hI.ids h]; exact ho)
                have hneC : s.g "cls" l ≠ s.g "cls" ((s.cpu h).l "top") := fun e => el (by rw [hrelL.1]; exact (heq e).symm)
                unfold ht topOf; simp only [show ¬ pushing (s.cpu h) by unfold pushing; omega,
                  show (s.cpu h).pc ≠ 403 by omega, ↓reduceIte]; omega
              have hht' : ht (step prog s h v) h l = ht s h l := by
                unfold ht topOf; step_simp h271 prog_eq; simp [pushing, h271, Store.set_def, upd_apply]
              have hpc273 : ((step prog s h v).cpu h).pc = 272 := by step_simp h271 prog_eq; simp
              have hrel273 := rank_rel_le hn (hr.next h v) h (by rw [hpc273]; omega)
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
              have hhs : holdStepRank S D (s.cpu h) = 1 := by unfold holdStepRank; simp [h271]
              refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
                rw [holdRk_rel S D _ l h (by rw [hpc273]; omega),
                  holdRk_step S D s l h (by omega), hht', hhs]
                omega
              }
          · -- All remaining holder PCs: holdPlainP or {5, 7, 23, 49, 260, 266, 267, 269, 270, 403, 410, 413, 416}!
            left
            have hRem : holdPlainP (s.cpu h).pc = true ∨
                (s.cpu h).pc = 5 ∨ (s.cpu h).pc = 7 ∨ (s.cpu h).pc = 255 ∨
                (s.cpu h).pc = 260 ∨ (s.cpu h).pc = 266 ∨ (s.cpu h).pc = 267 ∨
                (s.cpu h).pc = 269 ∨ (s.cpu h).pc = 270 ∨ (s.cpu h).pc = 403 ∨
                (s.cpu h).pc = 410 ∨ (s.cpu h).pc = 413 ∨ (s.cpu h).pc = 416 := by
              have hnn := hW.nest h ho
              have hpcN : (s.cpu h).pc < 443 := pc_lt_443 hr h
              unfold holdPlainP rg pushing at *
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              omega
            -- Generic helper: if owner[l] unchanged, topOf unchanged, next pc outside 272..402, and holdStepRank drops, done!
            have finish : (step prog s h v).g "owner" l = h.val + 1 →
                topOf ((step prog s h v).cpu h) = topOf (s.cpu h) →
                ¬ (272 ≤ ((step prog s h v).cpu h).pc ∧ ((step prog s h v).cpu h).pc ≤ 402) →
                holdStepRank S D ((step prog s h v).cpu h) < holdStepRank S D (s.cpu h) →
                (step prog s h v).g "owner" l = h.val + 1 ∧
                  holdRk S D (step prog s h v) l h ≤ holdRk S D s l h ∧
                  (holdAw s h h → holdRk S D (step prog s h v) l h < holdRk S D s l h) := by
              intro ho' htop' hno273' hltR
              have hht' : ht (step prog s h v) h l = ht s h l := by
                unfold ht; rw [htop', hclsL', hclsT']
              refine ⟨ho', ?_, fun _ => ?_⟩ <;> {
                rw [holdRk_step S D _ l h hno273', holdRk_step S D s l h (by omega), hht']
                omega
              }
            rcases hRem with hpl | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
            · -- holdPlainP: table-driven!
              have hlt443 : (s.cpu h).pc < 443 := by
                simp only [holdPlainP, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                  decide_eq_true_eq] at hpl; omega
              obtain ⟨ins, hi, hok⟩ := allPcs_get tblHoldPlain (p := (s.cpu h).pc) hlt443 (by simp [hpl])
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
                have hne23 : (s.cpu h).pc ≠ 255 ∧ (s.cpu h).pc ≠ 260 ∧ (s.cpu h).pc ≠ 403 := by
                  refine ⟨fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl,
                    fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl,
                    fun e => by rw [e] at hpl; simp [holdPlainP, rg] at hpl⟩
                have hne23' : (execInstr s.g (s.cpu h) v ins).2.pc ≠ 255 := by
                  have h1 := List.all_eq_true.1 tblHoldHsr (s.cpu h).pc (List.mem_range.2 hlt443)
                  simp only [hpl, Bool.not_true, Bool.false_or] at h1
                  rw [← progL.2, hi] at h1
                  have h2 := List.all_eq_true.1 h1 _ hmem
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2; exact h2.2
                have hpushIff : pushing (execInstr s.g (s.cpu h) v ins).2 ↔ pushing (s.cpu h) := by
                  have hpe := eq_iff_iff.1 (congrArg (· = true) hq.1.2)
                  simp only [Bool.or_eq_true, beq_iff_eq] at hpe
                  unfold pushing; omega
                unfold topOf
                by_cases hp0 : pushing (s.cpu h)
                · simp only [hp0, hpushIff.2 hp0, ↓reduceIte]
                  exact exec_frame _ _ _ _ "l" dl
                · simp only [hp0, mt hpushIff.1 hp0, hne23.2.2, hq.1.1.2, ↓reduceIte]
                  exact exec_frame _ _ _ _ "top" dtop
              · rw [step_execOK hi hek]; simp only [upd_same]; omega
              · rw [step_execOK hi hek]; simp only [upd_same]
                refine holdStepRank_lt_of_const hpl ?_ rfl rfl
                rw [← progL.2, hi]; exact hmem
            · -- pc 5: br tt 443 -> 6
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 7: GoodOp gives op = 1, so 7 -> 266
              have htop := ((hI.cpu h).ownsA (Or.inl (by omega)) l (by rw [hI.ids h]; exact ho)).1
              have hop := hW.good h (Or.inl hp) htop
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [hop, pushing, hp]
              · step_simp hp prog_eq; simp [hop]
              · step_simp hp prog_eq; simp [hop, holdStepRank, hsrBase, hp]
            · -- pc 255: the owner word's compare-and-swap won, 255 -> 256
              have h0 : (s.cpu h).l "old" = 0 := ((ginv_reach hr).cpu h).oldZ hp
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [h0, pushing, hp]
              · step_simp hp prog_eq; simp [h0]
              · step_simp hp prog_eq; simp [h0, holdStepRank, hsrBase, hp]
            · -- pc 260: top := l, 260 -> 261 (topOf was l before and top' = l after!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 266: GoodOp gives op = 1 -> 267
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              have hop := hW.good h (Or.inr hp) htop
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [hop, pushing, hp]
              · step_simp hp prog_eq; simp [hop]
              · step_simp hp prog_eq; simp [hop, holdStepRank, hsrBase, hp]
            · -- pc 267: top ≠ 0 -> 269
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [htop, pushing, hp]
              · step_simp hp prog_eq; simp [htop]
              · step_simp hp prog_eq; simp [htop, holdStepRank, hsrBase, hp]
            · -- pc 269: l := top, 269 -> 270
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 270: nb := below[l], 270 -> 271 (drops by S > 0!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]; omega
            · -- pc 403: top := nb, 403 -> 404 (topOf was nb before and top' = nb after!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]
            · -- pc 410: br (op = 2) 415 -> 411 or 415 (both < S + D + 29!)
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2, pushing, hp]
              · step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2]
              · step_simp hp prog_eq; by_cases h2 : (s.cpu h).l "op" = 2 <;> simp [h2, holdStepRank, hsrBase, hp] <;> omega
            · -- pc 413: state := 1, 413 -> 414 (drops by D > 0!)
              apply finish
              · step_simp hp prog_eq; simp [Store.set_def, ho]
              · unfold topOf; step_simp hp prog_eq; simp [pushing, hp, upd_apply]
              · step_simp hp prog_eq; simp
              · step_simp hp prog_eq; simp [holdStepRank, hsrBase, hp]; omega
            · -- pc 416: top ≠ 0 -> 428
              have htop := ((hI.cpu h).ownsA (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) l
                (by rw [hI.ids h]; exact ho)).1
              apply finish
              · step_simp hp prog_eq; exact ho
              · unfold topOf; step_simp hp prog_eq; simp [htop, pushing, hp]
              · step_simp hp prog_eq; simp [htop]
              · step_simp hp prog_eq; simp [htop, holdStepRank, hsrBase, hp]

/-! ## Section 7: the gate named with the owner word clear -/

/-- Past the assignment that follows a gate won (`24`, `52`), `go` is 1. -/
def GoOne (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc = 25 ∨ (s.cpu c).pc = 53) → (s.cpu c).l "go" = 1

theorem go_one_reach (hr : Reach prog (init n) s) : GoOne s := by
  have htbl : allPcs progL.1 443 (fun p => p == 24 || p == 52)
      (fun p ins => execOK ins && (ins.nextPcs p).all fun q => q != 25 && q != 53) = true := by
    decide +kernel
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    intro c
    by_cases hck : c = k
    · subst hck
      by_cases hN' : 443 ≤ (s'.cpu c).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
        intro hp; omega
      have hN : (s'.cpu c).pc < 443 := by omega
      cases hx : ((s'.cpu c).pc == 24 || (s'.cpu c).pc == 52) with
      | false =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get htbl hN hx
        rw [← progL.2] at hi
        simp only [Bool.and_eq_true, List.all_eq_true] at ho
        rw [step_execOK hi ho.1]
        simp only [upd_same]
        have hq := ho.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
        intro hp; omega
      | true =>
        have hx' : (s'.cpu c).pc = 24 ∨ (s'.cpu c).pc = 52 := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hx
        rcases hx' with hp | hp <;> (step_simp hp prog_eq; intro _; simp [upd_apply])
    · rw [Model.step_cpu_other prog s' k c v hck]; exact ih c

private def gateW (_ : Nat) (ins : Instr) : Bool := execOK ins && ins.keepsW "gate"

set_option maxRecDepth 100000 in
private theorem tblGateW :
    allPcs progL.1 443 (fun p => p == 22 || p == 48 || p == 275 || p == 310 || p == 388 ||
      p == 390) gateW = true := by
  decide +kernel

/-- A step of another CPU leaves a named gate named as it is. -/
theorem gate_other (hr : Reach prog (init n) s) {l : Nat} {g k : Fin n} (v : Nat)
    (hg : s.g "gate" l = g.val + 1) (hkg : k ≠ g) :
    (step prog s k v).g "gate" l = g.val + 1 := by
  have hI := inv_reach hr
  have hG := (ginv_reach hr).cpu k
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hg
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 22 || (s.cpu k).pc == 48 || (s.cpu k).pc == 275 ||
      (s.cpu k).pc == 310 || (s.cpu k).pc == 388 || (s.cpu k).pc == 390) with
  | false =>
    obtain ⟨ins, hi, hok⟩ := allPcs_get tblGateW hN hx
    rw [← progL.2] at hi; simp only [gateW, Bool.and_eq_true] at hok
    rw [step_execOK hi hok.1]; dsimp only
    rw [congrFun (exec_keepsW hok.2 _ _ _) l]; exact hg
  | true =>
    have hx' : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 275 ∨
        (s.cpu k).pc = 310 ∨ (s.cpu k).pc = 388 ∨ (s.cpu k).pc = 390 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    -- a release that writes the gate holds it
    have hrel : ((s.cpu k).pc = 275 ∨ (s.cpu k).pc = 310 ∨ (s.cpu k).pc = 388 ∨
        (s.cpu k).pc = 390) → (s.cpu k).l "l" ≠ l := by
      intro hp el
      have hh : GHeld s.g (s.cpu k) := by
        by_cases h275 : (s.cpu k).pc = 275
        · exact hG.gateR (by omega)
        · exact hG.gateS (by omega) (hG.hgP (by omega))
      have := hh.1
      rw [el, hg, hI.ids k] at this
      exact hkg (Fin.ext (by omega))
    rcases hx' with hp | hp | hp | hp | hp | hp
    · by_cases el : (s.cpu k).l "l" = l
      · step_simp hp prog_eq; simp [el, hg]
      · step_simp hp prog_eq; by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;>
          simp [h0, Store.set_def, Ne.symm el, hg]
    · by_cases el : (s.cpu k).l "l" = l
      · step_simp hp prog_eq; simp [el, hg]
      · step_simp hp prog_eq; by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;>
          simp [h0, Store.set_def, Ne.symm el, hg]
    · have hne := hrel (by omega)
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, hg]
    · have hne := hrel (by omega)
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, hg]
    · have hne := hrel (by omega)
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, hg]
    · have hne := hrel (by omega)
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, hg]

/-- A sleeper that has been woken, or has seen that it was. -/
def woken (g : Store) (c : Cpu) : Prop :=
  g "state" (c.id + 1) = WAKING ∨ ((c.pc = 247 ∨ c.pc = 250) ∧ c.l "st2" ≠ 0)

instance (g : Store) (c : Cpu) : Decidable (woken g c) := by unfold woken; infer_instance

/-- Steps left to the release that hands thread `τ` the gate of `l`
before it has woken it: 1 at the wake, 2 and 3 at the jumps before. -/
noncomputable def hpend (s : Sys n) (τ l : Nat) : Nat :=
  open Classical in
  if ∃ r : Fin n, (s.cpu r).pc = 392 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l then 1
  else if ∃ r : Fin n, (s.cpu r).pc = 391 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l then 2
  else 3

theorem hpend_bd (s : Sys n) (τ l : Nat) : 1 ≤ hpend s τ l ∧ hpend s τ l ≤ 3 := by
  unfold hpend; (repeat' split) <;> omega

/-- The release's slow path while it may still hold the gate. -/
abbrev slowG (p : Nat) : Prop := (282 ≤ p ∧ p ≤ 310) ∨ (313 ≤ p ∧ p ≤ 388) ∨ p = 390

/-- Rank of a woken sleeper in its sleep loop: its steps to leave it. -/
def wRk (c : Cpu) : Nat :=
  if c.pc = 247 then (if c.l "st2" = 0 then 16 else 12)
  else if c.pc = 250 then (if c.l "st2" = 0 then 17 else 13)
  else if c.pc = 249 then 14
  else if c.pc = 248 then 15
  else 18

theorem wRk_bd (c : Cpu) : 0 < wRk c ∧ wRk c ≤ 18 := by
  unfold wRk; refine ⟨?_, ?_⟩ <;> (repeat' split) <;> omega

/-- Rank of the thread the gate names, the owner word clear. -/
noncomputable def gRk (s : Sys n) (c : Cpu) : Nat :=
  if c.pc = 272 then GREL n + 4
  else if c.pc = 273 then GREL n + 3
  else if c.pc = 274 then GREL n + 2
  else if c.pc = 275 then GREL n + 1
  else if slowG c.pc then GA_MAX + PHASE_FREE_MAX n + 5 + rank DEPTH s c
  else if c.pc = 254 then 1
  else if c.pc = 21 then (if c.l "go" = 0 then 8 else 2)
  else if c.pc = 253 then (if c.l "go" = 0 then 9 else 3)
  else if c.pc = 25 ∨ c.pc = 53 then 4
  else if c.pc = 24 ∨ c.pc = 52 then 5
  else if c.pc = 23 ∨ c.pc = 51 then 6
  else if c.pc = 22 ∨ c.pc = 50 then 7
  else if c.pc = 49 then 8
  else if c.pc = 252 then 10
  else if c.pc = 251 then 11
  else if woken s.g c then wRk c
  else 18 + hpend s (c.id + 1) (c.l "l")

/-- Awaited CPU for the thread `g` the gate names. -/
def gAw (s : Sys n) (g m : Fin n) : Prop :=
  if slowG (s.cpu g).pc then LAw g s m
  else if (246 ≤ (s.cpu g).pc ∧ (s.cpu g).pc ≤ 250) ∧ ¬ woken s.g (s.cpu g) then
    handing (s.cpu m) (g.val + 1) ((s.cpu g).l "l")
  else m = g

theorem gRk_slow (s : Sys n) (c : Cpu) (hp : slowG c.pc) :
    gRk s c = GA_MAX + PHASE_FREE_MAX n + 5 + rank DEPTH s c := by
  unfold gRk
  simp only [show c.pc ≠ 272 by omega, show c.pc ≠ 273 by omega, show c.pc ≠ 274 by omega,
    show c.pc ≠ 275 by omega, eq_true hp, ↓reduceIte]

theorem ite_le_of {p : Prop} [Decidable p] {a b m : Nat} (ha : a ≤ m) (hb : b ≤ m) :
    (if p then a else b) ≤ m := by split <;> assumption

theorem ite_pos_of {p : Prop} [Decidable p] {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    0 < (if p then a else b) := by split <;> assumption

/-- Off the release, the gate's thread has a rank of at most `GA_MAX`. -/
theorem gRk_acq_le (s : Sys n) (c : Cpu) (hp : c.pc ≤ 254) : 0 < gRk s c ∧ gRk s c ≤ GA_MAX := by
  have hb := hpend_bd s (c.id + 1) (c.l "l")
  have hwr := wRk_bd c
  unfold gRk GA_MAX
  simp only [show c.pc ≠ 272 by omega, show c.pc ≠ 273 by omega, show c.pc ≠ 274 by omega,
    show c.pc ≠ 275 by omega, show ¬ slowG c.pc by omega, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · repeat' (first | apply ite_pos_of | omega)
  · repeat' (first | apply ite_le_of | omega)

/-- One release at a time is under a lock's chain. -/
theorem rel_unique (hI : Inv s) {a b : Fin n} (ha : relP (s.cpu a).pc) (hb : relP (s.cpu b).pc)
    (e : (s.cpu a).l "l" = (s.cpu b).l "l") : a = b := by
  have h1 := relHolds hI ha
  have h2 := relHolds hI hb
  rw [e] at h1
  exact hI.chains.one a b _ h1 h2

/-- The wake at `392` leaves its thread `WAKING`. -/
theorem wake_wakes (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 392) :
    (step prog s k v).g "state" ((s.cpu k).l "t") = WAKING := by
  have hbl := wake_finds_blocked hn hr k hp
  step_simp hp prog_eq
  simp [hbl, BLOCKED, Store.set_def, WAKING]

/-- No step but the handing release's own wake raises `hpend`. -/
theorem hpend_le (k : Fin n) (v : Nat) (τ l : Nat)
    (hk : ¬ ((s.cpu k).pc = 392 ∧ (s.cpu k).l "t" = τ ∧ (s.cpu k).l "l" = l)) :
    hpend (step prog s k v) τ l ≤ hpend s τ l := by
  have hoth : ∀ r : Fin n, r ≠ k → (step prog s k v).cpu r = s.cpu r :=
    fun r hrk => Model.step_cpu_other prog s k r v hrk
  have hb := hpend_bd (step prog s k v) τ l
  have hb0 := hpend_bd s τ l
  by_cases h1 : ∃ r : Fin n, (s.cpu r).pc = 392 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l
  · obtain ⟨r, hr⟩ := h1
    have hrk : r ≠ k := fun e => by subst e; exact hk hr
    have h1' : ∃ r : Fin n, ((step prog s k v).cpu r).pc = 392 ∧
        ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l :=
      ⟨r, by rw [hoth r hrk]; exact hr⟩
    have e' : hpend (step prog s k v) τ l = 1 := by unfold hpend; simp only [h1', ↓reduceIte]
    omega
  · by_cases h2 : ∃ r : Fin n, (s.cpu r).pc = 391 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l
    · have e : hpend s τ l = 2 := by unfold hpend; simp only [h1, h2, ↓reduceIte]
      obtain ⟨r, hr⟩ := h2
      have h' : (∃ r : Fin n, ((step prog s k v).cpu r).pc = 392 ∧
          ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l) ∨
          (∃ r : Fin n, ((step prog s k v).cpu r).pc = 391 ∧
          ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l) := by
        by_cases hrk : r = k
        · subst hrk
          have hp := hr.1
          left; refine ⟨r, ?_, ?_, ?_⟩
          · step_simp hp prog_eq; simp
          · step_simp hp prog_eq; simp [hr.2.1]
          · step_simp hp prog_eq; simp [hr.2.2]
        · right; exact ⟨r, by rw [hoth r hrk]; exact hr⟩
      have e' : hpend (step prog s k v) τ l ≤ 2 := by
        unfold hpend
        by_cases h9 : ∃ r : Fin n, ((step prog s k v).cpu r).pc = 392 ∧
          ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l
        · simp only [h9, ↓reduceIte]; omega
        · rcases h' with h' | h'
          · exact absurd h' h9
          · simp only [h9, h', ↓reduceIte]; omega
      omega
    · have e : hpend s τ l = 3 := by unfold hpend; simp only [h1, h2, ↓reduceIte]
      omega

/-- The handing release's two jumps lower `hpend`. -/
theorem hpend_lt (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (τ l : Nat)
    (hh : handing (s.cpu k) τ l) (h392 : (s.cpu k).pc ≠ 392) :
    hpend (step prog s k v) τ l < hpend s τ l := by
  have hI := inv_reach hr
  have huniq : ∀ r : Fin n, (391 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 392) → (s.cpu r).l "l" = l →
      r = k := fun r hp hl =>
    rel_unique hI (by unfold relP; omega) (by have := hh.1; unfold relP; omega)
      (by rw [hl, hh.2.2])
  have h1 : ¬ ∃ r : Fin n, (s.cpu r).pc = 392 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l :=
    fun ⟨r, hr⟩ => by have := huniq r (by omega) hr.2.2; subst this; exact h392 hr.1
  rcases hh.1 with hp | hp | hp
  · -- 389 -> 391
    have h2 : ¬ ∃ r : Fin n, (s.cpu r).pc = 391 ∧ (s.cpu r).l "t" = τ ∧ (s.cpu r).l "l" = l :=
      fun ⟨r, hr⟩ => by have := huniq r (by omega) hr.2.2; subst this; omega
    have e : hpend s τ l = 3 := by unfold hpend; simp only [h1, h2, ↓reduceIte]
    have h' : ∃ r : Fin n, ((step prog s k v).cpu r).pc = 391 ∧
        ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l := by
      refine ⟨k, ?_, ?_, ?_⟩
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [hh.2.1]
      · step_simp hp prog_eq; simp [hh.2.2]
    have e' : hpend (step prog s k v) τ l ≤ 2 := by
      unfold hpend
      by_cases h9 : ∃ r : Fin n, ((step prog s k v).cpu r).pc = 392 ∧
        ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l
      · simp only [h9, ↓reduceIte]; omega
      · simp only [h9, h', ↓reduceIte]; omega
    omega
  · -- 391 -> 392
    have e : 2 ≤ hpend s τ l := by unfold hpend; simp only [h1, ↓reduceIte]; split <;> omega
    have h' : ∃ r : Fin n, ((step prog s k v).cpu r).pc = 392 ∧
        ((step prog s k v).cpu r).l "t" = τ ∧ ((step prog s k v).cpu r).l "l" = l := by
      refine ⟨k, ?_, ?_, ?_⟩
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [hh.2.1]
      · step_simp hp prog_eq; simp [hh.2.2]
    have e' : hpend (step prog s k v) τ l = 1 := by unfold hpend; simp only [h', ↓reduceIte]
    omega
  · exact absurd hp h392

/-- The rank in the sleep loop. -/
theorem gRk_loop (s : Sys n) (c : Cpu) (hp : 246 ≤ c.pc ∧ c.pc ≤ 250) :
    gRk s c = if woken s.g c then wRk c else 18 + hpend s (c.id + 1) (c.l "l") := by
  unfold gRk
  simp only [show c.pc ≠ 272 by omega, show c.pc ≠ 273 by omega, show c.pc ≠ 274 by omega,
    show c.pc ≠ 275 by omega, show ¬ slowG c.pc by omega, show c.pc ≠ 254 by omega,
    show c.pc ≠ 21 by omega, show c.pc ≠ 253 by omega, show ¬ (c.pc = 25 ∨ c.pc = 53) by omega,
    show ¬ (c.pc = 24 ∨ c.pc = 52) by omega, show ¬ (c.pc = 23 ∨ c.pc = 51) by omega,
    show ¬ (c.pc = 22 ∨ c.pc = 50) by omega, show c.pc ≠ 49 by omega, show c.pc ≠ 252 by omega,
    show c.pc ≠ 251 by omega, ↓reduceIte]

/-- **The gate phase's step**: with the owner word clear and the gate
naming thread `g`, a step that keeps `Want` leaves the gate `g`'s with a
rank no higher, lower if the step is the awaited CPU's; or frees the
gate, which only a release does; or is a release's hand of the gate to a
sleeper. -/
theorem gate_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (h0 : s.g "owner" l = 0) {g : Fin n} (hg : s.g "gate" l = g.val + 1)
    (k : Fin n) (v : Nat) (hna : ¬ acq (step prog s k v) l) :
    ((step prog s k v).g "gate" l = g.val + 1 ∧
      gRk (step prog s k v) ((step prog s k v).cpu g) ≤ gRk s (s.cpu g) ∧
      (gAw s g k → gRk (step prog s k v) ((step prog s k v).cpu g) < gRk s (s.cpu g))) ∨
    ((step prog s k v).g "gate" l = 0 ∧ GA_MAX + PHASE_FREE_MAX n < gRk s (s.cpu g)) ∨
    (∃ t : Fin n, (step prog s k v).g "gate" l = t.val + 1 ∧
      gRk (step prog s k v) ((step prog s k v).cpu t) ≤ GA_MAX ∧ GA_MAX < gRk s (s.cpu g)) := by
  have hI := inv_reach hr
  have hG := (ginv_reach hr).cpu g
  have hH := (hinv_reach hn hr).cpu g
  have hid := hI.ids g
  obtain ⟨hgl, hhold⟩ : (s.cpu g).l "l" = l ∧ holdP (s.cpu g).pc := by
    rcases gate_back hn hr g l hg with ho | h
    · omega
    · exact h
  have hgate : s.g "gate" ((s.cpu g).l "l") = (s.cpu g).id + 1 := by rw [hgl, hg, hid]
  have hne0 : s.g "gate" ((s.cpu g).l "l") ≠ 0 := by rw [hgate]; omega
  by_cases hkg : k ≠ g
  · left
    have hg' := gate_other hr v hg hkg
    have hstep := Model.step_cpu_other prog s k g v (fun e => hkg e.symm)
    refine ⟨hg', ?_⟩
    rw [hstep]
    by_cases hslow : slowG (s.cpu g).pc
    · have hrs := rank_step hn hr k v DEPTH g (Or.inr (Or.inr (by omega)))
      rw [hstep] at hrs
      rw [gRk_slow _ _ hslow, gRk_slow _ _ hslow]
      refine ⟨by have := hrs.1; omega, fun haw => ?_⟩
      unfold gAw at haw; simp only [eq_true hslow, ↓reduceIte] at haw
      have := hrs.2 haw; omega
    · by_cases hloop : 246 ≤ (s.cpu g).pc ∧ (s.cpu g).pc ≤ 250
      · rw [gRk_loop _ _ hloop, gRk_loop _ _ hloop]
        have hwr := wRk_bd (s.cpu g)
        have hb := hpend_bd s ((s.cpu g).id + 1) ((s.cpu g).l "l")
        by_cases hw : woken s.g (s.cpu g)
        · have hw' : woken (step prog s k v).g (s.cpu g) := by
            rcases hw with h | h
            · exact Or.inl (state_waking_other hr k g v hkg h)
            · exact Or.inr h
          simp only [hw, hw', ↓reduceIte]
          refine ⟨Nat.le_refl _, fun haw => ?_⟩
          unfold gAw at haw
          simp only [eq_false hslow, hw, not_true_eq_false, and_false, ↓reduceIte] at haw
          exact absurd haw hkg
        · by_cases hw' : woken (step prog s k v).g (s.cpu g)
          · simp only [hw, hw', ↓reduceIte]
            exact ⟨by omega, fun _ => by omega⟩
          · simp only [hw, hw', ↓reduceIte]
            have hnot392 : ¬ ((s.cpu k).pc = 392 ∧ (s.cpu k).l "t" = (s.cpu g).id + 1 ∧
                (s.cpu k).l "l" = (s.cpu g).l "l") := fun h => hw' (Or.inl (by
              have := wake_wakes hn hr k v h.1; rw [h.2.1] at this; exact this))
            have hle := hpend_le k v ((s.cpu g).id + 1) ((s.cpu g).l "l") hnot392
            refine ⟨by omega, fun haw => ?_⟩
            unfold gAw at haw
            simp only [eq_false hslow, hloop, hw, not_false_eq_true, and_self, ↓reduceIte] at haw
            rw [← hid] at haw
            have h392 : (s.cpu k).pc ≠ 392 := fun e => hnot392 ⟨e, haw.2.1, haw.2.2⟩
            have := hpend_lt hr k v _ _ haw h392
            omega
      · have hpcs : (s.cpu g).pc = 21 ∨ (s.cpu g).pc = 22 ∨ (s.cpu g).pc = 23 ∨
            (s.cpu g).pc = 24 ∨ (s.cpu g).pc = 25 ∨ (s.cpu g).pc = 49 ∨ (s.cpu g).pc = 50 ∨
            (s.cpu g).pc = 51 ∨ (s.cpu g).pc = 52 ∨ (s.cpu g).pc = 53 ∨ (s.cpu g).pc = 251 ∨
            (s.cpu g).pc = 252 ∨ (s.cpu g).pc = 253 ∨ (s.cpu g).pc = 254 ∨
            (s.cpu g).pc = 272 ∨ (s.cpu g).pc = 273 ∨ (s.cpu g).pc = 274 ∨
            (s.cpu g).pc = 275 := by
          unfold holdP at hhold; omega
        have e : gRk (step prog s k v) (s.cpu g) = gRk s (s.cpu g) := by
          unfold gRk
          rcases hpcs with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
            hp | hp | hp | hp <;> simp [hp, slowG]
        refine ⟨by rw [e]; exact Nat.le_refl _, fun haw => ?_⟩
        unfold gAw at haw
        simp only [eq_false hslow, eq_false (show ¬ ((246 ≤ (s.cpu g).pc ∧ (s.cpu g).pc ≤ 250) ∧
          ¬ woken s.g (s.cpu g)) from fun h => hloop h.1), ↓reduceIte] at haw
        exact absurd haw hkg
  · have ekg : k = g := Classical.byContradiction hkg
    subst k
    have hc : (s.cpu g).pc = 21 ∨ (s.cpu g).pc = 22 ∨ (s.cpu g).pc = 23 ∨
        (s.cpu g).pc = 24 ∨ (s.cpu g).pc = 25 ∨ (s.cpu g).pc = 49 ∨ (s.cpu g).pc = 50 ∨
        (s.cpu g).pc = 51 ∨ (s.cpu g).pc = 52 ∨ (s.cpu g).pc = 53 ∨ (s.cpu g).pc = 251 ∨
        (s.cpu g).pc = 252 ∨ (s.cpu g).pc = 253 ∨ (s.cpu g).pc = 254 ∨
        (s.cpu g).pc = 272 ∨ (s.cpu g).pc = 273 ∨ (s.cpu g).pc = 274 ∨
        (s.cpu g).pc = 275 ∨ (246 ≤ (s.cpu g).pc ∧ (s.cpu g).pc ≤ 250) ∨
        slowG (s.cpu g).pc := by
      unfold holdP at hhold; omega
    rcases hc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hloop | hs
    · -- 21: by `go`
      by_cases hgo : (s.cpu g).l "go" = 0
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
    · -- 22: the compare-and-swap finds the gate the thread's own
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simp [hne0]; exact hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hne0]
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hne0]
    · -- 23: the test of a gate that is the thread's
      have hself := (hI.cpu g).selfId (by omega)
      have hmine := hH.mineW (Or.inl hp) hgate
      rcases hmine with hm | hm
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
    · -- 24
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 25
      have hgo1 := go_one_reach hr g (Or.inl hp)
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo1] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo1] <;> (try split) <;> omega
    · -- 49: the test of a gate that is the thread's
      have hself := (hI.cpu g).selfId (by omega)
      have hmine := hH.mineW (Or.inr hp) hgate
      rcases hmine with hm | hm
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hm, hself]
    · -- 50
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 51
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 52
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 53
      have hgo1 := go_one_reach hr g (Or.inr hp)
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo1] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo1] <;> (try split) <;> omega
    · -- 251
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 252
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 253: by `go`
      by_cases hgo : (s.cpu g).l "go" = 0
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hgo]
    · -- 254: the owner word's compare-and-swap takes the lock
      exfalso; apply hna
      refine ⟨g, ?_, ?_⟩
      · step_simp hp prog_eq; simp [upd_apply, hgl]
      · step_simp hp prog_eq; simp
    · -- 272
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 273
      left
      refine ⟨?_, ?_, fun _ => ?_⟩
      · step_simp hp prog_eq; simpa [Store.set_def] using hg
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
      · step_simp hp prog_eq; simp [gRk, slowG, hp] <;> (try split) <;> omega
    · -- 274: the first look at the flag
      by_cases hw0 : (s.cpu g).l "w" = 0
      · left
        refine ⟨?_, ?_, fun _ => ?_⟩
        · step_simp hp prog_eq; simpa [Store.set_def] using hg
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hw0]
        · step_simp hp prog_eq; simp [gRk, slowG, hp, hw0]
      · left
        have hpc' : ((step prog s g v).cpu g).pc = 282 := by step_simp hp prog_eq; simp [hw0]
        have hrk := rank_rel_le hn (hr.next g v) g (by rw [hpc']; omega)
        have hwa := wait_anti n (a := 1)
          (b := (step prog s g v).g "cls" (((step prog s g v).cpu g).l "l") + 1) (by omega)
        have e0 : gRk s (s.cpu g) = GREL n + 2 := by simp [gRk, slowG, hp]
        have e1 := gRk_slow (step prog s g v) ((step prog s g v).cpu g) (Or.inl (by omega))
        refine ⟨by step_simp hp prog_eq; exact hg, by rw [e0, e1]; unfold GREL; omega,
          fun _ => by rw [e0, e1]; unfold GREL; omega⟩
    · -- 275: the fast path frees the gate
      right; left
      refine ⟨by step_simp hp prog_eq; simp [Store.set_def, hgl], ?_⟩
      have e0 : gRk s (s.cpu g) = GREL n + 1 := by simp [gRk, slowG, hp]
      rw [e0]; unfold GREL; omega
    · -- 246..250: the sleeper handed the gate
      have hself := (hI.cpu g).selfId (by omega)
      have hloopTbl : allPcs progL.1 443 (fun p => !rg 246 250 p)
          (fun p ins => execOK ins && ins.keepsW "gate" && ins.keepsW "state" &&
            ins.def? != some "l" && (ins.nextPcs p).all fun q => rg 246 251 q) = true := by
        decide +kernel
      obtain ⟨ins, hi, hok⟩ := allPcs_get hloopTbl (p := (s.cpu g).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨hek, kg⟩, kst⟩, dl⟩, hq⟩ := hok
      have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu g) v ins)
      have hgate' : (step prog s g v).g "gate" l = g.val + 1 := by
        rw [step_execOK hi hek]; dsimp only
        rw [congrFun (exec_keepsW kg _ _ _) l]; exact hg
      have hstate' : ∀ τ, (step prog s g v).g "state" τ = s.g "state" τ := by
        intro τ; rw [step_execOK hi hek]; dsimp only
        exact congrFun (exec_keepsW kst _ _ _) τ
      have hl' : ((step prog s g v).cpu g).l "l" = (s.cpu g).l "l" := by
        rw [step_execOK hi hek]; simp only [upd_same]; exact exec_frame _ _ _ _ "l" dl
      have hid' : ((step prog s g v).cpu g).id = (s.cpu g).id := by
        rw [step_execOK hi hek]; simp only [upd_same]
        cases ins <;> simp_all [execInstr, execOK]
      have hpcR : 246 ≤ ((step prog s g v).cpu g).pc ∧ ((step prog s g v).cpu g).pc ≤ 251 := by
        rw [step_execOK hi hek]; simp only [upd_same]; simpa [rg] using hq'
      left
      refine ⟨hgate', ?_⟩
      have hwr := wRk_bd (s.cpu g)
      have hwr' := wRk_bd ((step prog s g v).cpu g)
      have hb := hpend_bd s ((s.cpu g).id + 1) ((s.cpu g).l "l")
      by_cases hw : woken s.g (s.cpu g)
      · -- woken: the thread's own steps leave the loop
        have e0 : gRk s (s.cpu g) = wRk (s.cpu g) := by
          rw [gRk_loop _ _ hloop]; simp only [hw, ↓reduceIte]
        have hlt : gRk (step prog s g v) ((step prog s g v).cpu g) < wRk (s.cpu g) := by
          have hp5 : (s.cpu g).pc = 246 ∨ (s.cpu g).pc = 247 ∨ (s.cpu g).pc = 248 ∨
              (s.cpu g).pc = 249 ∨ (s.cpu g).pc = 250 := by omega
          have hstW : ¬ ((s.cpu g).pc = 247 ∨ (s.cpu g).pc = 250) ∨ (s.cpu g).l "st2" = 0 →
              s.g "state" ((s.cpu g).id + 1) = WAKING := by
            intro h
            rcases hw with h1 | ⟨h1, h2⟩
            · exact h1
            · rcases h with h | h
              · exact absurd h1 h
              · exact absurd h h2
          rcases hp5 with hp | hp | hp | hp | hp
          · have hst := hstW (Or.inl (by omega))
            step_simp hp prog_eq
            simp [gRk, slowG, woken, wRk, hp, hst, hself, upd_apply, WAKING]
          · by_cases hs0 : (s.cpu g).l "st2" = 0
            · have hst := hstW (Or.inr hs0)
              step_simp hp prog_eq
              simp [gRk, slowG, woken, wRk, hp, hst, hs0]
            · step_simp hp prog_eq
              simp [gRk, slowG, wRk, hp, hs0]
          · have hst := hstW (Or.inl (by omega))
            step_simp hp prog_eq
            simp [gRk, slowG, woken, wRk, hp, hst]
          · have hst := hstW (Or.inl (by omega))
            step_simp hp prog_eq
            simp [gRk, slowG, woken, wRk, hp, hst, hself, upd_apply, WAKING]
          · by_cases hs0 : (s.cpu g).l "st2" = 0
            · have hst := hstW (Or.inr hs0)
              step_simp hp prog_eq
              simp [gRk, slowG, woken, wRk, hp, hst, hs0]
            · step_simp hp prog_eq
              simp [gRk, slowG, woken, wRk, hp, hs0]
        exact ⟨by rw [e0]; omega, fun _ => by rw [e0]; exact hlt⟩
      · -- not woken: the thread's own steps wait; the handing release is awaited
        have e0 : gRk s (s.cpu g) = 18 + hpend s ((s.cpu g).id + 1) ((s.cpu g).l "l") := by
          rw [gRk_loop _ _ hloop]; simp only [hw, ↓reduceIte]
        have hs2 : ((s.cpu g).pc = 247 ∨ (s.cpu g).pc = 250) → (s.cpu g).l "st2" = 0 :=
          fun h => Classical.byContradiction fun h2 => hw (Or.inr ⟨h, h2⟩)
        have hpc250 : ((step prog s g v).cpu g).pc ≤ 250 := by
          by_cases h247 : (s.cpu g).pc = 247
          · step_simp h247 prog_eq; simp [hs2 (Or.inl h247)]
          · have hnext : allPcs progL.1 443 (fun p => !(rg 246 250 p && p != 247))
                (fun p ins => (ins.nextPcs p).all fun q => rg 246 250 q) = true := by
              decide +kernel
            obtain ⟨ins2, hi2, hok2⟩ := allPcs_get hnext (p := (s.cpu g).pc) (by omega)
              (by simp [rg, h247]; omega)
            rw [← progL.2] at hi2
            rw [hi] at hi2; injection hi2 with e; subst e
            have := List.all_eq_true.1 hok2 _ (Wait.exec_pc_mem s.g (s.cpu g) v ins)
            rw [step_execOK hi hek]; simp only [upd_same]
            simp only [rg, Bool.and_eq_true, decide_eq_true_eq] at this; omega
        have hle := hpend_le (s := s) g v ((s.cpu g).id + 1) ((s.cpu g).l "l")
          (fun h => by omega)
        have hle' : gRk (step prog s g v) ((step prog s g v).cpu g) ≤
            18 + hpend s ((s.cpu g).id + 1) ((s.cpu g).l "l") := by
          rw [gRk_loop _ _ ⟨hpcR.1, hpc250⟩, hid', hl']
          split <;> omega
        refine ⟨by rw [e0]; exact hle', fun haw => ?_⟩
        unfold gAw at haw
        simp only [eq_false (show ¬ slowG (s.cpu g).pc by omega), hloop, hw, not_false_eq_true,
          and_self, ↓reduceIte] at haw
        have := haw.1; omega
    · -- the release's slow path, holding the gate
      have hhg : (s.cpu g).l "hg" ≠ 0 := fun e => hH.slow0 hs e hgate
      have e0 := gRk_slow s (s.cpu g) hs
      have hpos := rank_pos DEPTH s (c := s.cpu g) (Or.inr (Or.inr (by omega)))
      by_cases h310 : (s.cpu g).pc = 310 ∨ (s.cpu g).pc = 390
      · right; left
        refine ⟨?_, by rw [e0]; omega⟩
        rcases h310 with hp | hp <;> (step_simp hp prog_eq; simp [Store.set_def, hgl])
      · by_cases h388 : (s.cpu g).pc = 388
        · right; right
          obtain ⟨j, hj, hjp, hjl, _, _⟩ := popped hn hr g (by unfold popP; omega)
          have hpt : pT (s.cpu g) = (s.cpu g).l "t" := by unfold pT; simp [h388]
          rw [hpt] at hj
          have hjg : j ≠ g := fun e => by subst e; omega
          refine ⟨j, ?_, ?_, by rw [e0]; unfold GA_MAX; omega⟩
          · step_simp h388 prog_eq; simp [Store.set_def, hgl, hj]
          · rw [Model.step_cpu_other prog s g j v hjg]; exact (gRk_acq_le _ _ (by omega)).2
        · -- stays on the slow path with the gate
          left
          have hrs := rank_step hn hr g v DEPTH g (Or.inr (Or.inr (by omega)))
          have hstay : (step prog s g v).g "gate" l = g.val + 1 ∧
              slowG ((step prog s g v).cpu g).pc := by
            by_cases h309 : (s.cpu g).pc = 309
            · exact ⟨by step_simp h309 prog_eq; exact hg, by step_simp h309 prog_eq; simp [hhg, slowG]⟩
            · by_cases h385 : (s.cpu g).pc = 385
              · exact ⟨by step_simp h385 prog_eq; exact hg,
                  by step_simp h385 prog_eq; simp [hhg, slowG]⟩
              · have hslowTbl : allPcs progL.1 443
                    (fun p => !((rg 282 308 p || rg 313 384 p || p == 386 || p == 387)))
                    (fun p ins => execOK ins && ins.keepsW "gate" &&
                      (ins.nextPcs p).all fun q => rg 282 310 q || rg 313 388 q || q == 390)
                    = true := by decide +kernel
                obtain ⟨ins, hi, hok⟩ := allPcs_get hslowTbl (p := (s.cpu g).pc) (by omega)
                  (by simp [rg]; omega)
                rw [← progL.2] at hi
                simp only [Bool.and_eq_true, List.all_eq_true] at hok
                have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu g) v ins)
                refine ⟨?_, ?_⟩
                · rw [step_execOK hi hok.1.1]; dsimp only
                  rw [congrFun (exec_keepsW hok.1.2 _ _ _) l]; exact hg
                · rw [step_execOK hi hok.1.1]; simp only [upd_same]
                  simp only [rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                    beq_iff_eq] at hq
                  show _ ∨ _ ∨ _
                  omega
          have e1 := gRk_slow (step prog s g v) ((step prog s g v).cpu g) hstay.2
          refine ⟨hstay.1, by rw [e0, e1]; have := hrs.1; omega, fun haw => ?_⟩
          unfold gAw at haw; simp only [eq_true hs, ↓reduceIte] at haw
          have := hrs.2 haw
          rw [e0, e1]; omega

/-! ## Section 8: the measure, the awaited CPU and the bound -/

/-- A nonzero gate names a CPU's thread. -/
theorem gate_real (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (h : s.g "gate" l ≠ 0) : ∃ g : Fin n, s.g "gate" l = g.val + 1 := by
  have hB := (claim_reach hn hr).gateB l
  exact ⟨⟨s.g "gate" l - 1, by omega⟩, by show s.g "gate" l = s.g "gate" l - 1 + 1; omega⟩

/-- The rank of the thread a gate names is positive and within `PHASE_B_MAX n`. -/
theorem gRk_bd (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (g : Fin n)
    (hh : holdP (s.cpu g).pc) :
    0 < gRk s (s.cpu g) ∧ gRk s (s.cpu g) ≤ PHASE_B_MAX n := by
  by_cases h254 : (s.cpu g).pc ≤ 254
  · have := gRk_acq_le s (s.cpu g) h254
    unfold PHASE_B_MAX GREL; omega
  · by_cases hs : slowG (s.cpu g).pc
    · have hrk := rank_rel_le hn hr g (by omega)
      have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu g).l "l") + 1) (by omega)
      rw [gRk_slow _ _ hs]; unfold PHASE_B_MAX GREL; omega
    · have hp : (s.cpu g).pc = 272 ∨ (s.cpu g).pc = 273 ∨ (s.cpu g).pc = 274 ∨
          (s.cpu g).pc = 275 := by unfold holdP at hh; omega
      unfold PHASE_B_MAX
      rcases hp with hp | hp | hp | hp <;> simp [gRk, hp] <;> omega

/-- A free gate that a step leaves named was won by that step's
compare-and-swap. -/
theorem gate_from_free (hr : Reach prog (init n) s) {l : Nat} (k : Fin n) (v : Nat)
    (hg0 : s.g "gate" l = 0) (hg' : (step prog s k v).g "gate" l ≠ 0) :
    (step prog s k v).g "gate" l = k.val + 1 ∧ ((step prog s k v).cpu k).pc ≤ 254 := by
  have hI := inv_reach hr
  have hG := (ginv_reach hr).cpu k
  by_cases hN' : 443 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hg'
    exact absurd hg0 hg'
  have hN : (s.cpu k).pc < 443 := by omega
  cases hx : ((s.cpu k).pc == 22 || (s.cpu k).pc == 48 || (s.cpu k).pc == 275 ||
      (s.cpu k).pc == 310 || (s.cpu k).pc == 388 || (s.cpu k).pc == 390) with
  | false =>
    exfalso
    obtain ⟨ins, hi, hok⟩ := allPcs_get tblGateW hN hx
    rw [← progL.2] at hi; simp only [gateW, Bool.and_eq_true] at hok
    rw [step_execOK hi hok.1] at hg'; dsimp only at hg'
    rw [congrFun (exec_keepsW hok.2 _ _ _) l] at hg'; exact hg' hg0
  | true =>
    have hx' : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 275 ∨
        (s.cpu k).pc = 310 ∨ (s.cpu k).pc = 388 ∨ (s.cpu k).pc = 390 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    have hself : (17 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 258) → (s.cpu k).l "self" = k.val + 1 :=
      fun h => by rw [(hI.cpu k).selfId h, hI.ids k]
    have hrel : ((s.cpu k).pc = 275 ∨ (s.cpu k).pc = 310 ∨ (s.cpu k).pc = 388 ∨
        (s.cpu k).pc = 390) → (s.cpu k).l "l" ≠ l := by
      intro hp el
      have hh : GHeld s.g (s.cpu k) := by
        by_cases h275 : (s.cpu k).pc = 275
        · exact hG.gateR (by omega)
        · exact hG.gateS (by omega) (hG.hgP (by omega))
      have := hh.1
      rw [el, hg0] at this; omega
    rcases hx' with hp | hp | hp | hp | hp | hp
    · have hs := hself (by omega)
      revert hg'; step_simp hp prog_eq; intro hg'
      by_cases el : (s.cpu k).l "l" = l
      · simp [el, hg0, Store.set_def, hs]
      · exfalso; apply hg'
        by_cases h1 : s.g "gate" ((s.cpu k).l "l") = 0 <;>
          simp [h1, Store.set_def, Ne.symm el, hg0]
    · have hs := hself (by omega)
      revert hg'; step_simp hp prog_eq; intro hg'
      by_cases el : (s.cpu k).l "l" = l
      · simp [el, hg0, Store.set_def, hs]
      · exfalso; apply hg'
        by_cases h1 : s.g "gate" ((s.cpu k).l "l") = 0 <;>
          simp [h1, Store.set_def, Ne.symm el, hg0]
    all_goals
      exfalso
      have hne := hrel (by omega)
      apply hg'
      step_simp hp prog_eq; simp [Store.set_def, Ne.symm hne, hg0]

/-- Combined ranking measure for taking lock `l`:
- the lock held (`owner[l] = h + 1`): `holdRk S D s l h ≤ r`;
- the owner word clear and the gate naming `g`: `gRk s g ≤ r`;
- both clear: some `c` with `bcand s l c` has `GA_MAX + brk s c ≤ r`. -/
def AMeas (S D l : Nat) (s : Sys n) (r : Nat) : Prop :=
  (∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ holdRk S D s l h ≤ r) ∨
  (s.g "owner" l = 0 ∧ ∃ g : Fin n, s.g "gate" l = g.val + 1 ∧ gRk s (s.cpu g) ≤ r) ∨
  (s.g "owner" l = 0 ∧ s.g "gate" l = 0 ∧
    ∃ c : Fin n, bcand s l c ∧ GA_MAX + brk s (s.cpu c) ≤ r)

/-- Which CPU `m` is awaited on for lock `l` to be taken. -/
def AAw (_ _ l : Nat) (s : Sys n) (m : Fin n) : Prop :=
  (∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ holdAw s h m) ∨
  (s.g "owner" l = 0 ∧ ∃ g : Fin n, s.g "gate" l = g.val + 1 ∧ gAw s g m) ∨
  (s.g "owner" l = 0 ∧ s.g "gate" l = 0 ∧ ∃ c : Fin n, bcand s l c ∧
    (∀ c', bcand s l c' → brk s (s.cpu c) ≤ brk s (s.cpu c')) ∧ baw s c m)

/-- Every `Want s l` state has an awaited CPU (`AAw`). -/
theorem acq_awaited (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    (hW : Want s l) : ∃ m : Fin n, AAw S D l s m := by
  by_cases h0 : s.g "owner" l = 0
  · by_cases hg0 : s.g "gate" l = 0
    · obtain ⟨c, hc, hmin⟩ :=
        exists_min_fin (fun c => brk s (s.cpu c)) (phaseB_exists hn hr hW hg0)
      by_cases hbusy : (34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 48) ∨
          (272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392)
      · obtain ⟨m, hm⟩ := awaited_exists hn hr c
        exact ⟨m, Or.inr (Or.inr ⟨h0, hg0, c, hc, hmin, by unfold baw; simp [hbusy, LAw, hm]⟩)⟩
      · exact ⟨c, Or.inr (Or.inr ⟨h0, hg0, c, hc, hmin, by unfold baw; simp [hbusy]⟩)⟩
    · obtain ⟨g, hg⟩ := gate_real hn hr hg0
      obtain ⟨hgl, _⟩ : (s.cpu g).l "l" = l ∧ holdP (s.cpu g).pc := by
        rcases gate_back hn hr g l hg with ho | h
        · omega
        · exact h
      by_cases hs : slowG (s.cpu g).pc
      · obtain ⟨m, hm⟩ := awaited_exists hn hr g
        exact ⟨m, Or.inr (Or.inl ⟨h0, g, hg, by
          unfold gAw; simp only [eq_true hs, ↓reduceIte]; exact hm⟩)⟩
      · by_cases hlw : (246 ≤ (s.cpu g).pc ∧ (s.cpu g).pc ≤ 250) ∧ ¬ woken s.g (s.cpu g)
        · rcases hand_pend_reach hn hr g hlw.1 (by rw [hgl]; exact hg) with hw | ⟨r, hr'⟩
          · exact absurd (Or.inl (by rw [(inv_reach hr).ids g]; exact hw)) hlw.2
          · exact ⟨r, Or.inr (Or.inl ⟨h0, g, hg, by
              unfold gAw; simp only [eq_false hs, eq_true hlw, ↓reduceIte]; exact hr'⟩)⟩
        · exact ⟨g, Or.inr (Or.inl ⟨h0, g, hg, by
            unfold gAw; simp only [eq_false hs, eq_false hlw, ↓reduceIte]⟩)⟩
  · obtain ⟨h, hh⟩ := owner_real hr l h0
    by_cases h273 : 272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 400
    · obtain ⟨m, hm⟩ := awaited_exists hn hr h
      exact ⟨m, Or.inl ⟨h, hh, by unfold holdAw; simp [h273, LAw, hm]⟩⟩
    · exact ⟨h, Or.inl ⟨h, hh, by unfold holdAw; simp [h273]⟩⟩

theorem ranked_acquire (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D) (l : Nat) :
    Ranked prog (init n) (fun s => Want s l) (AAw S D l) (AMeas S D l) where
  pos := by
    intro s r hr hW hm
    rcases hm with ⟨h, hh, hle⟩ | ⟨h0, g, hg, hle⟩ | ⟨_, _, c, hc, hle⟩
    · have := (holdRk_bd hn hr S D hh hW.nest).1; omega
    · have hh : holdP (s.cpu g).pc := by
        rcases gate_back hn hr g l hg with ho | h
        · omega
        · exact h.2
      have := (gRk_bd hn hr g hh).1; omega
    · have := (brk_bd hn hr hc).1; omega
  step := by
    intro s r k v hr hW hm hW'
    rcases hm with ⟨h, hh, hle⟩ | ⟨h0, g, hg, hle⟩ | ⟨h0, hg0, c0, hc0, hle0⟩
    · -- the lock held
      rcases hold_step hn hr hS hD hW hh k v hW' with
        ⟨ho', h1, h2⟩ | ⟨ho0', hg', hpc', _⟩
      · refine ⟨holdRk S D (step prog s k v) l h, Or.inl ⟨h, ho', Nat.le_refl _⟩,
          Nat.le_trans h1 hle, fun haw => ?_⟩
        rcases haw with ⟨h1', hh1, haw1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · have eh : h1' = h := Fin.ext (by omega)
          subst eh; exact Nat.lt_of_lt_of_le (h2 haw1) hle
        · omega
        · omega
      · have hgt := (holdRk_bd hn hr S D hh hW.nest).1
        have e : gRk (step prog s k v) ((step prog s k v).cpu h) = GREL n + 4 := by
          simp [gRk, hpc']
        exact ⟨GREL n + 4, Or.inr (Or.inl ⟨ho0', h, hg', by omega⟩),
          by unfold PHASE_B_MAX at hgt; omega, fun _ => by unfold PHASE_B_MAX at hgt; omega⟩
    · -- the owner word clear, the gate naming `g`
      have h0' := owner_stays k v hW'.fresh h0
      rcases gate_step hn hr h0 hg k v hW'.fresh with
        ⟨hg', h1, h2⟩ | ⟨hg0', hlt⟩ | ⟨t, hgt, hle', hlt⟩
      · refine ⟨gRk (step prog s k v) ((step prog s k v).cpu g),
          Or.inr (Or.inl ⟨h0', g, hg', Nat.le_refl _⟩), Nat.le_trans h1 hle, fun haw => ?_⟩
        rcases haw with ⟨_, hh1, _⟩ | ⟨_, g1, hg1, haw1⟩ | ⟨_, hz, _⟩
        · omega
        · have eg : g1 = g := Fin.ext (by omega)
          subst eg; exact Nat.lt_of_lt_of_le (h2 haw1) hle
        · omega
      · obtain ⟨c', hc'⟩ := phaseB_exists hn (hr.next k v) hW' hg0'
        have hbd := (brk_bd hn (hr.next k v) hc').2
        exact ⟨GA_MAX + brk (step prog s k v) ((step prog s k v).cpu c'),
          Or.inr (Or.inr ⟨h0', hg0', c', hc', Nat.le_refl _⟩), by omega, fun _ => by omega⟩
      · exact ⟨gRk (step prog s k v) ((step prog s k v).cpu t),
          Or.inr (Or.inl ⟨h0', t, hgt, Nat.le_refl _⟩), by omega, fun _ => by omega⟩
    · -- both clear
      have h0' := owner_stays k v hW'.fresh h0
      by_cases hg0' : (step prog s k v).g "gate" l = 0
      · by_cases haw : AAw S D l s k
        · rcases haw with ⟨_, hh, _⟩ | ⟨_, g1, hg1, _⟩ | ⟨_, _, c1, hc1, hmin1, hbaw1⟩
          · omega
          · omega
          · obtain ⟨c', hc', _, hlt⟩ := bcand_step hn hr hW hg0 hc1 k v hg0'
            have h1 := hmin1 c0 hc0
            have h2 := hlt hbaw1
            exact ⟨GA_MAX + brk (step prog s k v) ((step prog s k v).cpu c'),
              Or.inr (Or.inr ⟨h0', hg0', c', hc', Nat.le_refl _⟩), by omega, fun _ => by omega⟩
        · obtain ⟨c', hc', h1, _⟩ := bcand_step hn hr hW hg0 hc0 k v hg0'
          exact ⟨GA_MAX + brk (step prog s k v) ((step prog s k v).cpu c'),
            Or.inr (Or.inr ⟨h0', hg0', c', hc', Nat.le_refl _⟩), by omega,
            fun ha => absurd ha haw⟩
      · obtain ⟨hgk, hpk⟩ := gate_from_free hr k v hg0 hg0'
        have hle' := (gRk_acq_le (step prog s k v) ((step prog s k v).cpu k) hpk).2
        have hpos := (brk_bd hn hr hc0).1
        exact ⟨gRk (step prog s k v) ((step prog s k v).cpu k),
          Or.inr (Or.inl ⟨h0', k, hgk, Nat.le_refl _⟩), by omega, fun _ => by omega⟩

/-- **Bounded lock-taking liveness (`Live`) for `gatelock.prog`.**
From any reachable state `s0` on `n ≤ MAX_CPUS` CPUs, while lock `l` is wanted
(`Want s l`), the CPUs awaited by `AAw S D l` take at most `ACQ_MAX n S D` steps
between them before `l` is taken: before a compare-and-swap of its owner
word, which only the thread its gate names runs. -/
theorem acquire_bounded_from :
    Concurrency.Adaptive.Spec.Live prog (Sound (n := n)) Want AAw (ACQ_MAX n) := by
  intro S D s0 s hS0 hS hD l σ c hr ha
  have hrInit : Reach prog (init n) s := reach_trans hS0.2 hr
  by_cases hW : Want s l
  · refine (ranked_acquire hS0.1 hS hD l).bound hrInit ?_ ha
    by_cases h0 : s.g "owner" l = 0
    · by_cases hg0 : s.g "gate" l = 0
      · obtain ⟨c0, hc0⟩ := phaseB_exists hS0.1 hrInit hW hg0
        have hbd := (brk_bd hS0.1 hrInit hc0).2
        exact Or.inr (Or.inr ⟨h0, hg0, c0, hc0, by unfold ACQ_MAX PHASE_B_MAX GREL; omega⟩)
      · obtain ⟨g, hg⟩ := gate_real hS0.1 hrInit hg0
        have hh : holdP (s.cpu g).pc := by
          rcases gate_back hS0.1 hrInit g l hg with ho | h
          · omega
          · exact h.2
        have hbd := (gRk_bd hS0.1 hrInit g hh).2
        exact Or.inr (Or.inl ⟨h0, g, hg, by unfold ACQ_MAX; omega⟩)
    · obtain ⟨h, hh⟩ := owner_real hrInit l h0
      exact Or.inl ⟨h, hh, (holdRk_bd hS0.1 hrInit S D hh hW.nest).2⟩
  · have := ha.zero_of_done hW; omega

/-! ## Section 9: Non-vacuity witness on 2 CPUs (`block_reached`, `asleep_want`) -/

/-- A 2-CPU trace reaching a state where CPU 1 holds lock 1 off-CPU (`pc = 413`,
`state[2] = RUNNABLE`) and CPU 0 has walked/lent priority `0` to CPU 1 and is
asleep on lock 1 (`pc = 247`, `state[1] = BLOCKED`, `on[1] = 1`). -/
def trAsleep : Trace 2 :=
  List.replicate 39 (⟨1, by omega⟩, 0) ++
  [(⟨1, by omega⟩, 2)] ++
  List.replicate 5 (⟨1, by omega⟩, 0) ++
  List.replicate 105 (⟨0, by omega⟩, 0)

def sAsleep : Sys 2 := runTrace prog (init 2) trAsleep

theorem sAsleep_reach : Reach prog (init 2) sAsleep :=
  Reach.runTrace .refl trAsleep

set_option maxRecDepth 200000 in
/-- **Non-vacuity**: CPU 0 reaches the sleep loop (`pc = 247`, `BLOCKED`, `on[1] = 1`)
while CPU 1 holds lock 1 off-CPU (`pc = 413`, `owner[1] = 2`, `gate[1] = 2`,
`inh[1] = 2`). -/
theorem block_reached :
    (sAsleep.cpu ⟨0, by omega⟩).pc = 247 ∧
    (sAsleep.cpu ⟨0, by omega⟩).l "l" = 1 ∧
    sAsleep.g "state" 1 = BLOCKED ∧
    sAsleep.g "on" 1 = 1 ∧
    (sAsleep.cpu ⟨1, by omega⟩).pc = 413 ∧
    sAsleep.g "owner" 1 = 2 ∧
    sAsleep.g "gate" 1 = 2 ∧
    sAsleep.g "state" 2 = RUNNABLE ∧
    sAsleep.g "inh" 1 = 2 := by
  decide +kernel

/-- The witness state `sAsleep` satisfies `Sound sAsleep ∧ Want sAsleep 1`. -/
theorem asleep_want : Sound sAsleep ∧ Want sAsleep 1 := by
  obtain ⟨hp0, hl0, _, _, hp1, ho1, _, _, _⟩ := block_reached
  refine ⟨⟨by decide, sAsleep_reach⟩, ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro c hp _
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega
  · intro c hown ⟨h8, h258, _⟩
    match c with
    | ⟨0, _⟩ => simp only [ho1] at hown; omega
    | ⟨1, _⟩ => simp only [hp1] at h258; omega
  · exact ⟨⟨0, by omega⟩, hl0, by omega⟩
  · rintro ⟨c, _, hp⟩
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega

/-- info: 'Concurrency.GateLock.cov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_reach
/-- info: 'Concurrency.GateLock.want_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms want_exit
/-- info: 'Concurrency.GateLock.acq_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acq_awaited
/-- info: 'Concurrency.GateLock.acquire_bounded_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_bounded_from
/-- info: 'Concurrency.GateLock.asleep_want' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asleep_want

end Concurrency.GateLock

