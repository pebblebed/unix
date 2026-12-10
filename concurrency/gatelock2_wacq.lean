-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_waive

/-!
# concurrency/gatelock2_wacq.lean

C2 of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `backs_acquire : BacksAcquire n`. Along any run in which a thread
  stays in one acquire of a lock (pc 15 to 254, its `l` that lock),
  the walk's waive (153, 372) of that thread's loan is executed at
  most once, by any CPU, the thread's own steps among the run's. The
  statement of gatelock2_ws.lean word for word, no hypothesis but
  that the state is reached; locks dying and records recycled are
  among the others' steps.

A new proof. Where C1 (gatelock2_waive.lean) holds the thread
still, this one lets it run: it goes round its acquire, blocks
again, is popped and woken, and the count is of the whole acquire.

## The argument

WHERE THE FIRST WAIVE CAN BE. A thread at the head of its acquire
(17, 18) or in its first pass (`lo` still 0, 19 to 65 and 253 to
258) has no loan that can be taken back: C1's `Clean` holds there
(`AInv`, `ainv_reach`). At 15 and 16 it is in neither candidate
window of gatelock2_cand.lean, so no record names it, no walk is
pinned that read it, no waive of it stands, and it is on no queue
(`clean_out`); its own steps from there to the block write no
record, take a gate only from none, and do not reach a pin
(`own_clean`); others' steps are C1's `clean_step`. So a waive in
the acquire finds the thread past its first pass: it has lost
(`lo` 1), or is a sleeper popped and not yet at its `lo := 1`
(246 to 252, `on` clear). A thread waives no loan of its own: a
waive's thread stands in a candidate window (C1's `waive_at`), and
the walk does not.

AFTER IT, NONE. `Post`: the thread has lost or is that popped
sleeper (`RP`); a record that names it at a lock whose gate is not
its own is the loan of a release that has it in hand short of the
hand of the gate (`Covered`); every such release will hand it the
gate (`Hands`: its `lost` word is set to 541, its `ro` from 542);
no waive of it in flight, no walk pinned that read it at a gate no
longer its own (C1's `Pending`, `Stale`). A waive of the thread by
another leaves `Post` (C1's `waive_clean`), and no step, the
thread's own included, ends it while the thread is in the acquire
(`post_step`). The steps that matter:

* A release that unlinks the thread (477) finds it linked, so `on`
  set, so it has lost; its `lost` word is its `lo` from the store
  (54) to the wake (`LInv`, `linv_reach`), and only it writes the
  word, at 54, where it has lost (`lost_step`).
* That release's loan (529) is covered by itself, and it holds the
  lock's chain to the hand (543), so no walk is pinned at that lock
  to waive it (`covered_pinned`); from the hand the gate is the
  thread's, and no step but its own release frees it (`gate_w`).
  The pop's test of `hg` (540) is dead (gatelock2_gate.lean's
  `hgK`), and the test of `ro` (542) goes to the hand (`pop_adv`).
* A walk that lends to the thread read it at a gate that is its
  own (`Stale` is false), so lends where no waive can follow.

`post_none`: from `Post`, no waive of the thread while it stays in
the acquire. So one at most.

## What is not said

Of one acquire: across two acquires nothing, and nothing of a
release. Of waives, the walk's (153, 372), as C1: a loan replaced
by a better one is not a loan taken back (gatelock2_ws.lean). That
a thread is lent to through at most NCLASS locks in the kernel's
many is C3's matter, not this one's.

## What was run, and when

BEFORE this proof, on a copy of concurrency/gatelock2_sim.py, at
every step: the `lost` word of a CPU from 55 to 251 is its `lo`;
a record that names a thread at a lock whose gate is not its own,
and a walk refused or waiving that names it, find the thread in
its acquire past its first pass (`lo` set, or 246 to 252). On
`sched=backsacq` and random runs biased to the waive on 4, 6 and
8 CPUs (about 6,000,000 steps, 14,000 such states judged), all
held, and C2 itself (`counts`) never above 1. They are in it now
(`c2inv`: A:; `c2invlit` takes the popped sleeper out and fails on
`sched=backsacq`). No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-! ## A thread's `lost` word is its `lo`, from the store to the wake -/

/-- From the store of `lost[self]` (54) to the wake's last pc (251),
the word is the thread's `lo`. -/
def LInv (s : Sys n) : Prop :=
  ∀ k : Fin n, 55 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 251 → s.g "lost" (k.val + 1) = (s.cpu k).l "lo"

set_option maxRecDepth 100000 in
private theorem tblLost : allPcs progL.1 598 (fun p => p == 5 || p == 54)
    (fun p ins => execOK ins && ins.keepsW "lost" &&
      (if rg 55 251 p then ins.def? != some "lo"
       else (ins.nextPcs p).all fun q => !rg 55 251 q)) = true := by
  decide +kernel

theorem linv_step (hr : Reach prog (init n) s) (hL : LInv s) (j : Fin n) (v : Nat) :
    LInv (step prog s j v) := by
  have hI := inv_reach hr
  have hN := pc_lt_598 hr j
  intro k h1 h2
  by_cases hkj : k = j
  · subst hkj
    by_cases h5 : (s.cpu k).pc = 5
    · exfalso; revert h1; step_simp h5 prog_eq; simp
    by_cases h54 : (s.cpu k).pc = 54
    · have hs := (hI.cpu k).selfId (by omega)
      rw [hI.ids k] at hs
      step_simp h54 prog_eq; simp [hs]
    · obtain ⟨ins, hi, ho⟩ := allPcs_get tblLost hN (by simp [h5, h54])
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true] at ho
      obtain ⟨⟨hok, hkw⟩, hf⟩ := ho
      rw [step_execOK hi hok] at h1 h2 ⊢
      simp only [upd_same] at h1 h2 ⊢
      rw [exec_keepsW hkw]
      by_cases hin : rg 55 251 (s.cpu k).pc = true
      · simp only [hin, ↓reduceIte] at hf
        have hlo := exec_frame s.g (s.cpu k) v ins "lo" (by simpa using hf)
        rw [hlo]
        simp [rg] at hin
        exact hL k hin.1 hin.2
      · simp only [hin, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hf
        have := hf _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
        simp [rg] at this
        omega
  · rw [step_other j k v hkj] at h1 h2 ⊢
    have hlost : (step prog s j v).g "lost" (k.val + 1) = s.g "lost" (k.val + 1) := by
      by_cases h5 : (s.cpu j).pc = 5
      · step_simp h5 prog_eq
      by_cases h54 : (s.cpu j).pc = 54
      · have hs := (hI.cpu j).selfId (by omega)
        rw [hI.ids j] at hs
        have hne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
        step_simp h54 prog_eq; simp [Store.set_def, hs, hne, Ne.symm hne]
      · obtain ⟨ins, hi, ho⟩ := allPcs_get tblLost hN (by simp [h5, h54])
        rw [← progL.2] at hi
        simp only [Bool.and_eq_true] at ho
        rw [step_execOK hi ho.1.1]
        exact congrFun (exec_keepsW ho.1.2 _ _ _) _
    rw [hlost]
    exact hL k h1 h2

theorem linv_reach (hr : Reach prog (init n) s) : LInv s := by
  induction hr with
  | refl => intro k h1; simp [init] at h1
  | next k v hr ih => exact linv_step hr ih k v

/-! ## The first pass of an acquire is clean

`Q`: a CPU at the acquire's head (17, 18), or in its first pass
(`lo` still 0) before the block (19 to 65) or at the owner word
(253 to 258). There no loan of the thread can be taken back. -/

def QP (c : Cpu) : Prop :=
  (17 ≤ c.pc ∧ c.pc ≤ 18) ∨
    (((19 ≤ c.pc ∧ c.pc ≤ 65) ∨ (253 ≤ c.pc ∧ c.pc ≤ 258)) ∧ c.l "lo" = 0)

/-- The first-pass invariant. -/
def AInv (s : Sys n) : Prop := ∀ w : Fin n, QP (s.cpu w) → Clean s w

/-- A thread outside both windows, asleep on nothing and popped by
nobody, has no loan that can be taken back. -/
theorem clean_out (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w : Fin n}
    (hw : (s.cpu w).pc = 15 ∨ (s.cpu w).pc = 16) : Clean s w := by
  have nwin : ¬ (relWin (s.cpu w) ∨ tranWin s.g (s.cpu w)) := by
    unfold relWin tranWin; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, h1, h2⟩
    have hc := lends_to_cand hn hr y (by rw [h1]; omega)
    rw [h1] at hc
    exact nwin (cand_w hc h2).2
  · rintro ⟨d, hd, hdi⟩
    exact nwin (waive_at hn hr hd hdi).2.1
  · rintro ⟨d, hdp, hdo, hdg⟩
    have hc := owner_pinned hn hr d hdp (by rw [hdo]; omega)
    rw [hdo] at hc
    exact nwin (cand_w hc hdg).2
  · left
    by_cases h0 : s.g "on" (w.val + 1) = 0
    · exact h0
    · have := (asleep_above hn hr w h0).1; omega
  · intro r hrp hpt
    obtain ⟨j, ej, hjp, -⟩ := popped hn hr r hrp
    have hjw : j = w := Fin.ext (by omega)
    subst hjw; omega

/-- The pcs from which the head and first pass step. -/
def qsrc (p : Nat) : Bool := rg 15 65 p || rg 253 258 p

set_option maxRecDepth 100000 in
private theorem tblQa : allPcs progL.1 598 (fun p => p == 5 || !qsrc p)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all (fun q => (rg 16 68 q || rg 253 259 q) && (decide (p ≤ 17) || decide (19 ≤ q))) &&
      (p == 17 || p == 33 || ins.def? != some "lo")) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem tblQb : allPcs progL.1 598 (fun p => p == 5 || p == 252 || qsrc p)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all (fun q => !(rg 17 65 q || rg 253 258 q))) = true := by
  decide +kernel

/-- A gate that is a thread's is left so by any step but a release's
free or hand of it. -/
theorem gate_stay (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {y t : Nat}
    (hk : (s.cpu k).pc ≠ 275 ∧ (s.cpu k).pc ≠ 465 ∧ (s.cpu k).pc ≠ 543 ∧ (s.cpu k).pc ≠ 545)
    (hg : s.g "gate" y = t) (ht : t ≠ 0) : (step prog s k v).g "gate" y = t := by
  rcases gate_write hr k v y with e | ⟨-, -, hz⟩ | ⟨hpc, -⟩
  · rw [e]; exact hg
  · omega
  · omega

/-- **The thread's own step at the head or in the first pass keeps
it clean**, where it lands at the head, the first pass or the owner
word. -/
theorem own_clean (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w : Fin n} (v : Nat)
    (hq : qsrc (s.cpu w).pc = true) (hC : Clean s w)
    (hq' : ((step prog s w v).cpu w).pc ≤ 65 ∨
      (253 ≤ ((step prog s w v).cpu w).pc ∧ ((step prog s w v).cpu w).pc ≤ 258)) :
    Clean (step prog s w v) w := by
  obtain ⟨nE, nP, nS, -, np2⟩ := hC
  have hN := pc_lt_598 hr w
  have hq0 : 15 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 65 ∨ 253 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 258 := by
    simp [qsrc, rg] at hq; omega
  have hg : ∀ y, s.g "gate" y = w.val + 1 → (step prog s w v).g "gate" y = w.val + 1 :=
    fun y h => gate_stay hr w v (by omega) h (by omega)
  have hinh : ∀ y, (step prog s w v).g "inh" y = w.val + 1 → s.g "inh" y = w.val + 1 := by
    intro y h
    rcases inh_step hn hr w v y with e | ⟨-, -, hz⟩ | ⟨hpc, -⟩
    · rw [← e]; exact h
    · rw [hz] at h; omega
    · omega
  -- where the thread lands
  have hw' : ¬ pinP ((step prog s w v).cpu w).pc ∧ ((step prog s w v).cpu w).pc ≠ 153 ∧
      ((step prog s w v).cpu w).pc ≠ 372 := by
    unfold pinP; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, h1, h2⟩
    exact nE ⟨y, hinh y h1, fun e => h2 (hg y e)⟩
  · rintro ⟨d, hd, hdi⟩
    by_cases hdw : d = w
    · subst hdw; omega
    · rw [step_other w d v hdw] at hd hdi
      exact nP ⟨d, hd, hdi⟩
  · rintro ⟨d, hdp, hdo, hdg⟩
    by_cases hdw : d = w
    · subst hdw; exact hw'.1 hdp
    · rw [step_other w d v hdw] at hdp hdo hdg
      exact nS ⟨d, hdp, hdo, fun e => hdg (hg _ e)⟩
  · by_cases h0 : (step prog s w v).g "on" (w.val + 1) = 0
    · exact Or.inl h0
    · right
      have := (asleep_above hn (hr.next w v) w h0).1
      omega
  · intro r hrp hpt
    by_cases hrw : r = w
    · subst hrw; unfold popP at hrp; omega
    · rw [step_other w r v hrw] at hrp hpt
      exact np2 r hrp hpt

theorem ainv_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (hA : AInv s) (k : Fin n)
    (v : Nat) : AInv (step prog s k v) := by
  intro w hQ
  by_cases hkw : k = w
  · subst hkw
    have hN := pc_lt_598 hr k
    -- the thread's own step: it came from the head or the first pass
    by_cases h5 : (s.cpu k).pc = 5
    · exfalso; revert hQ; step_simp h5 prog_eq; simp [QP]
    by_cases h252 : (s.cpu k).pc = 252
    · exfalso; revert hQ; step_simp h252 prog_eq; simp [QP]
    by_cases hq : qsrc (s.cpu k).pc = true
    · obtain ⟨ins, hi, ho⟩ := allPcs_get tblQa hN (by simp [h5, hq])
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨⟨hok, hnx⟩, hlo⟩ := ho
      have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
        rw [step_execOK hi hok]; simp only [upd_same]
      have hpc := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      rw [← hcpu] at hpc
      simp only [rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpc
      -- it was clean before
      have hC : Clean s k := by
        by_cases h1516 : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16
        · exact clean_out hn hr h1516
        · apply hA k
          by_cases h1718 : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18
          · exact Or.inl (by omega)
          by_cases h33 : (s.cpu k).pc = 33
          · exfalso; revert hQ; step_simp h33 prog_eq; simp [QP]
          · have hl : ((step prog s k v).cpu k).l "lo" = (s.cpu k).l "lo" := by
              rw [hcpu]; exact exec_frame s.g (s.cpu k) v ins "lo" (by
                simp only [Bool.or_eq_true, beq_iff_eq, h33, false_or, bne_iff_ne,
                  show (s.cpu k).pc ≠ 17 by omega] at hlo
                exact hlo)
            simp [qsrc, rg] at hq
            unfold QP at hQ ⊢
            rw [hl] at hQ
            omega
      exact own_clean hn hr v hq hC (by unfold QP at hQ; omega)
    · exfalso
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblQb hN (by simp [h5, h252, hq])
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, List.all_eq_true] at ho
      have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
        rw [step_execOK hi ho.1]; simp only [upd_same]
      have hpc := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      rw [← hcpu] at hpc
      simp [rg] at hpc
      unfold QP at hQ; omega
  · rw [step_other k w v (Ne.symm hkw)] at hQ
    exact clean_step hn hr hkw v (hA w hQ)

theorem ainv_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : AInv s := by
  induction hr with
  | refl => intro w hQ; simp [QP, init] at hQ
  | next k v hr ih => exact ainv_step hn hr ih k v

/-! ## After a waive in the acquire, no second

`Post`: the thread has lost, or is a sleeper popped (its `on` word
clear) not yet past its `lo := 1` (252); a record that names it at a
lock whose gate is not its own is the pop's loan of a release that
will hand it that gate (`Covered`); and every release that has it in
hand short of the hand will hand it (`Hands`). With no waive of it
in flight and no walk pinned that read it at a gate no longer its own
(C1's `Pending`, `Stale`). -/

def RP (s : Sys n) (w : Fin n) : Prop :=
  19 ≤ (s.cpu w).pc ∧ ((s.cpu w).l "lo" ≠ 0 ∨
    (246 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 252 ∧ s.g "on" (w.val + 1) = 0))

def Covered (s : Sys n) (w : Fin n) : Prop :=
  ∀ y, s.g "inh" y = w.val + 1 → s.g "gate" y ≠ w.val + 1 →
    ∃ r : Fin n, popP (s.cpu r).pc ∧ pT (s.cpu r) = w.val + 1 ∧ (s.cpu r).pc ≤ 543

def Hands (s : Sys n) (w : Fin n) : Prop :=
  ∀ r : Fin n, popP (s.cpu r).pc → pT (s.cpu r) = w.val + 1 → (s.cpu r).pc ≤ 543 →
    ((s.cpu r).pc ≤ 541 → s.g "lost" (w.val + 1) ≠ 0) ∧
    (542 ≤ (s.cpu r).pc → (s.cpu r).l "ro" ≠ 0)

def Post (s : Sys n) (w : Fin n) : Prop :=
  RP s w ∧ Covered s w ∧ ¬ Pending s w ∧ ¬ Stale s w ∧ Hands s w

theorem walk_lends (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hpc : (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384) :
    pinP (s.cpu k).pc ∧ (s.cpu k).l "ts" = (s.cpu k).l "x" ∧ (s.cpu k).l "t" = (s.cpu k).l "o" :=
  ⟨by unfold pinP; omega, ((finv_reach hn hr).cpu k).tsX (by omega),
    ((cinv_reach hn hr).cpu k).tO (by omega)⟩

/-- The release that has `w` in hand where a record names `w` at a
lock whose gate is not its own: of that lock. -/
theorem pop_lock (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w r : Fin n} {y : Nat}
    (h1 : s.g "inh" y = w.val + 1) (h2 : s.g "gate" y ≠ w.val + 1)
    (hrp : popP (s.cpu r).pc) (hpt : pT (s.cpu r) = w.val + 1) : (s.cpu r).l "l" = y := by
  have hc := lends_to_cand hn hr y (by rw [h1]; omega)
  rw [h1] at hc
  obtain ⟨e, -⟩ := cand_w hc h2
  obtain ⟨j, ej, -, hjl, -⟩ := popped hn hr r hrp
  have hjw : j = w := Fin.ext (by omega)
  subst hjw
  rw [← hjl, e]

/-- A walk pinned at a lock whose record names `w`, the gate not
`w`'s, is not there while that record is covered. -/
theorem covered_pinned (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w d : Fin n}
    (hC : Covered s w) (hd : pinP (s.cpu d).pc)
    (h1 : s.g "inh" ((s.cpu d).l "x") = w.val + 1) (h2 : s.g "gate" ((s.cpu d).l "x") ≠ w.val + 1) :
    False := by
  obtain ⟨r, hrp, hpt, -⟩ := hC _ h1 h2
  have hl := pop_lock hn hr h1 h2 hrp hpt
  have hrh := relHolds (inv_reach hr) (c := r) (by unfold relP popP at *; omega)
  have hdh := pin_holds (inv_reach hr) (claim_reach hn hr) hd
  rw [hl] at hrh
  have := chain_exclusive hr r d _ hrh hdh
  subst this
  unfold pinP at hd; unfold popP at hrp; omega

/-- While `w` is in its acquire, a gate that is `w`'s stays so. -/
theorem gate_w (hr : Reach prog (init n) s) {w : Fin n} (hw : (s.cpu w).pc ≤ 254) (k : Fin n)
    (v : Nat) {y : Nat} (hg : s.g "gate" y = w.val + 1) : (step prog s k v).g "gate" y = w.val + 1 := by
  by_cases hkw : k = w
  · subst hkw; exact gate_stay hr k v (by omega) hg (by omega)
  · exact gate_keep hr hkw v hg

set_option maxRecDepth 100000 in
private theorem tblLostW : allPcs progL.1 598 (fun p => p == 5 || p == 54)
    (fun _ ins => execOK ins && ins.keepsW "lost") = true := by
  decide +kernel

-- Only the thread itself writes its `lost` word, at 54.
theorem lost_step (hr : Reach prog (init n) s) (k : Fin n) (v τ : Nat)
    (h : ¬ ((s.cpu k).pc = 54 ∧ (s.cpu k).l "self" = τ)) :
    (step prog s k v).g "lost" τ = s.g "lost" τ := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · step_simp h5 prog_eq
  by_cases h54 : (s.cpu k).pc = 54
  · have hne : (s.cpu k).l "self" ≠ τ := fun e => h ⟨h54, e⟩
    step_simp h54 prog_eq; simp [Store.set_def, Ne.symm hne]
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblLostW hN (by simp [h5, h54])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) _

-- In the acquire after the head, the thread stays past it; `lo` is
-- written only by its two stores of 1; a popped sleeper stays in its
-- wake to 252.
set_option maxRecDepth 100000 in
private theorem tblW : allPcs progL.1 598 (fun p => p == 5 || !rg 19 254 p)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all (fun q => decide (19 ≤ q) && (!rg 246 251 p || rg 246 252 q)) &&
      (p == 33 || p == 252 || ins.def? != some "lo")) = true := by
  decide +kernel

-- In the pop, short of the hand: where the release goes.
set_option maxRecDepth 100000 in
private theorem tblPop : allPcs progL.1 598
    (fun p => p == 5 || !rg 478 547 p || p == 540 || p == 541 || p == 542)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all (fun q =>
        (!decide (q ≤ 541) || decide (p ≤ 541)) && (!decide (q ≤ 543) || decide (p ≤ 541)) &&
        (!decide (p ≤ 541) || rg 478 541 q)) &&
      ins.def? != some "ro") = true := by
  decide +kernel

theorem rp_step (hr : Reach prog (init n) s) {w : Fin n}
    (hw : (s.cpu w).pc ≤ 254) (hR : RP s w) (k : Fin n) (v : Nat) : RP (step prog s k v) w := by
  have hI := inv_reach hr
  have hon : ¬ ((s.cpu k).pc = 56 ∧ (s.cpu k).l "self" = w.val + 1) →
      s.g "on" (w.val + 1) = 0 → (step prog s k v).g "on" (w.val + 1) = 0 := by
    intro h56 h0
    by_cases h484 : (s.cpu k).pc = 484 ∧ (s.cpu k).l "t" = w.val + 1
    · have h4 := h484.1
      step_simp h4 prog_eq; simp [Store.set_def, h484.2]
    · rw [on_step hr k v _ h56 h484, h0]
  by_cases hkw : k = w
  · subst hkw
    obtain ⟨h19, hlo⟩ := hR
    have hN := pc_lt_598 hr k
    by_cases h5 : (s.cpu k).pc = 5
    · omega
    by_cases h252 : (s.cpu k).pc = 252
    · refine ⟨?_, Or.inl ?_⟩ <;> (step_simp h252 prog_eq; simp)
    by_cases h33 : (s.cpu k).pc = 33
    · refine ⟨?_, Or.inl ?_⟩ <;> (step_simp h33 prog_eq; simp)
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblW hN (by simp [h5, rg]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hok, hnx⟩, hl⟩ := ho
    have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
      rw [step_execOK hi hok]; simp only [upd_same]
    have hpc := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    rw [← hcpu] at hpc
    simp only [rg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hpc
    have hlo' : ((step prog s k v).cpu k).l "lo" = (s.cpu k).l "lo" := by
      rw [hcpu]; exact exec_frame s.g (s.cpu k) v ins "lo" (by
        simp only [Bool.or_eq_true, beq_iff_eq, h33, h252, false_or, bne_iff_ne] at hl
        exact hl)
    refine ⟨hpc.1, ?_⟩
    rw [hlo']
    rcases hlo with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, hon (fun h => by omega) h3⟩ <;> omega
  · unfold RP; rw [step_other k w v (Ne.symm hkw)]
    obtain ⟨h19, hlo⟩ := hR
    refine ⟨h19, ?_⟩
    rcases hlo with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, hon (fun ⟨h56, hs⟩ => ?_) h3⟩
      have := (hI.cpu k).selfId (by omega)
      rw [hI.ids k, hs] at this
      exact hkw (Fin.ext (by omega))

/-- A release in the pop short of the hand, after its step: where it
goes, and its `ro` kept but at the read of 541. -/
theorem pop_adv (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : popP (s.cpu k).pc) (hro : (s.cpu k).pc = 542 → (s.cpu k).l "ro" ≠ 0) :
    (((step prog s k v).cpu k).pc ≤ 541 → (s.cpu k).pc ≤ 541) ∧
    (((step prog s k v).cpu k).pc ≤ 543 → (s.cpu k).pc ≤ 542) ∧
    ((s.cpu k).pc ≤ 540 → popP ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 541) ∧
    ((s.cpu k).pc = 541 → ((step prog s k v).cpu k).pc = 542) ∧
    ((s.cpu k).pc = 542 → ((step prog s k v).cpu k).pc = 543) ∧
    ((s.cpu k).pc ≠ 541 → ((step prog s k v).cpu k).l "ro" = (s.cpu k).l "ro") := by
  have hN := pc_lt_598 hr k
  have hgk := ((ginv_reach hr).cpu k).hgK (by unfold popP at hp; omega)
  by_cases h540 : (s.cpu k).pc = 540
  · have h1 : ((step prog s k v).cpu k).pc = 541 := by step_simp h540 prog_eq; simp [hgk]
    have h2 : ((step prog s k v).cpu k).l "ro" = (s.cpu k).l "ro" := by
      step_simp h540 prog_eq; simp [hgk]
    refine ⟨fun _ => by omega, fun _ => by omega, fun _ => ⟨by unfold popP; omega, by omega⟩,
      fun h => by omega, fun h => by omega, fun _ => h2⟩
  by_cases h541 : (s.cpu k).pc = 541
  · have h1 : ((step prog s k v).cpu k).pc = 542 := by step_simp h541 prog_eq; simp
    exact ⟨fun _ => by omega, fun _ => by omega, fun h => by omega, fun _ => h1, fun h => by omega,
      fun h => absurd h541 h⟩
  by_cases h542 : (s.cpu k).pc = 542
  · have hr0 := hro h542
    have h1 : ((step prog s k v).cpu k).pc = 543 := by step_simp h542 prog_eq; simp [hr0]
    have h2 : ((step prog s k v).cpu k).l "ro" = (s.cpu k).l "ro" := by
      step_simp h542 prog_eq; simp [hr0]
    exact ⟨fun _ => by omega, fun _ => by omega, fun h => by omega, fun h => by omega,
      fun _ => h1, fun _ => h2⟩
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblPop hN (by simp [rg, h540, h541, h542]; unfold popP at hp; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hok, hnx⟩, hro'⟩ := ho
    have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
      rw [step_execOK hi hok]; simp only [upd_same]
    have hpc := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    rw [← hcpu] at hpc
    simp only [rg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hpc
    have hl : ((step prog s k v).cpu k).l "ro" = (s.cpu k).l "ro" := by
      rw [hcpu]; exact exec_frame s.g (s.cpu k) v ins "ro" (by simpa using hro')
    unfold popP at hp ⊢
    refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun _ => hl⟩

theorem post_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w : Fin n}
    (hw : (s.cpu w).pc ≤ 254) (hP : Post s w) (k : Fin n) (v : Nat) :
    Post (step prog s k v) w := by
  obtain ⟨hR, hC, nP, nS, hH⟩ := hP
  have hI := inv_reach hr
  have hL := linv_reach hr
  have hr' := hr.next k v
  have hgw : ∀ {y}, s.g "gate" y = w.val + 1 → (step prog s k v).g "gate" y = w.val + 1 :=
    fun h => gate_w hr hw k v h
  have hgw' : ∀ {y}, (step prog s k v).g "gate" y ≠ w.val + 1 → s.g "gate" y ≠ w.val + 1 :=
    fun h e => h (hgw e)
  -- the `lost` word of `w` is written only by `w`, at 54, where it has lost
  have hlost : s.g "lost" (w.val + 1) ≠ 0 → (step prog s k v).g "lost" (w.val + 1) ≠ 0 := by
    intro h0
    by_cases h54 : (s.cpu k).pc = 54 ∧ (s.cpu k).l "self" = w.val + 1
    · have hkw : k = w := by
        have := (hI.cpu k).selfId (by omega)
        rw [hI.ids k, h54.2] at this
        exact Fin.ext (by omega)
      subst hkw
      have hlo : (s.cpu k).l "lo" ≠ 0 := by
        rcases hR.2 with h | ⟨h1, -⟩
        · exact h
        · omega
      have h4 := h54.1
      step_simp h4 prog_eq; simp [h54.2, hlo]
    · rw [lost_step hr k v _ h54]; exact h0
  refine ⟨rp_step hr hw hR k v, ?_, ?_, ?_, ?_⟩
  -- Covered
  · intro y h1 h2
    rcases inh_step hn hr k v y with e | ⟨-, -, hz⟩ | ⟨hpc, hts, hv⟩
    · rw [e] at h1
      have h2' := hgw' h2
      obtain ⟨r, hrp, hpt, hr543⟩ := hC y h1 h2'
      by_cases hrk : r = k
      · subst hrk
        have hl := pop_lock hn hr h1 h2' hrp hpt
        by_cases h543 : (s.cpu r).pc = 543
        · exfalso
          have ht : (s.cpu r).l "t" = w.val + 1 := by
            have : pT (s.cpu r) = (s.cpu r).l "t" := by simp [pT, h543]
            rw [← this, hpt]
          apply h2; rw [← hl]; step_simp h543 prog_eq; simp [ht]
        · have hro : (s.cpu r).pc = 542 → (s.cpu r).l "ro" ≠ 0 :=
            fun h => (hH r hrp hpt hr543).2 (by omega)
          obtain ⟨-, -, c3, c4, c5, -⟩ := pop_adv hr r v hrp hro
          have hpost : popP ((step prog s r v).cpu r).pc ∧ ((step prog s r v).cpu r).pc ≤ 543 := by
            by_cases h540 : (s.cpu r).pc ≤ 540
            · exact ⟨(c3 h540).1, by have := (c3 h540).2; omega⟩
            · by_cases h541 : (s.cpu r).pc = 541
              · rw [c4 h541]; unfold popP; omega
              · rw [c5 (by omega)]; unfold popP; omega
          refine ⟨r, hpost.1, ?_, hpost.2⟩
          rcases pop_own hn hr r v hpost.1 with ⟨-, e⟩ | ⟨h477, -⟩
          · rw [e]; exact hpt
          · unfold popP at hrp; omega
      · exact ⟨r, by rw [step_other k r v hrk]; exact ⟨hrp, hpt, hr543⟩⟩
    · rw [hz] at h1; omega
    · rw [hv] at h1
      by_cases h529 : (s.cpu k).pc = 529
      · refine ⟨k, ?_, ?_, ?_⟩
        · unfold popP; step_simp h529 prog_eq; simp
        · have : pT ((step prog s k v).cpu k) = ((step prog s k v).cpu k).l "t" := by
            step_simp h529 prog_eq; simp [pT]
          rw [this]; step_simp h529 prog_eq; simpa using h1
        · step_simp h529 prog_eq; simp
      · exfalso
        obtain ⟨hpin, hts', hto⟩ := walk_lends hn hr k (by omega)
        have hg : s.g "gate" ((s.cpu k).l "x") = w.val + 1 :=
          Classical.byContradiction fun hg => nS ⟨k, hpin, by rw [← hto]; exact h1, hg⟩
        rw [← hts', hts] at hg
        exact h2 (hgw hg)
  -- no waive in flight
  · rintro ⟨d, hd, hdi⟩
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨-, -, hcase⟩ := wv_own hr d v (by unfold wvW; omega)
      rcases hcase with ⟨-, h1, h2⟩ | ⟨hpc, ei⟩
      · omega
      · rw [ei] at hdi
        have hF := finv_reach hn hr
        have hV := lcov_reach hn hr
        have e1 : (s.cpu d).l "i" = s.g "inh" ((s.cpu d).l "x") := by
          rw [(hV.cpu d).iRd (by omega), (hF.cpu d).tsX (by omega)]
        have hrf : rfW (s.cpu d) := by unfold rfW; omega
        obtain ⟨a1, a2⟩ := (xinv_reach hn hr).rf d hrf
        have hg := (winv_reach hn hr).pg d (rfW_pin hrf) ((hV.cpu d).oPos (by omega)) a1 a2
        rw [← e1, hdi] at a2
        exact covered_pinned hn hr hC (rfW_pin hrf) (by rw [← e1]; exact hdi)
          (by rw [hg]; exact fun e => a2 e.symm)
    · rw [step_other k d v hdk] at hd hdi
      exact nP ⟨d, hd, hdi⟩
  -- no stale walk
  · rintro ⟨d, hdp, hdo, hdg⟩
    by_cases hdk : d = k
    · subst hdk
      rcases pin_step hr d v hdp with ⟨hp0, ex, eo⟩ | ⟨-, ex, eo⟩ | ⟨hp4, ex, eo⟩
      · rw [ex] at hdg; rw [eo] at hdo
        exact nS ⟨d, hp0, hdo, hgw' hdg⟩
      · rw [ex] at hdg; rw [eo] at hdo
        exact hdg (hgw hdo)
      · rw [ex] at hdg; rw [eo] at hdo
        exact covered_pinned hn hr hC (by unfold pinP; omega) hdo (hgw' hdg)
    · rw [step_other k d v hdk] at hdp hdo hdg
      exact nS ⟨d, hdp, hdo, hgw' hdg⟩
  -- Hands
  · intro r hrp hpt hr543
    by_cases hrk : r = k
    · subst hrk
      rcases pop_own hn hr r v hrp with ⟨hp0, e⟩ | ⟨h477, h478, et⟩
      · rw [e] at hpt
        by_cases h543 : (s.cpu r).pc = 543
        · exfalso
          have : ((step prog s r v).cpu r).pc = 544 := by step_simp h543 prog_eq; simp
          omega
        have hro : (s.cpu r).pc = 542 → (s.cpu r).l "ro" ≠ 0 := fun h => by
          by_cases h5 : (s.cpu r).pc ≤ 543
          · exact (hH r hp0 hpt h5).2 (by omega)
          · omega
        obtain ⟨a1, a2, a3, -, -, a6⟩ := pop_adv hr r v hp0 hro
        have hpre : (s.cpu r).pc ≤ 543 := by have := a2 hr543; omega
        obtain ⟨b1, b2⟩ := hH r hp0 hpt hpre
        refine ⟨fun h => hlost (b1 (a1 h)), fun h => ?_⟩
        by_cases h541 : (s.cpu r).pc = 541
        · have ht : (s.cpu r).l "t" = w.val + 1 := by
            have : pT (s.cpu r) = (s.cpu r).l "t" := by simp [pT, h541]
            rw [← this, hpt]
          have := b1 (by omega)
          step_simp h541 prog_eq; simpa [ht] using this
        · have h542 : 542 ≤ (s.cpu r).pc := by
            by_cases h540 : (s.cpu r).pc ≤ 540
            · have := (a3 h540).2; omega
            · omega
          rw [a6 h541]; exact b2 h542
      · -- a new pop: the thread was linked, so it had lost
        have hpt' : ((step prog s r v).cpu r).l "t" = w.val + 1 := by
          rw [← hpt]; simp [pT, h478]
        obtain ⟨j, ej, hjp, hjl, -⟩ := popped hn hr' r hrp
        have hjw : j = w := Fin.ext (by have := ej.trans hpt; omega)
        subst hjw
        have hrj : r ≠ j := fun e => by subst e; omega
        rw [step_other r j v (Ne.symm hrj)] at hjp hjl
        have hon' := pop_on hn hr' r (by omega)
        rw [hpt', ← hjl] at hon'
        rw [on_step hr r v _ (fun ⟨h56, _⟩ => by omega) (fun ⟨h484, _⟩ => by omega)] at hon'
        have hl1 := ((hI.cpu j).lRange (by omega)).1
        have hlo : (s.cpu j).l "lo" ≠ 0 := by
          rcases hR.2 with h | ⟨-, -, h0⟩
          · exact h
          · omega
        have hlj := hL j (by omega) (by omega)
        refine ⟨fun _ => hlost (by rw [hlj]; exact hlo), fun h => by omega⟩
    · rw [step_other k r v hrk] at hrp hpt hr543 ⊢
      obtain ⟨b1, b2⟩ := hH r hrp hpt hr543
      exact ⟨fun h => hlost (b1 h), b2⟩

theorem post_none {w : Fin n} {l : Nat} : ∀ {σ : Trace n} {s : Sys n} {c : Nat},
    n ≤ MAX_CPUS → Reach prog (init n) s → Post s w →
    Awaited prog (fun s => wants (s.cpu w) l) (takesBack (w.val + 1)) s σ c → c = 0 := by
  intro σ s c hn hr hP ha
  induction ha with
  | nil => rfl
  | @hit s k v σ c _ hA _ ih =>
    exfalso
    exact hP.2.2.1 ⟨k, waive_pc hA.1, hA.2⟩
  | @miss s k v σ c hW _ _ ih =>
    exact ih (hr.next k v) (post_step hn hr hW.2.2 hP k v)

/-- **C2. At most one loan is taken back from a thread in one acquire
of a lock**, whatever steps the thread takes in it (`BacksAcquire` of
concurrency/gatelock2_ws.lean, word for word). -/
theorem backs_acquire (n : Nat) : BacksAcquire n := by
  intro hn8 s hr w l σ c ha
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  induction ha with
  | nil => omega
  | @hit s k v σ c hW hA hrest ih =>
    obtain ⟨-, h15, h254⟩ := hW
    have hp := waive_pc hA.1
    obtain ⟨-, hwin, -, -⟩ := waive_at hn hr hp hA.2
    have hkw : k ≠ w := fun e => by
      subst e; unfold relWin tranWin at hwin; omega
    -- not in the first pass: there no waive of it stands
    have hQ : ¬ QP (s.cpu w) := fun hq =>
      (ainv_reach hn hr w hq).2.1 ⟨k, hp, hA.2⟩
    have hR : RP s w := by
      unfold relWin at hwin
      unfold tranWin at hwin
      unfold QP at hQ
      refine ⟨by omega, ?_⟩
      by_cases hlo : (s.cpu w).l "lo" = 0
      · right
        have hon : s.g "on" (w.val + 1) = 0 := by
          by_cases h0 : s.g "on" (w.val + 1) = 0
          · exact h0
          · have := (asleep_above hn hr w h0).1
            rw [(inv_reach hr).ids w] at hwin
            omega
        exact ⟨by omega, by omega, hon⟩
      · exact Or.inl hlo
    have hC := waive_clean hn hr hkw v hp hA.2
    have hP : Post (step prog s k v) w := by
      refine ⟨?_, fun y h1 h2 => (hC.1 ⟨y, h1, h2⟩).elim, hC.2.1, hC.2.2.1,
        fun r hrp hpt _ => (hC.2.2.2.2 r hrp hpt).elim⟩
      obtain ⟨h19, hlo⟩ := hR
      unfold RP; rw [step_other k w v (Ne.symm hkw)]
      refine ⟨h19, ?_⟩
      rcases hlo with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, ?_⟩
        rw [on_step hr k v _ (fun ⟨h56, _⟩ => by omega) (fun ⟨h484, _⟩ => by omega)]
        exact h3
    have := post_none hn (hr.next k v) hP hrest
    omega
  | @miss s k v σ c _ _ _ ih =>
    exact ih (hr.next k v)

/-- info: 'Concurrency.GateLock2.backs_acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms backs_acquire

end Concurrency.GateLock2
