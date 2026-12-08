-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_progress
import concurrency.gatelock2_handed
import concurrency.gatelock2_wake

/-!
# concurrency/gatelock2_passed.lean

Toward W4 of concurrency/gatelock2_ws.lean (`WaiterPassed`: while a
waiter that has lost waits, others take the lock at most R + A + 2
times), for concurrency/gatelock2.lean's 598 instructions (Linear
PEB-1144). W4 ITSELF IS NOT PROVED HERE YET. What is:

* `level_step`: what ANY step does to ANY list. The list at index
  `i` after a step of CPU `k` is `lstep s k i`: a block's link (91,
  93) appends its thread at level `p` of its turnstile `tq`; a
  walk's link (234, 236; 453, 455 in the losing release's walk)
  appends the thread `o` it moves; the wake's head store (477) takes
  `t` out of level `q`; a walk's unlink (223, 225; 442, 444) takes
  `o` out; no other instruction changes a list. From the
  turnstile's own list lemma (concurrency/turnstile2_fifo.lean,
  `fifo_step`) through the view. concurrency/gatelock2_fifo.lean's
  `place_step` says what a step does to the place of a thread that
  IS on a list; this is needed where the waiter is on none (a walk
  has unlinked it and not yet linked it again).
* `moveUp_reach` (`MoveUp`): a walk moves a sleeper only to a BETTER
  level. The listing tests `p < q` (210; 429) with `q` just read
  from the sleeper's level word, under the chain of the lock it
  sleeps on; `tpri_other` is that nobody else writes that word
  meanwhile. Run at every step before it was proved
  (concurrency/gatelock2_sim.py, `moveup`: MU:; `moveuplit`, the
  same asked where the test was lost, fails).

Read against the listing and not run: the pcs of `lstep`.
No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n}

/-! ## What a step does to a list -/

/-- A list after a step, at the turnstile's own listing. -/
theorem t2_level_step {m : Nat} {t : Sys m} (hm : m ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init m) t) (a : Fin m) (v i : Nat) :
    level (step Concurrency.Turnstile2.prog t a v) i =
      Concurrency.Turnstile2.fifoAfter t a (level t) i := by
  have hT := Concurrency.Turnstile2.inv_reach hm hr
  have hT' := Concurrency.Turnstile2.inv_reach hm (hr.next a v)
  obtain ⟨W, hL, hC⟩ := hT.lists
  obtain ⟨W', hL', -⟩ := hT'.lists
  have e : level t = W := funext hL.level_eq
  rw [hL'.level_eq, Concurrency.Turnstile2.fifo_step hT hL hC a v hL' i, e]

/-- The list at index `i` after a step of CPU `k`: a block's link (91,
93) appends its thread at the level `p` of its turnstile `tq`, a
walk's link the thread `o` it moves; the wake's head store (477) takes
`t` out of level `q`, a walk's unlink takes `o`; no other instruction
changes a list. -/
noncomputable def lstep (s : Sys n) (k : Fin n) (i : Nat) : List Nat :=
  if (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i ∧
      ((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) then level s i ++ [(s.cpu k).l "self"]
  else if (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i ∧
      linkM (s.cpu k).pc then level s i ++ [(s.cpu k).l "o"]
  else if (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "q" = i ∧
      (s.cpu k).pc = 477 then (level s i).erase ((s.cpu k).l "t")
  else if (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "q" = i ∧
      unlinkM (s.cpu k).pc then (level s i).erase ((s.cpu k).l "o")
  else level s i

theorem lstep_same (k : Fin n) (i : Nat)
    (h : ¬ ((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 477 ∨ linkM (s.cpu k).pc ∨
      unlinkM (s.cpu k).pc)) : lstep s k i = level s i := by
  unfold lstep
  (repeat' split) <;> first | rfl | omega

theorem level_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v i : Nat) :
    level (step prog s k v) i = lstep s k i := by
  obtain ⟨s2, hR, hT, hr2⟩ := view_inv hn hr
  have eW : (level s2 : Nat → List Nat) = level s := funext fun j => level_congr hR.head hR.tnext j
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega),
      lstep_same k i (by unfold linkM unlinkM; omega)]
  have hN : (s.cpu k).pc < 598 := by omega
  have hC := hR.cpu k
  cases ha : aPcs.contains (s.cpu k).pc with
  | true =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by simp only [ha]; rfl)
    rw [← progL.2] at hi
    have hpl : ins.plain = true := by
      simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
    have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v) :=
      hR.matchA hi hpl ho
    obtain ⟨f63, f30, f32, f117, f119, f106, f108, g234, g236, g223, g225, g453, g455, g442,
      g444⟩ := aPcs_phi _ hN ha
    rw [← level_congr hR'.head hR'.tnext i, t2_level_step (agents_le hn) hr2 (aI k) v i, eW]
    unfold Concurrency.Turnstile2.fifoAfter lstep Concurrency.Turnstile2.iP
      Concurrency.Turnstile2.iQ
    rw [hC.apc]
    have nL : ¬ linkM (s.cpu k).pc := by unfold linkM; omega
    have nU : ¬ unlinkM (s.cpu k).pc := by unfold unlinkM; omega
    by_cases h91 : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93
    · have hp : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
        simpa [ρa] using hC.la "p" (by rcases h91 with e | e <;> rw [e] <;> decide)
      have hts : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
        simpa [ρa] using hC.la "tq" (by rcases h91 with e | e <;> rw [e] <;> decide)
      have hself : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
        simpa [ρa] using hC.la "self" (by rcases h91 with e | e <;> rw [e] <;> decide)
      have h30 : phiA (s.cpu k).pc = 30 ∨ phiA (s.cpu k).pc = 32 := by
        rcases h91 with e | e
        · exact Or.inl (f30.2 e)
        · exact Or.inr (f32.2 e)
      have n63 : phiA (s.cpu k).pc ≠ 63 := fun e => by have := f63.1 e; omega
      have n477 : (s.cpu k).pc ≠ 477 := by omega
      rw [hp, hts, hself]
      by_cases hi' : (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i
      · simp only [hi', h30, h91, and_self, ↓reduceIte]
      · simp only [hi', false_and, ↓reduceIte, f117, f119, or_self, f106, f108, nL, nU, n63,
          n477, and_false]
        done
    · have n30 : ¬ (phiA (s.cpu k).pc = 30 ∨ phiA (s.cpu k).pc = 32) := fun e => by
        rcases e with e | e
        · exact h91 (Or.inl (f30.1 e))
        · exact h91 (Or.inr (f32.1 e))
      by_cases h477 : (s.cpu k).pc = 477
      · have hq : (s2.cpu (aI k)).l "q" = (s.cpu k).l "q" := by
          simpa [ρa] using hC.la "q" (by rw [h477]; decide)
        have hts : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
          simpa [ρa] using hC.la "tq" (by rw [h477]; decide)
        have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
          simpa [ρa] using hC.la "t" (by rw [h477]; decide)
        have h63 : phiA (s.cpu k).pc = 63 := f63.2 h477
        rw [hq, hts, ht]
        simp only [h63]
        simp [h477, linkM, unlinkM]
      · have n63 : phiA (s.cpu k).pc ≠ 63 := fun e => h477 (f63.1 e)
        simp only [n30, h91, and_false, ↓reduceIte, f117, f119, or_self, nL, n63, h477, f106,
          f108, nU]
        done
  | false =>
    cases hm : mPcs.contains (s.cpu k).pc with
    | true =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by simp only [hm]; rfl)
      rw [← progL.2] at hi
      have hpl : ins.plain = true := by
        simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
      have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v) :=
        hR.matchM hi hpl ho
      obtain ⟨f117, f119, f106, f108, n63, n30, n32, n477, n91, n93⟩ := mPcs_phi _ hN hm
      rw [← level_congr hR'.head hR'.tnext i, t2_level_step (agents_le hn) hr2 (mI k) v i, eW]
      unfold Concurrency.Turnstile2.fifoAfter lstep Concurrency.Turnstile2.iP
        Concurrency.Turnstile2.iQ
      rw [hC.mpc]
      have n9193 : ¬ ((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) := by omega
      have n3032 : ¬ (phiM (s.cpu k).pc = 30 ∨ phiM (s.cpu k).pc = 32) := by omega
      by_cases hL : linkM (s.cpu k).pc
      · have hb : bM (s.cpu k).pc = true := by
          rcases hL with e | e | e | e <;> rw [e] <;> decide
        have hp : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
          simpa [ρm] using hC.lm "p" (by simp [tracked, trM, hb])
        have hts : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
          simpa [ρm] using hC.lm "tq" (by rcases hL with e | e | e | e <;> rw [e] <;> decide)
        have ht : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
          simpa [ρm] using hC.lm "o" (by simp [tracked, trM, hb])
        have h117 : phiM (s.cpu k).pc = 117 ∨ phiM (s.cpu k).pc = 119 := by
          rcases hL with e | e | e | e
          · exact Or.inl (f117.2 (Or.inl e))
          · exact Or.inr (f119.2 (Or.inl e))
          · exact Or.inl (f117.2 (Or.inr e))
          · exact Or.inr (f119.2 (Or.inr e))
        have n106 : ¬ (phiM (s.cpu k).pc = 63 ∨ phiM (s.cpu k).pc = 106 ∨
            phiM (s.cpu k).pc = 108) := by omega
        have nU : ¬ unlinkM (s.cpu k).pc := by unfold linkM at hL; unfold unlinkM; omega
        rw [hp, hts, ht]
        simp only [n9193, n3032, and_false, ↓reduceIte, h117, hL, and_true, n106, nU, n477]
      · have n117 : ¬ (phiM (s.cpu k).pc = 117 ∨ phiM (s.cpu k).pc = 119) := fun e => by
          apply hL; unfold linkM
          rcases e with e | e
          · have := f117.1 e; omega
          · have := f119.1 e; omega
        by_cases hU : unlinkM (s.cpu k).pc
        · have hq : (s2.cpu (mI k)).l "q" = (s.cpu k).l "q" := by
            simpa [ρm] using hC.lm "q" (by rcases hU with e | e | e | e <;> rw [e] <;> decide)
          have hts : (s2.cpu (mI k)).l "ts" = (s.cpu k).l "tq" := by
            simpa [ρm] using hC.lm "tq" (by rcases hU with e | e | e | e <;> rw [e] <;> decide)
          have ht : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
            simpa [ρm] using hC.lm "o" (by rcases hU with e | e | e | e <;> rw [e] <;> decide)
          have h106 : phiM (s.cpu k).pc = 106 ∨ phiM (s.cpu k).pc = 108 := by
            rcases hU with e | e | e | e
            · exact Or.inl (f106.2 (Or.inl e))
            · exact Or.inr (f108.2 (Or.inl e))
            · exact Or.inl (f106.2 (Or.inr e))
            · exact Or.inr (f108.2 (Or.inr e))
          rw [hq, hts, ht]
          simp only [n9193, n3032, and_false, ↓reduceIte, n117, hL, n63, n477, false_or, h106,
            hU, and_true]
          done
        · have n106 : ¬ (phiM (s.cpu k).pc = 106 ∨ phiM (s.cpu k).pc = 108) := fun e => by
            apply hU; unfold unlinkM
            rcases e with e | e
            · have := f106.1 e; omega
            · have := f108.1 e; omega
          simp only [n9193, n3032, and_false, ↓reduceIte, n117, hL, n63, n477, false_or, n106,
            hU]
          done
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblQ hN (by rw [ha, hm]; rfl)
      rw [← progL.2] at hi
      simp only [qOK, Bool.and_eq_true] at ho
      obtain ⟨⟨⟨he, k1⟩, k2⟩, -⟩ := ho
      have e1 : (step prog s k v).g "head" = s.g "head" := by
        rw [step_execOK hi he]; exact exec_keepsW k1 _ _ _
      have e2 : (step prog s k v).g "tnext" = s.g "tnext" := by
        rw [step_execOK hi he]; exact exec_keepsW k2 _ _ _
      rw [level_congr e1 e2 i, lstep_same k i]
      intro hx
      unfold linkM unlinkM at hx
      rcases hx with e | e | e | (e | e | e | e) | e | e | e | e <;>
        first
          | (rw [e] at ha; exact absurd ha (by decide))
          | (rw [e] at hm; exact absurd hm (by decide))

/-! ## A walk moves a sleeper only to a better level -/

/-- The test before a move (210; 429 in the losing release's walk)
has the sleeper's level word in `q`; past the test won, to the reload
of `q` (216, 435), `p` is under that word; from there to the store of
the new level (238, 457), `p < q`. -/
structure MoveUpCpu (g : Store) (c : Cpu) : Prop where
  rd : (c.pc = 210 ∨ c.pc = 429) → c.l "q" = g "tpri" (c.l "o")
  won : (c.pc = 211 ∨ c.pc = 215 ∨ c.pc = 216 ∨ c.pc = 430 ∨ c.pc = 434 ∨ c.pc = 435) →
    c.l "p" < g "tpri" (c.l "o")
  mv : ((217 ≤ c.pc ∧ c.pc ≤ 238) ∨ (436 ≤ c.pc ∧ c.pc ≤ 457)) → c.l "p" < c.l "q"

def MoveUp (s : Sys n) : Prop := ∀ c : Fin n, MoveUpCpu s.g (s.cpu c)

private def muA (p : Nat) : Bool :=
  p == 211 || p == 215 || p == 216 || p == 430 || p == 434 || p == 435
private def muB (p : Nat) : Bool := rg 217 238 p || rg 436 457 p
private def muS (p : Nat) : Bool :=
  p == 209 || p == 210 || p == 216 || p == 428 || p == 429 || p == 435

private def muOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q =>
    q != 210 && q != 429 &&
    (!muA q || (muA p && ins.keepsW "tpri" && ins.def? != some "p" && ins.def? != some "o")) &&
    (!muB q || (muB p && ins.def? != some "p" && ins.def? != some "q"))

set_option maxRecDepth 100000 in
private theorem tblMU : allPcs progL.1 598 (fun p => p == 5 || muS p) muOK = true := by
  decide +kernel

private def tpW (p : Nat) : Bool := p == 95 || p == 238 || p == 457

set_option maxRecDepth 100000 in
private theorem tblTp : allPcs progL.1 598 (fun p => p == 5 || tpW p)
    (fun _ ins => execOK ins && ins.keepsW "tpri") = true := by
  decide +kernel

/-- While a walk holds the chain of the lock its sleeper is on, no
other CPU writes that sleeper's level word. -/
theorem tpri_other (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {c k : Fin n} (v : Nat)
    (hck : c ≠ k)
    (hp : (209 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 212) ∨ (215 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 239) ∨
      (428 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 431) ∨ (434 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 458)) :
    (step prog s k v).g "tpri" ((s.cpu c).l "o") = s.g "tpri" ((s.cpu c).l "o") := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hN := pc_lt_598 hr k
  obtain ⟨hon, hch, -⟩ := (hK.cpu c).passK hp
  have hcH : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
  by_cases h5 : (s.cpu k).pc = 5
  · step_simp h5 prog_eq
  by_cases h95 : (s.cpu k).pc = 95
  · have hself : (s.cpu k).l "self" = k.val + 1 := by
      rw [(hI.cpu k).selfId (by omega), hI.ids k]
    have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e => by
      have hl2 := (hI.cpu c).l2Pos (by omega)
      have hon0 : s.g "on" ((s.cpu k).id + 1) ≠ 0 := by
        rw [hI.ids k, ← hself, ← e, hon]; exact hl2
      have h1 := (hK.cpu k).asleep hon0
      have hkl : (s.cpu k).l "l" = (s.cpu c).l "l2" := by
        rw [← h1.2.2, hI.ids k, ← hself, ← e, hon]
      have hkH : Holds (s.cpu k) (s.g "cls" ((s.cpu c).l "l2") + 1) := by
        rw [← hkl]; exact outHolds hI (by unfold outerP; omega)
      exact hck (hI.chains.one c k _ hcH hkH)
    step_simp h95 prog_eq
    simp [Store.set_def, hne]
  by_cases h238 : (s.cpu k).pc = 238 ∨ (s.cpu k).pc = 457
  · have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "o" := fun e => by
      obtain ⟨hon', hch', -⟩ := (hK.cpu k).passK (by omega)
      have hkH : Holds (s.cpu k) (s.g "cls" ((s.cpu c).l "l2") + 1) := by
        rw [← hon, e, hon']
        exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch'.symm⟩)
      exact hck (hI.chains.one c k _ hcH hkH)
    rcases h238 with h | h <;> (step_simp h prog_eq; simp [Store.set_def, hne])
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblTp hN (by simp [tpW, h5, h95]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) _

theorem moveUp_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (ih : MoveUp s)
    (k : Fin n) (v : Nat) : MoveUp (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    have hN := pc_lt_598 hr c
    have old := ih c
    by_cases h5 : (s.cpu c).pc = 5
    · step_simp h5 prog_eq; exact ⟨by simp, by simp, by simp⟩
    by_cases h209 : (s.cpu c).pc = 209 ∨ (s.cpu c).pc = 428
    · rcases h209 with h | h <;>
        (step_simp h prog_eq; exact ⟨by simp [upd_apply], by simp, by simp⟩)
    by_cases h210 : (s.cpu c).pc = 210 ∨ (s.cpu c).pc = 429
    · have hq := old.rd h210
      by_cases hlt : (s.cpu c).l "p" < (s.cpu c).l "q"
      · rcases h210 with h | h <;>
          (step_simp h prog_eq
           exact ⟨by simp [hlt], by simp [hlt, ← hq], by simp [hlt]⟩)
      · rcases h210 with h | h <;>
          (step_simp h prog_eq
           exact ⟨by simp [hlt], by simp [hlt], by simp [hlt]⟩)
    by_cases h216 : (s.cpu c).pc = 216 ∨ (s.cpu c).pc = 435
    · have hw := old.won (by omega)
      rcases h216 with h | h <;>
        (step_simp h prog_eq
         exact ⟨by simp, by simp, by simp [upd_apply, hw]⟩)
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblMU hN (by simp [muS, h5]; omega)
    rw [← progL.2] at hi
    simp only [muOK, Bool.and_eq_true, List.all_eq_true] at ho
    have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
    rw [step_execOK hi ho.1]
    simp only [upd_same]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hq
    obtain ⟨⟨⟨n210, n429⟩, hA⟩, hB⟩ := hq
    refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
    · have hA' : muA (execInstr s.g (s.cpu c) v ins).2.pc = true := by
        simp only [muA, Bool.or_eq_true, beq_iff_eq]; omega
      rcases hA with hA | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      · rw [hA'] at hA; exact absurd hA (by decide)
      · rw [exec_frame _ _ _ _ "p" a3, exec_frame _ _ _ _ "o" a4,
          congrFun (exec_keepsW a2 _ _ _) _]
        exact old.won (by simpa [muA, or_assoc] using a1)
    · have hB' : muB (execInstr s.g (s.cpu c) v ins).2.pc = true := by
        simp only [muB, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      rcases hB with hB | ⟨⟨b1, b2⟩, b3⟩
      · rw [hB'] at hB; exact absurd hB (by decide)
      · rw [exec_frame _ _ _ _ "p" b2, exec_frame _ _ _ _ "q" b3]
        exact old.mv (by simpa [muB, rg] using b1)
  · rw [step_other k c v hck]
    have old := ih c
    refine ⟨fun h => ?_, fun h => ?_, old.mv⟩
    · rw [tpri_other hn hr v hck (by omega)]; exact old.rd h
    · rw [tpri_other hn hr v hck (by omega)]; exact old.won h

theorem moveUp_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : MoveUp s := by
  induction hr with
  | refl => intro c; exact ⟨by simp [init], by simp [init], by simp [init]⟩
  | next k v hr ih => exact moveUp_step hn hr ih k v

/-- info: 'Concurrency.GateLock2.level_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_step
/-- info: 'Concurrency.GateLock2.moveUp_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moveUp_reach

end Concurrency.GateLock2
