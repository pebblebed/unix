-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_progress
import concurrency.gatelock2_handed
import concurrency.gatelock2_wake

/-!
# concurrency/gatelock2_passed.lean

W4 of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `waiter_passed : WaiterPassed n`. While a waiter that has lost
  waits on the queue, or handed the gate, others take the lock at
  most `R + A + 2` times: `R` the threads ahead of it as the queue
  stands, `A` the budget of arrivals ahead left. The statement of
  gatelock2_ws.lean word for word; nothing is assumed of the
  schedule but the budget.
* `owner_step_any_choice`, owed with it: the owner word after a step
  does not depend on the choice the step reads, so `takesOf`, which
  reads the step with choice 0, is of every choice.

A new proof: W4 was proved of neither lock before.

## The argument

`passed_ranked`: a ranking under the budget (model/Pace.lean) by

    (threads ahead) + u + (budget left) + 1,

`u` 0 or 1, and 0 only while `Quiet`: no thread but the waiter can
take the lock before a further pop of it (the lock is owned; or the
gate is the waiter's; or the gate's thread is a release that has yet
to pop, or one that has popped the waiter itself).

* `ahead_step`: no step raises the threads ahead but a link ahead,
  by one, and that link is an arrival the budget counts
  (`links_arrives`, by `placed_tpri`).
* `ahead_pop`: a pop of another thread finds the waiter on a list
  and leaves one fewer ahead.
* `quiet_step`: `Quiet` is kept by every step but such a pop. THIS
  IS WHERE A FAULT OF THE LOCK WOULD HAVE SHOWN (a taking let
  through with no pop behind it): the release that holds the gate
  reads the flag set (273) because the waiter is enrolled, cannot
  leave at an empty turnstile (462, `NoOwe`), keeps `hg` to the pop
  (312, gatelock2_hold.lean's `slow0`), and after popping the waiter
  hands it the gate (W1, `waiter_handed`, at the state after the
  step).
* `take_not_quiet`, `owner_set`: a taking by another is the
  compare-and-swap at 254 by the gate's thread, the owner word
  clear: not while `Quiet`. So each taking spends the 1 of `u`, and
  `u` comes back only at a pop, which spends one of the threads
  ahead.

The start is `R + 1 + A + 1`. THE `+ 2` IS THE STATEMENT'S AND IS
WHAT IS PROVED. That `R + A + 1` would do (the last 1 is there only
so the measure is positive while the wait is pending) is NOT PROVED.

## The stretch where a walk has the waiter unlinked

A walk that moves the waiter to a better level takes it off its
list (223, 225; 442, 444) and links it at the back of the new one
(234, 236; 453, 455). Between the two it is on no list, and
gatelock2_fifo.lean's `place_step` says nothing of it. There the
threads ahead are read as those at or better than the level it is
being moved to (`Ahead`, `upto`, `movingW`), which is no more than
before the unlink because the move is to a BETTER level (`MoveUp`),
and which no step changes because the walk holds that lock's chain
(`lists_frame`). gatelock2_ws.lean's `AheadLe` asks the whole queue
there, which is more.

* `level_step`: what ANY step does to ANY list: `lstep s k i`. From
  turnstile2's `fifo_step` through the view.
* `on_placed`: a thread whose `on` word names a lock, past its own
  link, is on a list of it, or a walk has it unlinked, or a release
  has just popped it. `placed_unique`, `moving_not_mem`,
  `popping_not_mem`, `mem_on`, `lts_inj`, `tq_own`, `tq_move`: the
  turnstile's list invariant read through the view.
* `moveUp_reach` (`MoveUp`): a walk moves a sleeper only to a better
  level; `tpri_other`: nobody else writes the sleeper's level word
  meanwhile.

## What was run, and what was read

W4 itself is judged at every step by concurrency/gatelock2_sim.py
(`w4`: W4:; `w4lit` and the schedule `w4hop` fail). The potential
(threads ahead plus `u`) was run BEFORE this proof (`w4pot`: P4:,
about 48,000,000 judged steps; `w4potlit`, without `u`, fails at a
taking), and `MoveUp` before its own (`moveup`: MU:; `moveuplit`
fails). The simulator's `u` and this file's `Quiet` are the same
cases; its "ahead" in the unlinked stretch is this file's `upto`.
Read against the listing and not run: the pcs of `lstep`, `movingW`,
`poppingW`, `prePop`, and of every table here, which `decide` checks
against the 598 instructions.

NOT PROVED HERE: W5, W5', C1 to C3. No sorry, no custom axioms.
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

/-! ## An enrolled waiter is on a list, or in a hand -/

/-- A walk has unlinked thread `τ` from a list of lock `l` and not yet
linked it again (from past the unlink, 223 or 225, to the link, 234
or 236; 219 later in the losing release's walk). -/
def movingW (c : Cpu) (τ l : Nat) : Prop :=
  (c.pc = 224 ∨ (226 ≤ c.pc ∧ c.pc ≤ 234) ∨ c.pc = 236 ∨
    c.pc = 443 ∨ (445 ≤ c.pc ∧ c.pc ≤ 453) ∨ c.pc = 455) ∧ c.l "o" = τ ∧ c.l "l2" = l

/-- A release of `l` has taken thread `τ` off its list and not yet
cleared its `on` word (478 to 484). -/
def poppingW (c : Cpu) (τ l : Nat) : Prop :=
  (478 ≤ c.pc ∧ c.pc ≤ 484) ∧ c.l "t" = τ ∧ c.l "l" = l

set_option maxRecDepth 100000 in
private theorem phiA_enr : ∀ q, q < 598 → 95 ≤ q → q ≤ 250 →
    ¬ ((18 ≤ phiA q ∧ phiA q ≤ 30) ∨ phiA q = 32) := by decide +kernel

set_option maxRecDepth 100000 in
private theorem phiA_unl : ∀ q, q < 598 → (phiA q = 64 ∨ (66 ≤ phiA q ∧ phiA q ≤ 70)) →
    478 ≤ q ∧ q ≤ 484 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem phiA_nomove : ∀ q, q < 598 → ¬ (107 ≤ phiA q ∧ phiA q ≤ 121) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem phiM_mov : ∀ q, q < 598 →
    (phiM q = 107 ∨ (109 ≤ phiM q ∧ phiM q ≤ 117) ∨ phiM q = 119) →
    q = 224 ∨ (226 ≤ q ∧ q ≤ 234) ∨ q = 236 ∨ q = 443 ∨ (445 ≤ q ∧ q ≤ 453) ∨ q = 455 := by
  decide +kernel

/-- **A thread whose `on` word names a lock, past its own link, is on
a list of that lock, or a walk has it unlinked, or a release has just
popped it.** -/
theorem on_placed (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (w : Fin n) {l : Nat}
    (hl : l ≠ 0) (hon : s.g "on" (w.val + 1) = l) (hpc : 95 ≤ (s.cpu w).pc) :
    (∃ q p, Placed s l q (w.val + 1) p) ∨ (∃ m : Fin n, movingW (s.cpu m) (w.val + 1) l) ∨
      ∃ r : Fin n, poppingW (s.cpu r) (w.val + 1) l := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  obtain ⟨hwp, hwl⟩ := asleep_above hn hr w (by rw [hon]; exact hl)
  rw [hon] at hwl
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hon2 : s2.g "on" (w.val + 1) = l := by rw [hR.mem.lw "on" (by decide)]; exact hon
  have hpcN : ∀ m : Fin n, (s.cpu m).pc < 598 := fun m => pc_lt_598 hr m
  by_cases hU : ∃ d : Fin (n + n), Concurrency.Turnstile2.unlinked (s2.cpu d) (w.val + 1)
  · obtain ⟨d, hdt, hdp⟩ := hU
    rcases agent_cases d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- a release has popped it
      have hm : 478 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 484 := by
        apply phiA_unl _ (hpcN m)
        rw [← (hR.cpu m).apc]
        rcases hdp with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exfalso
          unfold Concurrency.Turnstile2.moving at h1
          rw [(hR.cpu m).apc] at h1
          exact phiA_nomove _ (hpcN m) ⟨by omega, by omega⟩
      have ht : (s.cpu m).l "t" = w.val + 1 := by
        have : (s2.cpu (aI m)).l "t" = (s.cpu m).l "t" := by
          simpa [ρa] using (hR.cpu m).la "t" (by simp [tracked, trA, rg]; omega)
        rw [← this, hdt]
      obtain ⟨j, hj, -, hjl, -, -⟩ := popped hn hr m (by unfold popP; omega)
      have hpt : pT (s.cpu m) = (s.cpu m).l "t" := by
        unfold pT; simp [show ¬ (495 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 503) by omega]
      have ejw : j = w := Fin.ext (by rw [hpt, ht] at hj; omega)
      subst ejw
      exact Or.inr (Or.inr ⟨m, hm, ht, by rw [← hjl, ← hwl]⟩)
    · -- a walk has it unlinked
      have hm := phiM_mov _ (hpcN m) (by
        rw [← (hR.cpu m).mpc]
        rcases hdp with h1 | h1 | h1
        · have := phiM_range (s.cpu m).pc; rw [← (hR.cpu m).mpc] at this; omega
        · have := phiM_range (s.cpu m).pc; rw [← (hR.cpu m).mpc] at this; omega
        · exact h1)
      have hb : bM (s.cpu m).pc = true := by simp [bM, rg]; omega
      have ho : (s.cpu m).l "o" = w.val + 1 := by
        have : (s2.cpu (mI m)).l "t" = (s.cpu m).l "o" := by
          simpa [ρm] using (hR.cpu m).lm "o" (by simp [tracked, trM, hb])
        rw [← this, hdt]
      have hJ := (hK.cpu m).passK (by omega)
      exact Or.inr (Or.inl ⟨m, hm, ho, by rw [← hJ.1, ho, hon]⟩)
  · have hnoUnl : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.unlinked (s2.cpu d) (w.val + 1) :=
      fun d h => hU ⟨d, h⟩
    have hnoEnr : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.enrolling (s2.cpu d) (w.val + 1) := by
      intro d ⟨hself, hdp⟩
      have hdself : (s2.cpu d).id + 1 = w.val + 1 := by rw [← hself, (hC2 d).self (by omega)]
      rw [hT.ids d] at hdself
      have ed : d = aI w := Fin.ext (by simp [aI]; omega)
      subst ed
      rw [(hR.cpu w).apc] at hdp
      exact phiA_enr _ (hpcN w) hpc (by omega) hdp
    obtain ⟨-, ⟨q, hq, hmem⟩, -⟩ := hL.onMem (w.val + 1) (by rw [hon2]; exact hl) hnoUnl hnoEnr
    rw [hon2] at hmem
    obtain ⟨pre, post, e⟩ := List.append_of_mem hmem
    refine Or.inl ⟨q, pre.length, ?_⟩
    exact (placed_congr hR.head hR.tnext hR.lts l q (w.val + 1) pre.length).1
      ⟨hq, pre, post, by rw [hL.level_eq]; exact e, rfl⟩

/-! ## A thread has one place -/

theorem split_len : ∀ (pre pre' : List Nat) {τ : Nat} {post post' : List Nat},
    (pre ++ τ :: post).Nodup → pre ++ τ :: post = pre' ++ τ :: post' → pre.length = pre'.length
  | [], [], _, _, _, _, _ => rfl
  | [], b :: pre', τ, post, post', hnd, e => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e hnd
    obtain ⟨rfl, rfl⟩ := e
    exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.1 hnd).1
  | a :: pre, [], τ, post, post', hnd, e => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e hnd
    obtain ⟨rfl, -⟩ := e
    exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.1 hnd).1
  | a :: pre, b :: pre', τ, post, post', hnd, e => by
    simp only [List.cons_append, List.cons.injEq] at e hnd
    simp only [List.length_cons]
    rw [split_len pre pre' (List.nodup_cons.1 hnd).2 e.2]

theorem level_view {s2 : Sys (n + n)} {W : Nat → List Nat} (hR : Rel s s2)
    (hL : Concurrency.Turnstile2.ListsOK s2 W) (i : Nat) : level s i = W i := by
  rw [← level_congr hR.head hR.tnext i, hL.level_eq]

/-- A thread is on one list at most. -/
theorem mem_unique (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {τ i j : Nat}
    (hi : τ ∈ level s i) (hj : τ ∈ level s j) : i = j := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  rw [level_view hR hL] at hi hj
  exact hL.disj i j τ hi hj

/-- And at one place of it. -/
theorem placed_unique (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l q q' τ p p' : Nat}
    (h : Placed s l q τ p) (h' : Placed s l q' τ p') : q = q' ∧ p = p' := by
  obtain ⟨hq, pre, post, e, hlen⟩ := h
  obtain ⟨hq', pre', post', e', hlen'⟩ := h'
  have hi := mem_unique hn hr (τ := τ) (by rw [e]; simp) (by rw [e']; simp)
  have eq : q = q' := by
    simp only [Concurrency.Turnstile2.NPRIO] at hq hq' hi; omega
  subst eq
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  have hnd := hL.nodup (s.g "lts" l * Concurrency.Turnstile2.NPRIO + q)
  rw [← level_view hR hL, e] at hnd
  exact ⟨rfl, by rw [← hlen, ← hlen']; exact split_len pre pre' hnd (e.symm.trans e')⟩

set_option maxRecDepth 100000 in
private theorem phiM_mov' : ∀ q, q < 598 →
    (q = 224 ∨ (226 ≤ q ∧ q ≤ 234) ∨ q = 236 ∨ q = 443 ∨ (445 ≤ q ∧ q ≤ 453) ∨ q = 455) →
    phiM q = 107 ∨ (109 ≤ phiM q ∧ phiM q ≤ 117) ∨ phiM q = 119 := by
  decide +kernel

/-- A thread a walk has unlinked is on no list. -/
theorem moving_not_mem (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {m : Fin n} {τ l : Nat}
    (h : movingW (s.cpu m) τ l) (i : Nat) : τ ∉ level s i := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  have hmv : Concurrency.Turnstile2.moving (s2.cpu (mI m)) := by
    unfold Concurrency.Turnstile2.moving
    rw [(hR.cpu m).mpc]
    exact phiM_mov' _ (pc_lt_598 hr m) h.1
  have hb : bM (s.cpu m).pc = true := by have := h.1; simp [bM, rg]; omega
  have ht : (s2.cpu (mI m)).l "t" = τ := by
    have : (s2.cpu (mI m)).l "t" = (s.cpu m).l "o" := by
      simpa [ρm] using (hR.cpu m).lm "o" (by simp [tracked, trM, hb])
    rw [this, h.2.1]
  rw [level_view hR hL, ← ht]
  exact hL.movNot (mI m) hmv i

theorem moving_not_placed (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {m : Fin n}
    {τ l : Nat} (h : movingW (s.cpu m) τ l) (l' q p : Nat) : ¬ Placed s l' q τ p := by
  rintro ⟨-, pre, post, e, -⟩
  exact moving_not_mem hn hr h _ (by rw [e]; simp)

/-! ## Which turnstile a link, a pop or a move touches -/

set_option maxRecDepth 100000 in
private theorem phiM_ts : ∀ q, q < 598 → ((216 ≤ q ∧ q ≤ 238) ∨ (435 ≤ q ∧ q ≤ 457)) →
    99 ≤ phiM q ∧ phiM q ≤ 122 := by decide +kernel

/-- A walk's move is in the turnstile of the lock its sleeper is on. -/
theorem tq_move (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (m : Fin n)
    (hp : (216 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 238) ∨ (435 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 457)) :
    s.g "lts" ((s.cpu m).l "l2") = (s.cpu m).l "tq" ∧ (s.cpu m).l "tq" ≠ 0 := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 := phiM_ts _ (pc_lt_598 hr m) hp
  rw [← (hR.cpu m).mpc] at h2
  obtain ⟨a1, a2⟩ := (hC2 (mI m)).tsActive (Or.inr (Or.inr (Or.inr h2)))
  have hb : bM (s.cpu m).pc = true := by simp [bM, rg]; omega
  have el : (s2.cpu (mI m)).l "l" = (s.cpu m).l "l2" := by
    simpa [ρm] using (hR.cpu m).lm "l2" (by simp [tracked, trM, hb])
  have ets : (s2.cpu (mI m)).l "ts" = (s.cpu m).l "tq" := by
    simpa [ρm] using (hR.cpu m).lm "tq" (by simp [tracked, trM, rg]; omega)
  rw [el, ets, hR.lts] at a1
  exact ⟨a1, by rw [← ets]; exact a2⟩

/-- A block's link and the wake's pop are in their own lock's. -/
theorem tq_own (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 477) :
    s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "tq" ∧ (s.cpu k).l "tq" ≠ 0 := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 : (24 ≤ phiA (s.cpu k).pc ∧ phiA (s.cpu k).pc ≤ 40) ∨
      (54 ≤ phiA (s.cpu k).pc ∧ phiA (s.cpu k).pc ≤ 74) := by
    rcases hp with e | e | e <;> rw [e] <;> decide
  rw [← (hR.cpu k).apc] at h2
  obtain ⟨a1, a2⟩ := (hC2 (aI k)).tsActive (by omega)
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" :=
    l_of hR k (by rcases hp with e | e | e <;> rw [e] <;> decide)
  have ets : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
    simpa [ρa] using (hR.cpu k).la "tq" (by rcases hp with e | e | e <;> rw [e] <;> decide)
  rw [el, ets, hR.lts] at a1
  exact ⟨a1, by rw [← ets]; exact a2⟩

/-- Two locks do not name one turnstile. -/
theorem lts_inj (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {a b : Nat}
    (h0 : s.g "lts" a ≠ 0) (e : s.g "lts" a = s.g "lts" b) : a = b := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  have e' := hR.lts
  exact hL.ltsInj a b (by rw [e']; exact h0) (by rw [e']; exact e)

/-- A thread on a list of a lock's turnstile has that lock in its
`on` word. -/
theorem mem_on (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l j τ : Nat}
    (h0 : s.g "lts" l ≠ 0) (hj : j < Concurrency.Turnstile2.NPRIO)
    (hm : τ ∈ level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j)) : s.g "on" τ = l := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  rw [level_view hR hL, ← hR.lts] at hm
  have := hL.memOn l τ (by rw [hR.lts]; exact h0) ⟨j, hj, hm⟩
  rwa [hR.mem.lw "on" (by decide)] at this

/-- The level a link appends to is a level. -/
theorem p_lt (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ linkM (s.cpu k).pc) :
    (s.cpu k).l "p" < Concurrency.Turnstile2.NPRIO := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  by_cases h91 : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93
  · have h2 : 20 ≤ phiA (s.cpu k).pc ∧ phiA (s.cpu k).pc ≤ 47 := by
      rcases h91 with e | e <;> rw [e] <;> decide
    rw [← (hR.cpu k).apc] at h2
    have := (hC2 (aI k)).pRange (Or.inl h2)
    have e : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
      simpa [ρa] using (hR.cpu k).la "p" (by rcases h91 with e | e <;> rw [e] <;> decide)
    rwa [e] at this
  · have hL' : linkM (s.cpu k).pc := by omega
    have h2 := phiM_ts _ (pc_lt_598 hr k) (by unfold linkM at hL'; omega)
    rw [← (hR.cpu k).mpc] at h2
    have := (hC2 (mI k)).pRange (Or.inr (by omega))
    have hb : bM (s.cpu k).pc = true := by unfold linkM at hL'; simp [bM, rg]; omega
    have e : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
      simpa [ρm] using (hR.cpu k).lm "p" (by simp [tracked, trM, hb])
    rwa [e] at this

set_option maxRecDepth 100000 in
private theorem tblLts : allPcs progL.1 598 (fun p => p == 5 || p == 84 || p == 488)
    (fun _ ins => execOK ins && ins.keepsW "lts") = true := by
  decide +kernel

/-- **While a CPU holds a lock's chain, no other CPU's step changes
that lock's turnstile word or any of its lists.** -/
theorem lists_frame (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {m k : Fin n} (v : Nat)
    {l : Nat} (hkm : k ≠ m) (hm : Holds (s.cpu m) (s.g "cls" l + 1)) (hl0 : s.g "lts" l ≠ 0) :
    (step prog s k v).g "lts" l = s.g "lts" l ∧
    ∀ j, j < Concurrency.Turnstile2.NPRIO →
      level (step prog s k v) (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) =
        level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hN := pc_lt_598 hr k
  have excl : (s.cpu k).l "l" = l → (outerP (s.cpu k).pc ∨ relP (s.cpu k).pc) → False := by
    intro el hp
    have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
      rw [← el]
      rcases hp with hp | hp
      · exact outHolds hI hp
      · exact relHolds hI hp
    exact hkm (hI.chains.one k m _ hkH hm)
  have exclM : (s.cpu k).l "l2" = l →
      ((215 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 239) ∨ (434 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 458)) →
      False := by
    intro el hp
    obtain ⟨-, hch, -⟩ := (hK.cpu k).passK (by omega)
    have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
      rw [← el]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩)
    exact hkm (hI.chains.one k m _ hkH hm)
  refine ⟨?_, fun j hj => ?_⟩
  · by_cases h5 : (s.cpu k).pc = 5
    · step_simp h5 prog_eq
    by_cases h84 : (s.cpu k).pc = 84
    · have hne : l ≠ (s.cpu k).l "l" := fun e => excl e.symm (Or.inl (by unfold outerP; omega))
      step_simp h84 prog_eq; simp [Store.set_def, hne]
    by_cases h488 : (s.cpu k).pc = 488
    · have hne : l ≠ (s.cpu k).l "l" := fun e => excl e.symm (Or.inr (by unfold relP; omega))
      step_simp h488 prog_eq; simp [Store.set_def, hne]
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblLts hN (by simp [h5, h84, h488])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) _
  · rw [level_step hn hr k v]
    unfold lstep
    have hidx : ∀ {tq x b : Nat}, s.g "lts" b = tq → tq ≠ 0 → x < Concurrency.Turnstile2.NPRIO →
        tq * Concurrency.Turnstile2.NPRIO + x = s.g "lts" l * Concurrency.Turnstile2.NPRIO + j →
        b = l := by
      intro tq x b e1 e2 hx e
      simp only [Concurrency.Turnstile2.NPRIO] at hx hj e
      exact (lts_inj hn hr (a := l) hl0 (by rw [e1]; omega)).symm
    split
    · rename_i h
      exfalso
      obtain ⟨a1, a2⟩ := tq_own hn hr k (by omega)
      exact excl (hidx a1 a2 (p_lt hn hr k (by omega)) h.1) (Or.inl (by unfold outerP; omega))
    split
    · rename_i h
      exfalso
      have hL := h.2
      obtain ⟨a1, a2⟩ := tq_move hn hr k (by unfold linkM at hL; omega)
      exact exclM (hidx a1 a2 (p_lt hn hr k (Or.inr (Or.inr hL))) h.1)
        (by unfold linkM at hL; omega)
    split
    · rename_i h
      by_cases hmem : (s.cpu k).l "t" ∈ level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j)
      · exfalso
        obtain ⟨rest, e⟩ := pop_first hn hr k h.2
        obtain ⟨a1, a2⟩ := tq_own hn hr k (by omega)
        have h1 := mem_on hn hr hl0 hj hmem
        have hw : (s.cpu k).l "t" ∈ waiters s ((s.cpu k).l "l") := by rw [e]; simp
        simp only [waiters, List.mem_flatten, List.mem_map, List.mem_range] at hw
        obtain ⟨_, ⟨x, hx, rfl⟩, hx2⟩ := hw
        have h2 := mem_on hn hr (by rw [a1]; exact a2) hx hx2
        exact excl (h2.symm.trans h1) (Or.inr (by unfold relP; omega))
      · exact List.erase_of_not_mem hmem
    split
    · rename_i h
      by_cases hmem : (s.cpu k).l "o" ∈ level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j)
      · exfalso
        have hU := h.2
        obtain ⟨hon, -, -⟩ := (hK.cpu k).passK (by unfold unlinkM at hU; omega)
        have h1 := mem_on hn hr hl0 hj hmem
        exact exclM (hon.symm.trans h1) (by unfold unlinkM at hU; omega)
      · exact List.erase_of_not_mem hmem
    · rfl

/-- A lock with no turnstile has no thread on a list. -/
theorem lts0_empty (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l j : Nat}
    (h0 : s.g "lts" l = 0) (hj : j < Concurrency.Turnstile2.NPRIO) :
    level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) = [] := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, -⟩ := hT.lists
  rw [level_view hR hL, h0, Nat.zero_mul, Nat.zero_add]
  exact hL.zero j hj

set_option maxRecDepth 100000 in
private theorem phiA_unl' : ∀ q, q < 598 → 478 ≤ q → q ≤ 484 →
    (phiA q = 64 ∨ phiA q = 65 ∨ (66 ≤ phiA q ∧ phiA q ≤ 70)) := by decide +kernel

/-- A thread a release has just popped is on no list. -/
theorem popping_not_mem (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {r : Fin n} {τ l : Nat}
    (h : poppingW (s.cpu r) τ l) (i : Nat) : τ ∉ level s i := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 := phiA_unl' _ (pc_lt_598 hr r) h.1.1 h.1.2
  rw [← (hR.cpu r).apc] at h2
  have h65 := (hC2 (aI r)).dead.2.1
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI r)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have ht : Concurrency.Turnstile2.poppedT (s2.cpu (aI r)) = τ := by
    unfold Concurrency.Turnstile2.poppedT
    rw [ite_eq_right (by omega)]
    have : (s2.cpu (aI r)).l "t" = (s.cpu r).l "t" := by
      simpa [ρa] using (hR.cpu r).la "t" (by have := h.1; simp [tracked, trA, rg]; omega)
    rw [this, h.2.1]
  rw [level_view hR hL, ← ht]
  exact hL.popNot (aI r) hpop i

set_option maxRecDepth 100000 in
private theorem tblOn : allPcs progL.1 598 (fun p => p == 5 || p == 56 || p == 484)
    (fun _ ins => execOK ins && ins.keepsW "on") = true := by
  decide +kernel

/-- An `on` word is written by its thread's enrolment (56) and by the
release that pops it (484), and by nothing else. -/
theorem on_step (hr : Reach prog (init n) s) (k : Fin n) (v τ : Nat)
    (h56 : ¬ ((s.cpu k).pc = 56 ∧ (s.cpu k).l "self" = τ))
    (h484 : ¬ ((s.cpu k).pc = 484 ∧ (s.cpu k).l "t" = τ)) :
    (step prog s k v).g "on" τ = s.g "on" τ := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · step_simp h5 prog_eq
  by_cases e56 : (s.cpu k).pc = 56
  · have hne : τ ≠ (s.cpu k).l "self" := fun e => h56 ⟨e56, e.symm⟩
    step_simp e56 prog_eq; simp [Store.set_def, hne]
  by_cases e484 : (s.cpu k).pc = 484
  · have hne : τ ≠ (s.cpu k).l "t" := fun e => h484 ⟨e484, e.symm⟩
    step_simp e484 prog_eq; simp [Store.set_def, hne]
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblOn hN (by simp [h5, e56, e484])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true] at ho
  rw [step_execOK hi ho.1]
  exact congrFun (exec_keepsW ho.2 _ _ _) _

/-- A lock's turnstile word is written at 84 and 488 only. -/
theorem lts_step (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (h : (s.cpu k).pc ≠ 84 ∧ (s.cpu k).pc ≠ 488) :
    (step prog s k v).g "lts" = s.g "lts" := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · step_simp h5 prog_eq
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblLts hN (by simp [h5, h.1, h.2])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true] at ho
  rw [step_execOK hi ho.1]
  exact exec_keepsW ho.2 _ _ _

/-- The level a walk moves its sleeper to is a level. -/
theorem p_lt_move (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (216 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 238) ∨ (435 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 457)) :
    (s.cpu k).l "p" < Concurrency.Turnstile2.NPRIO := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 := phiM_ts _ (pc_lt_598 hr k) hp
  rw [← (hR.cpu k).mpc] at h2
  have := (hC2 (mI k)).pRange (Or.inr (by omega))
  have hb : bM (s.cpu k).pc = true := by simp [bM, rg]; omega
  have e : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρm] using (hR.cpu k).lm "p" (by simp [tracked, trM, hb])
  rwa [e] at this

/-- A thread on a list after a step was on it before, or the step
linked it there. -/
theorem mem_lstep {k : Fin n} {i τ : Nat} (h : τ ∈ lstep s k i) :
    τ ∈ level s i ∨
    (((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) ∧ (s.cpu k).l "self" = τ ∧
      (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i) ∨
    (linkM (s.cpu k).pc ∧ (s.cpu k).l "o" = τ ∧
      (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i) := by
  unfold lstep at h
  split at h
  · rename_i hc
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hc.2, (List.mem_singleton.1 h).symm, hc.1⟩)
  split at h
  · rename_i hc
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hc.2, (List.mem_singleton.1 h).symm, hc.1⟩)
  split at h
  · exact Or.inl (List.mem_of_mem_erase h)
  split at h
  · exact Or.inl (List.mem_of_mem_erase h)
  · exact Or.inl h

/-! ## The threads ahead -/

theorem better_succ (s : Sys n) (l p : Nat) :
    better s l (p + 1) =
      better s l p + (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + p)).length := by
  unfold better
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem better_mono (s : Sys n) (l : Nat) {a b : Nat} (h : a ≤ b) :
    better s l a ≤ better s l b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [better_succ]; omega

/-- The threads at level `p` of lock `l` or better. -/
noncomputable def upto (s : Sys n) (l p : Nat) : Nat :=
  (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + p)).length + better s l p

theorem upto_le_better (s : Sys n) (l : Nat) {p q : Nat} (h : p < q) :
    upto s l p ≤ better s l q := by
  have := better_mono s l (Nat.succ_le_of_lt h)
  rw [better_succ] at this
  unfold upto; omega

theorem better_eq_of {s' : Sys n} {l q : Nat} (e1 : s'.g "lts" l = s.g "lts" l)
    (e2 : ∀ j, j < q → level s' (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) =
      level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j)) :
    better s' l q = better s l q := by
  unfold better
  rw [e1]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [e2 j (List.mem_range.1 hj)]

theorem lstep_link_ne {k : Fin n} {i : Nat} (hL : linkM (s.cpu k).pc)
    (hne : (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" ≠ i) :
    lstep s k i = level s i := by
  unfold lstep
  unfold linkM at hL
  (repeat' split) <;> first | rfl | (exfalso; omega)

theorem lstep_unlink_ne {k : Fin n} {i : Nat} (hU : unlinkM (s.cpu k).pc)
    (hne : (s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "q" ≠ i) :
    lstep s k i = level s i := by
  unfold lstep
  unfold unlinkM at hU
  (repeat' split) <;> first | rfl | (exfalso; omega)

/-- `a` bounds the threads ahead of waiter `w` on lock `l`: those
before it on its level and all on better levels; and, while a walk
has it unlinked, those at or better than the level it is being moved
to. Of a waiter on no list and in no walk's hand it says nothing. -/
def Ahead (s : Sys n) (l : Nat) (w : Fin n) (a : Nat) : Prop :=
  (∀ q p, Placed s l q (w.val + 1) p → p + better s l q ≤ a) ∧
  (∀ m : Fin n, movingW (s.cpu m) (w.val + 1) l → upto s l ((s.cpu m).l "p") ≤ a)

/-- Where a waiter's place after a step comes from: it was on that
level, or the step is a walk's link of it there. -/
theorem placed_back (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} (hl : l ≠ 0)
    (w : Fin n) (hw : ¬ (54 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 94)) (k : Fin n) (v : Nat)
    {q' p' : Nat} (h' : Placed (step prog s k v) l q' (w.val + 1) p') :
    (∃ p, Placed s l q' (w.val + 1) p) ∨
    (linkM (s.cpu k).pc ∧ (s.cpu k).l "o" = w.val + 1 ∧ (s.cpu k).l "l2" = l ∧
      (s.cpu k).l "p" = q') := by
  have hI := inv_reach hr
  obtain ⟨hq', pre, post, e, -⟩ := h'
  have hmem' : w.val + 1 ∈ level (step prog s k v)
      ((step prog s k v).g "lts" l * Concurrency.Turnstile2.NPRIO + q') := by rw [e]; simp
  have hA : (step prog s k v).g "lts" l ≠ 0 := fun h0 => by
    rw [lts0_empty hn (hr.next k v) h0 hq'] at hmem'; simp at hmem'
  have hB := mem_on hn (hr.next k v) hA hq' hmem'
  have hself : ∀ j : Fin n, (17 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 258) →
      (s.cpu j).l "self" = w.val + 1 → j = w := fun j hj e => by
    rw [(hI.cpu j).selfId hj, hI.ids j] at e; exact Fin.ext (by omega)
  have hC : s.g "on" (w.val + 1) = l := by
    rw [← hB]
    refine (on_step hr k v _ (fun h => ?_) (fun h => ?_)).symm
    · have := hself k (by omega) h.2; subst this; omega
    · have : (step prog s k v).g "on" (w.val + 1) = 0 := by
        have h1 := h.1
        step_simp h1 prog_eq; simp [Store.set_def, h.2]
      rw [hB] at this; exact hl this
  have hwp : 95 ≤ (s.cpu w).pc := by
    have := (asleep_above hn hr w (by rw [hC]; exact hl)).1; omega
  rw [level_step hn hr k v] at hmem'
  rcases mem_lstep hmem' with hin | ⟨hpc, hs, -⟩ | ⟨hL, ho, hidx⟩
  · rcases on_placed hn hr w hl hC hwp with ⟨q, p, hP⟩ | ⟨m, hm⟩ | ⟨r, hr'⟩
    · obtain ⟨hq, pre0, post0, e0, -⟩ := id hP
      have hi := mem_unique hn hr hin (by rw [e0]; simp)
      have eq : q' = q := by
        simp only [Concurrency.Turnstile2.NPRIO] at hq hq' hi; omega
      subst eq
      exact Or.inl ⟨p, hP⟩
    · exact absurd hin (moving_not_mem hn hr hm _)
    · exact absurd hin (popping_not_mem hn hr hr' _)
  · have := hself k (by omega) hs; subst this; omega
  · obtain ⟨a1, a2⟩ := tq_move hn hr k (by unfold linkM at hL; omega)
    have hlts := lts_step hr k v (by unfold linkM at hL; omega)
    have hp := p_lt hn hr k (Or.inr (Or.inr hL))
    rw [hlts] at hidx hA
    have e1 : (s.cpu k).l "tq" = s.g "lts" l ∧ (s.cpu k).l "p" = q' := by
      simp only [Concurrency.Turnstile2.NPRIO] at hp hq' hidx; omega
    refine Or.inr ⟨hL, ho, ?_, e1.2⟩
    exact (lts_inj hn hr hA (by rw [a1, e1.1])).symm

private def winB0 (p : Nat) : Bool := p == 224 || rg 226 233 p || p == 443 || rg 445 452 p
private def winB (p : Nat) : Bool := winB0 p || p == 234 || p == 236 || p == 453 || p == 455
private def unlB (p : Nat) : Bool := p == 223 || p == 225 || p == 442 || p == 444

set_option maxRecDepth 100000 in
private theorem tblWin : allPcs progL.1 598 (fun p => p == 5)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q =>
      !winB q || ((winB0 p || unlB p) && ins.def? != some "p" && ins.def? != some "o" &&
        ins.def? != some "l2")) = true := by
  decide +kernel

/-- A walk in a move holds the chain of the lock it moves on. -/
theorem move_holds (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (m : Fin n)
    (hp : (215 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 239) ∨ (434 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 458)) :
    Holds (s.cpu m) (s.g "cls" ((s.cpu m).l "l2") + 1) ∧
      s.g "on" ((s.cpu m).l "o") = (s.cpu m).l "l2" := by
  obtain ⟨hon, hch, -⟩ := ((claim_reach hn hr).cpu m).passK (by omega)
  exact ⟨Or.inr (Or.inl ⟨by unfold hopNewP; omega, hch.symm⟩), hon⟩

/-- **What a step does to the threads ahead.** No step raises the
bound but a link ahead of the waiter, by one. -/
theorem ahead_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} (hl : l ≠ 0)
    {w : Fin n} (hw : ¬ (54 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 94)) {a : Nat} (hA : Ahead s l w a)
    (k : Fin n) (v : Nat) (x : Nat)
    (hx : ∀ q p, Placed s l q (w.val + 1) p → linksAt l q s k → 1 ≤ x) :
    Ahead (step prog s k v) l w (a + x) := by
  have hI := inv_reach hr
  refine ⟨fun q' p' h' => ?_, fun m hm' => ?_⟩
  · rcases placed_back hn hr hl w hw k v h' with ⟨p, hP⟩ | ⟨hL, ho, hl2, hp⟩
    · rcases place_step hn hr k v hP with ⟨-, -, -, -, -, hno⟩ | ⟨-, hno⟩ |
        ⟨p'', hP'', hle, -, hlink, hnl⟩
      · exact absurd h' (hno p')
      · exact absurd h' (hno p')
      · obtain ⟨-, e⟩ := placed_unique hn (hr.next k v) h' hP''
        have h0 := hA.1 q' p hP
        by_cases hlk : linksAt l q' s k
        · have := hlink hlk; have := hx q' p hP hlk; omega
        · have := hnl hlk; omega
    · have hmv : movingW (s.cpu k) (w.val + 1) l := ⟨by unfold linkM at hL; omega, ho, hl2⟩
      have h0 := hA.2 k hmv
      have hml := move_last hn hr k v hL
      rw [hl2, hp, ho] at hml
      obtain ⟨-, e⟩ := placed_unique hn (hr.next k v) h' hml
      obtain ⟨a1, -⟩ := tq_move hn hr k (by unfold linkM at hL; omega)
      have hlts := lts_step hr k v (by unfold linkM at hL; omega)
      have hb : better (step prog s k v) l q' = better s l q' :=
        better_eq_of (congrFun hlts l) (fun j hj => by
          rw [level_step hn hr k v]
          exact lstep_link_ne hL (by
            rw [← a1, hl2, hp]; simp only [Concurrency.Turnstile2.NPRIO]; omega))
      unfold upto at h0
      rw [hp] at h0
      rw [e, hb]; omega
  · by_cases hmk : m = k
    · subst hmk
      by_cases h5 : (s.cpu m).pc = 5
      · exfalso; revert hm'; step_simp h5 prog_eq; simp [movingW]
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblWin (pc_lt_598 hr m) (by simp [h5])
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, List.all_eq_true] at ho
      have hcpu : (step prog s m v).cpu m = (execInstr s.g (s.cpu m) v ins).2 := by
        rw [step_execOK hi ho.1]; simp only [upd_same]
      rw [hcpu] at hm' ⊢
      have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)
      have hwin : winB (execInstr s.g (s.cpu m) v ins).2.pc = true := by
        have := hm'.1
        simp only [winB, winB0, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq]; omega
      simp only [hwin, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
      obtain ⟨⟨⟨hpcs, dp⟩, dox⟩, dl2⟩ := hq
      rw [exec_frame _ _ _ _ "p" dp]
      have ho' : (s.cpu m).l "o" = w.val + 1 := by
        rw [← exec_frame _ _ _ _ "o" dox]; exact hm'.2.1
      have hl2 : (s.cpu m).l "l2" = l := by
        rw [← exec_frame _ _ _ _ "l2" dl2]; exact hm'.2.2
      have hlts : (step prog s m v).g "lts" = s.g "lts" := lts_step hr m v (by
        simp only [winB0, unlB, rg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hpcs; omega)
      have hpcs' : winB0 (s.cpu m).pc = true ∨ unlB (s.cpu m).pc = true := by
        simpa only [Bool.or_eq_true] using hpcs
      rcases hpcs' with hin | hun
      · -- already in the window: no list changes
        have hpc : (s.cpu m).pc = 224 ∨ (226 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 233) ∨
            (s.cpu m).pc = 443 ∨ (445 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 452) := by
          simpa [winB0, rg, or_assoc] using hin
        have h0 := hA.2 m ⟨by omega, ho', hl2⟩
        have hlv : ∀ i, level (step prog s m v) i = level s i := fun i => by
          rw [level_step hn hr m v, lstep_same m i (by unfold linkM unlinkM; omega)]
        have : upto (step prog s m v) l ((s.cpu m).l "p") = upto s l ((s.cpu m).l "p") := by
          unfold upto
          rw [better_eq_of (congrFun hlts l) (fun j _ => hlv _), congrFun hlts l, hlv]
        omega
      · -- the unlink: the waiter was on a worse level
        have hU : unlinkM (s.cpu m).pc := by
          simpa [unlB, unlinkM, or_assoc] using hun
        obtain ⟨hmH, hon⟩ := move_holds hn hr m (by unfold unlinkM at hU; omega)
        rw [hl2] at hmH
        rw [ho', hl2] at hon
        have hwp : 95 ≤ (s.cpu w).pc := by
          have := (asleep_above hn hr w (by rw [hon]; exact hl)).1; omega
        obtain ⟨a1, a2⟩ := tq_move hn hr m (by unfold unlinkM at hU; omega)
        rw [hl2] at a1
        have hmv := (moveUp_reach hn hr m).mv (by unfold unlinkM at hU; omega)
        rcases on_placed hn hr w hl hon hwp with ⟨q, p0, hP⟩ | ⟨m2, hm2⟩ | ⟨r, hr'⟩
        · have h0 := hA.1 q p0 hP
          obtain ⟨hq, pre0, post0, e0, -⟩ := id hP
          have ekq : (s.cpu m).l "q" = q := Classical.byContradiction fun hne => by
            have hm'' : movingW ((step prog s m v).cpu m) (w.val + 1) l := by rw [hcpu]; exact hm'
            refine moving_not_mem hn (hr.next m v) hm''
              (s.g "lts" l * Concurrency.Turnstile2.NPRIO + q) ?_
            rw [level_step hn hr m v, lstep_unlink_ne hU (by rw [← a1]; omega), e0]; simp
          have hlv : ∀ j, j ≤ (s.cpu m).l "p" →
              level (step prog s m v) (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) =
                level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) := fun j hj => by
            rw [level_step hn hr m v, lstep_unlink_ne hU (by rw [← a1]; omega)]
          have : upto (step prog s m v) l ((s.cpu m).l "p") = upto s l ((s.cpu m).l "p") := by
            unfold upto
            rw [better_eq_of (congrFun hlts l) (fun j hj => hlv j (by omega)), congrFun hlts l,
              hlv _ (Nat.le_refl _)]
          have := upto_le_better s l (p := (s.cpu m).l "p") (q := q) (by omega)
          omega
        · exfalso
          obtain ⟨hm2H, -⟩ := move_holds hn hr m2 (by have := hm2.1; omega)
          rw [hm2.2.2] at hm2H
          have := hI.chains.one m2 m _ hm2H hmH
          subst this
          have := hm2.1; unfold unlinkM at hU; omega
        · exfalso
          have hrH : Holds (s.cpu r) (s.g "cls" l + 1) := by
            rw [← hr'.2.2]; exact relHolds hI (by have := hr'.1; unfold relP; omega)
          have := hI.chains.one r m _ hrH hmH
          subst this
          have := hr'.1; unfold unlinkM at hU; omega
    · rw [step_other k m v hmk] at hm' ⊢
      have h0 := hA.2 m hm'
      obtain ⟨hmH, -⟩ := move_holds hn hr m (by have := hm'.1; omega)
      rw [hm'.2.2] at hmH
      obtain ⟨a1, a2⟩ := tq_move hn hr m (by have := hm'.1; omega)
      rw [hm'.2.2] at a1
      obtain ⟨f1, f2⟩ := lists_frame hn hr v (fun e => hmk e.symm) hmH (by rw [a1]; exact a2)
      have hp := p_lt_move hn hr m (by have := hm'.1; omega)
      have : upto (step prog s k v) l ((s.cpu m).l "p") = upto s l ((s.cpu m).l "p") := by
        unfold upto
        rw [better_eq_of f1 (fun j hj => f2 j (by omega)), f1, f2 _ hp]
      omega

/-! ## Who can take the lock with no further pop -/

/-- A release that holds the gate and must pop before the gate goes
to anyone: from its clear of the owner word, the flag read set, to
its pop (477). -/
def prePop (c : Cpu) : Prop :=
  c.pc = 272 ∨ c.pc = 273 ∨ (c.pc = 274 ∧ c.l "w" ≠ 0) ∨ (282 ≤ c.pc ∧ c.pc ≤ 312) ∨
  c.pc = 461 ∨ c.pc = 462 ∨ (468 ≤ c.pc ∧ c.pc ≤ 477)

/-- No thread but `w` can take `l` before a further pop of `l`: `l`
is owned; or its gate is `w`'s; or its gate's thread is a release
that has yet to pop, or one that has popped `w` itself. -/
def Quiet (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  s.g "owner" l ≠ 0 ∨ s.g "gate" l = w.val + 1 ∨
  ∃ g : Fin n, s.g "gate" l = g.val + 1 ∧
    (prePop (s.cpu g) ∨ poppingW (s.cpu g) (w.val + 1) l ∨ inHand (s.cpu g) (w.val + 1) l)

set_option maxRecDepth 100000 in
private theorem tblOwn : allPcs progL.1 598 (fun p => p == 5 || p == 254 || p == 271)
    (fun _ ins => execOK ins && ins.keepsW "owner") = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem tblPre : allPcs progL.1 598
    (fun p => !(rg 282 306 p || rg 308 311 p || rg 468 476 p))
    (fun p ins => execOK ins && ins.keepsW "gate" &&
      (ins.nextPcs p).all fun q =>
        if rg 282 311 p then rg 282 312 q else rg 468 477 q || q == 479) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem tblPop : allPcs progL.1 598 (fun p => !(rg 478 483 p))
    (fun p ins => execOK ins && ins.keepsW "gate" && ins.def? != some "t" &&
      ins.def? != some "l" && (ins.nextPcs p).all fun q => rg 478 484 q) = true := by
  decide +kernel

/-- No CPU stands at 479: the thread a wake takes is the head of its
list (turnstile2's `dead`, through the view). -/
theorem never_479 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (c : Fin n) :
    (s.cpu c).pc ≠ 479 := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  intro e
  have h65 := (hC2 (aI c)).dead.2.1
  rw [(hR.cpu c).apc, e] at h65
  exact h65 (by decide)

/-- An owner word is cleared by its release's first instruction (271)
only. -/
theorem owner_cleared (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {l : Nat}
    (h : s.g "owner" l ≠ 0) (h' : (step prog s k v).g "owner" l = 0) :
    (s.cpu k).pc = 271 ∧ (s.cpu k).l "l" = l := by
  have hI := inv_reach hr
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert h'; step_simp h5 prog_eq; exact h
  by_cases h254 : (s.cpu k).pc = 254
  · exfalso
    have hself : (s.cpu k).l "self" = k.val + 1 := by
      rw [(hI.cpu k).selfId (by omega), hI.ids k]
    revert h'
    step_simp h254 prog_eq
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · simp only [h0, ↓reduceIte, Store.set_def]
      split
      · rw [hself]; omega
      · exact h
    · simp only [h0, ↓reduceIte]; exact h
  by_cases h271 : (s.cpu k).pc = 271
  · refine ⟨h271, Classical.byContradiction fun el => ?_⟩
    revert h'
    step_simp h271 prog_eq
    have : ¬ l = (s.cpu k).l "l" := fun e => el e.symm
    simp [Store.set_def, this, h]
  · exfalso
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwn hN (by simp [h5, h254, h271])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1] at h'
    exact h (by rw [← congrFun (exec_keepsW ho.2 s.g (s.cpu k) v) l]; exact h')

/-- A waiter that has lost is not in its own enrolment. -/
theorem waits_not_enrol (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hP : WaitsLost s l w) : ¬ (54 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 94) := by
  rcases hP with h | h
  · have := h.2.1; omega
  · rcases gate_back hn hr w l h.2.1 with ho | ⟨-, hh⟩
    · have := h.1; omega
    · unfold holdP at hh; omega

/-- **`Quiet` is kept by every step but a pop of another thread.** -/
theorem quiet_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hl : 1 ≤ l) (hP : WaitsLost s l w) (k : Fin n) (v : Nat)
    (hP' : WaitsLost (step prog s k v) l w) (hQ : Quiet s l w)
    (hnp : ¬ ((s.cpu k).pc = 477 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "t" ≠ w.val + 1)) :
    Quiet (step prog s k v) l w := by
  have hI := inv_reach hr
  have hn8 : n ≤ WS_MAX_CPUS := by unfold WS_MAX_CPUS; unfold MAX_CPUS at hn; exact hn
  by_cases ho' : (step prog s k v).g "owner" l = 0
  rotate_left
  · exact Or.inl ho'
  rcases hP' with hLA' | hH'
  rotate_left
  · exact Or.inr (Or.inl hH'.2.1)
  by_cases hon' : (step prog s k v).g "on" (w.val + 1) = 0
  · rcases waiter_handed n hn8 _ (hr.next k v) w l hLA' hon' with hH | ⟨r, hr1, hr2, -⟩
    · exact Or.inr (Or.inl hH.2.1)
    · exact Or.inr (Or.inr ⟨r, hr2, Or.inr (Or.inr hr1)⟩)
  have honl' : (step prog s k v).g "on" (w.val + 1) = l := by
    have := (asleep_above hn (hr.next k v) w hon').2; rw [this]; exact hLA'.1
  have hw := waits_not_enrol hn hr hP
  have hon : s.g "on" (w.val + 1) = l := by
    rw [← honl']
    refine (on_step hr k v _ (fun h => ?_) (fun h => ?_)).symm
    · have e : k = w := by
        have := h.2; rw [(hI.cpu k).selfId (by omega), hI.ids k] at this
        exact Fin.ext (by omega)
      subst e; omega
    · apply hon'
      have h1 := h.1
      step_simp h1 prog_eq; simp [Store.set_def, h.2]
  have hwp := (asleep_above hn hr w (by rw [hon]; omega)).1
  have hgw : s.g "gate" l ≠ w.val + 1 := fun hg => by
    rcases gate_back hn hr w l hg with ho | ⟨hwl, hh⟩
    · rcases hP with h | h
      · exact not_own_wanted hI w (by omega) (by rw [h.1]; exact ho)
      · have := h.1; omega
    · have h246 : 246 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 250 := by unfold holdP at hh; omega
      have := ((hinv_reach hn hr).cpu w).handOn h246 (by rw [hwl, hg, hI.ids w])
      rw [hI.ids w, hon] at this; omega
  by_cases ho : s.g "owner" l = 0
  rotate_left
  · obtain ⟨h271, hkl⟩ := owner_cleared hr k v ho ho'
    have hown := release_by_owner hr k h271
    have hg : s.g "gate" l = k.val + 1 := by rw [(ginv_reach hr).gz l ho, ← hkl, hown]
    refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
    · step_simp h271 prog_eq; simpa [Store.set_def] using hg
    · step_simp h271 prog_eq; simp [prePop]
  rcases hQ with h | h | ⟨g, hg, hc⟩
  · exact absurd ho h
  · exact absurd h hgw
  by_cases hkg : k = g
  rotate_left
  · refine Or.inr (Or.inr ⟨g, gate_other hr v hg hkg, ?_⟩)
    rw [step_other k g v (fun e => hkg e.symm)]; exact hc
  subst hkg
  obtain ⟨hgl, hhold⟩ : (s.cpu k).l "l" = l ∧ holdP (s.cpu k).pc := by
    rcases gate_back hn hr k l hg with h | h
    · omega
    · exact h
  have hG := (ginv_reach hr).cpu k
  have hH := (hinv_reach hn hr).cpu k
  have hgate : s.g "gate" ((s.cpu k).l "l") = (s.cpu k).id + 1 := by rw [hgl, hg, hI.ids k]
  have hne0 : s.g "gate" ((s.cpu k).l "l") ≠ 0 := by rw [hgate]; omega
  rcases hc with hpre | hpop | hin
  · rcases hpre with h272 | h273 | ⟨h274, hw0⟩ | hr282 | h461 | h462 | hr468
    · refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · step_simp h272 prog_eq; exact hg
      · step_simp h272 prog_eq; simp [prePop]
    · have hwf := waiters_flagged hn hr (w.val + 1) l hon (by omega)
      refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · step_simp h273 prog_eq; exact hg
      · step_simp h273 prog_eq; simp [prePop, upd_apply, hgl, hwf]
    · refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · step_simp h274 prog_eq; exact hg
      · step_simp h274 prog_eq; simp [prePop, hw0]
    · by_cases h307 : (s.cpu k).pc = 307
      · refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
        · step_simp h307 prog_eq; simp [hne0]; exact hg
        · step_simp h307 prog_eq; simp [prePop, hne0]
      by_cases h312 : (s.cpu k).pc = 312
      · have hhg : (s.cpu k).l "hg" ≠ 0 := fun e =>
          hH.slow0 (by omega) e (fun h => by omega) hgate
        refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
        · step_simp h312 prog_eq; exact hg
        · step_simp h312 prog_eq; simp [prePop, hhg]
      obtain ⟨ins, hi, hok⟩ := allPcs_get tblPre (p := (s.cpu k).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      have hr' : rg 282 311 (s.cpu k).pc = true := by simp [rg]; omega
      simp only [hr', ↓reduceIte] at hq
      simp only [rg, Bool.and_eq_true, decide_eq_true_eq] at hq
      refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · rw [step_execOK hi hok.1.1]; dsimp only
        rw [congrFun (exec_keepsW hok.1.2 _ _ _) l]; exact hg
      · rw [step_execOK hi hok.1.1]; simp only [upd_same]
        exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    · refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · step_simp h461 prog_eq; exact hg
      · step_simp h461 prog_eq; simp [prePop]
    · have htq := (no_owe_reach hn hr k (by rw [hgl]; exact hl)).1 h462
        (by rw [hgl]; exact Or.inl ⟨w.val + 1, hon⟩)
      refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · step_simp h462 prog_eq; exact hg
      · step_simp h462 prog_eq; simp [prePop, htq]
    · by_cases h477 : (s.cpu k).pc = 477
      · have ht : (s.cpu k).l "t" = w.val + 1 := Classical.byContradiction fun e =>
          hnp ⟨h477, hgl, e⟩
        refine Or.inr (Or.inr ⟨k, ?_, Or.inr (Or.inl ?_)⟩)
        · step_simp h477 prog_eq; simpa [Store.set_def] using hg
        · step_simp h477 prog_eq; simp [poppingW, ht, hgl]
      obtain ⟨ins, hi, hok⟩ := allPcs_get tblPre (p := (s.cpu k).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      have hr' : rg 282 311 (s.cpu k).pc = false := by simp [rg]; omega
      have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
        rw [step_execOK hi hok.1.1]; simp only [upd_same]
      have h479 := never_479 hn (hr.next k v) k
      rw [hcpu] at h479
      simp only [hr', Bool.false_eq_true, ↓reduceIte] at hq
      simp only [rg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
      refine Or.inr (Or.inr ⟨k, ?_, Or.inl ?_⟩)
      · rw [step_execOK hi hok.1.1]; dsimp only
        rw [congrFun (exec_keepsW hok.1.2 _ _ _) l]; exact hg
      · rw [hcpu]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  · by_cases h484 : (s.cpu k).pc = 484
    · exfalso; apply hon'
      step_simp h484 prog_eq; simp [Store.set_def, hpop.2.1]
    obtain ⟨ins, hi, hok⟩ := allPcs_get tblPop (p := (s.cpu k).pc) (by omega)
      (by have := hpop.1; simp [rg]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hok
    have hq := hok.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    simp only [rg, Bool.and_eq_true, decide_eq_true_eq] at hq
    refine Or.inr (Or.inr ⟨k, ?_, Or.inr (Or.inl ?_)⟩)
    · rw [step_execOK hi hok.1.1.1.1]; dsimp only
      rw [congrFun (exec_keepsW hok.1.1.1.2 _ _ _) l]; exact hg
    · rw [step_execOK hi hok.1.1.1.1]; simp only [upd_same]
      exact ⟨hq, by rw [exec_frame _ _ _ _ "t" hok.1.1.2]; exact hpop.2.1,
        by rw [exec_frame _ _ _ _ "l" hok.1.2]; exact hpop.2.2⟩
  · exfalso
    obtain ⟨hpp, hpt⟩ := inHand_popped hr hin
    obtain ⟨j, -, -, -, h485, -⟩ := popped hn hr k hpp
    have := h485 (by have := hin.1; omega)
    rw [hpt, hon] at this; omega

/-! ## The taking -/

/-- **The owner word after a step does not depend on the choice the
step reads** (`owner_step_any_choice`, owed with W4: `takesOf` of
concurrency/gatelock2_ws.lean reads the step with choice 0). -/
theorem owner_step_any_choice (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (l : Nat) :
    (step prog s k v).g "owner" l = (step prog s k 0).g "owner" l := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · step_simp h5 prog_eq
  by_cases h254 : (s.cpu k).pc = 254
  · step_simp h254 prog_eq
  by_cases h271 : (s.cpu k).pc = 271
  · step_simp h271 prog_eq
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwn hN (by simp [h5, h254, h271])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true] at ho
  rw [step_execOK hi ho.1, step_execOK hi ho.1]
  exact (congrFun (exec_keepsW ho.2 _ _ _) l).trans (congrFun (exec_keepsW ho.2 _ _ _) l).symm

/-- A step after which an owner word names its CPU's thread, and did
not before, is the compare-and-swap of that word (254), by the thread
the lock's gate names, the word free. -/
theorem owner_set (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {l : Nat}
    (h : s.g "owner" l ≠ k.val + 1) (h' : (step prog s k v).g "owner" l = k.val + 1) :
    (s.cpu k).pc = 254 ∧ (s.cpu k).l "l" = l ∧ s.g "owner" l = 0 ∧ s.g "gate" l = k.val + 1 := by
  have hI := inv_reach hr
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert h'; step_simp h5 prog_eq; exact h
  by_cases h271 : (s.cpu k).pc = 271
  · exfalso; revert h'
    step_simp h271 prog_eq
    simp only [Store.set_def]
    split
    · omega
    · exact h
  by_cases h254 : (s.cpu k).pc = 254
  · have hG := ((ginv_reach hr).cpu k).gateH (by omega)
    have hgate := hG.1
    rw [hI.ids k] at hgate
    have hl : (s.cpu k).l "l" = l := Classical.byContradiction fun el => by
      revert h'
      step_simp h254 prog_eq
      have : ¬ l = (s.cpu k).l "l" := fun e => el e.symm
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, this, h]
    have h0 : s.g "owner" l = 0 := Classical.byContradiction fun e0 => by
      revert h'
      step_simp h254 prog_eq
      simp [hl, e0, h]
    exact ⟨h254, hl, h0, by rw [← hl]; exact hgate⟩
  · exfalso
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwn hN (by simp [h5, h254, h271])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1] at h'
    exact h (by rw [← congrFun (exec_keepsW ho.2 s.g (s.cpu k) v) l]; exact h')

/-- A taking by another thread does not happen while `Quiet`. -/
theorem take_not_quiet (hr : Reach prog (init n) s) {l : Nat} {w k : Fin n}
    (ht : takesOf l w s k) : ¬ Quiet s l w := by
  obtain ⟨hkw, h1, h2⟩ := ht
  obtain ⟨hp, -, h0, hg⟩ := owner_set hr k 0 h1 h2
  rintro (h | h | ⟨g, hg', hc⟩)
  · exact h h0
  · rw [hg] at h; exact hkw (Fin.ext (by omega))
  · have e : g = k := Fin.ext (by rw [hg] at hg'; omega)
    subst e
    rcases hc with hc | hc | hc
    · unfold prePop at hc; omega
    · have := hc.1; omega
    · have := hc.1; omega

/-! ## A pop of another thread -/

/-- **A pop of a thread other than the waiter finds the waiter on a
list, and leaves one thread fewer ahead of it.** -/
theorem ahead_pop (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    {a : Nat} (hl : 1 ≤ l) (hP : WaitsLost s l w) (hA : Ahead s l w a) (k : Fin n) (v : Nat)
    (hpop : (s.cpu k).pc = 477 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "t" ≠ w.val + 1) :
    1 ≤ a ∧ Ahead (step prog s k v) l w (a - 1) := by
  have hI := inv_reach hr
  have hn8 : n ≤ WS_MAX_CPUS := by unfold WS_MAX_CPUS; unfold MAX_CPUS at hn; exact hn
  have hw := waits_not_enrol hn hr hP
  have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
    rw [← hpop.2.1]; exact relHolds hI (by unfold relP; omega)
  have hkG : s.g "gate" l = k.val + 1 := by
    have hG := (ginv_reach hr).cpu k
    have := (hG.gateS (by omega) (hG.hgK (by omega))).1
    rw [hpop.2.1, hI.ids k] at this; exact this
  have noMove : ∀ m : Fin n, ¬ movingW (s.cpu m) (w.val + 1) l := fun m hm => by
    obtain ⟨hmH, -⟩ := move_holds hn hr m (by have := hm.1; omega)
    rw [hm.2.2] at hmH
    have := hI.chains.one m k _ hmH hkH
    subst this; have := hm.1; omega
  -- the waiter is on a list
  obtain ⟨q, p0, hP0⟩ : ∃ q p, Placed s l q (w.val + 1) p := by
    by_cases hon : s.g "on" (w.val + 1) = l
    · have hwp := (asleep_above hn hr w (by rw [hon]; omega)).1
      rcases on_placed hn hr w (by omega) hon (by omega) with h | ⟨m, hm⟩ | ⟨r, hr'⟩
      · exact h
      · exact absurd hm (noMove m)
      · exfalso
        have hrH : Holds (s.cpu r) (s.g "cls" l + 1) := by
          rw [← hr'.2.2]; exact relHolds hI (by have := hr'.1; unfold relP; omega)
        have := hI.chains.one r k _ hrH hkH
        subst this; have := hr'.1; omega
    · exfalso
      have hHand : Handed s l w ∨ ∃ r : Fin n, inHand (s.cpu r) (w.val + 1) l ∧
          s.g "gate" l = r.val + 1 ∧ s.g "owner" l = 0 := by
        rcases hP with h | h
        · have hon0 : s.g "on" (w.val + 1) = 0 := Classical.byContradiction fun e => by
            have := (asleep_above hn hr w e).2; rw [h.1] at this; exact hon this
          exact waiter_handed n hn8 s hr w l h hon0
        · exact Or.inl h
      rcases hHand with h | ⟨r, hr1, hr2, -⟩
      · have e : k = w := Fin.ext (by have := h.2.1; rw [hkG] at this; omega)
        subst e; have := h.2.2; omega
      · have e : r = k := Fin.ext (by rw [hkG] at hr2; omega)
        subst e; have := hr1.1; omega
  have h0 := hA.1 q p0 hP0
  have hstep : ∃ p'', Placed (step prog s k v) l q (w.val + 1) p'' ∧
      p'' + better (step prog s k v) l q + 1 ≤ p0 + better s l q := by
    rcases place_step hn hr k v hP0 with ⟨-, -, -, -, ht, -⟩ | ⟨hmv, -⟩ |
      ⟨p'', hP'', hle, hpv, -, -⟩
    · exact absurd ht hpop.2.2
    · have := hmv.1; unfold unlinkM at this; omega
    · refine ⟨p'', hP'', ?_⟩
      rcases hpv ⟨hpop.1, hpop.2.1⟩ with ⟨-, e⟩ | ⟨-, e1, e2, e3⟩ <;> omega
  obtain ⟨p'', hP'', hle⟩ := hstep
  refine ⟨by omega, fun q' p' h' => ?_, fun m hm' => ?_⟩
  · obtain ⟨eq, ep⟩ := placed_unique hn (hr.next k v) h' hP''
    subst eq; subst ep; omega
  · exfalso
    by_cases hmk : m = k
    · subst hmk
      have hp1 := hpop.1
      revert hm'; step_simp hp1 prog_eq; simp [movingW]
    · rw [step_other k m v hmk] at hm'
      exact noMove m hm'

/-! ## A link ahead is an arrival the budget counts -/

set_option maxRecDepth 100000 in
private theorem phiA_stale : ∀ q, q < 598 → (phiA q = 31 ∨ phiA q = 33 ∨ phiA q = 34) →
    q = 92 ∨ q = 94 ∨ q = 95 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem phiM_stale : ∀ q, q < 598 → (phiM q = 118 ∨ phiM q = 120 ∨ phiM q = 121) →
    q = 235 ∨ q = 237 ∨ q = 238 ∨ q = 454 ∨ q = 456 ∨ q = 457 := by decide +kernel

/-- While a step links a thread into lock `l`, a thread on a level of
`l` has that level in its level word: the two stretches where the word
is behind (a block between its link and its store of the word, 92 to
95; a walk between its link and its store, 235 to 238) are under
`l`'s chain, which the linking CPU holds. -/
theorem placed_tpri (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l q p : Nat} {w k : Fin n}
    (hl : l ≠ 0) (hP : Placed s l q (w.val + 1) p)
    (hk : (((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) ∧ (s.cpu k).l "l" = l) ∨
      (linkM (s.cpu k).pc ∧ (s.cpu k).l "l2" = l)) :
    s.g "tpri" (w.val + 1) = q := by
  have hI := inv_reach hr
  obtain ⟨hq, pre, post, e, -⟩ := id hP
  have hmem : w.val + 1 ∈ level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + q) := by
    rw [e]; simp
  have hl0 : s.g "lts" l ≠ 0 := fun h0 => by
    rw [lts0_empty hn hr h0 hq] at hmem; simp at hmem
  have hon := mem_on hn hr hl0 hq hmem
  have hkH : Holds (s.cpu k) (s.g "cls" l + 1) := by
    rcases hk with ⟨hp, hkl⟩ | ⟨hL, hkl⟩
    · rw [← hkl]; exact outHolds hI (by unfold outerP; omega)
    · have := (move_holds hn hr k (by unfold linkM at hL; omega)).1
      rwa [hkl] at this
  have hkpc : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ linkM (s.cpu k).pc := by
    rcases hk with ⟨hp, -⟩ | ⟨hL, -⟩
    · omega
    · exact Or.inr (Or.inr hL)
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hmem2 : w.val + 1 ∈ W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + q) := by
    rw [hR.lts, ← level_view hR hL]; exact hmem
  have hns : ∀ d : Fin (n + n), ¬ Concurrency.Turnstile2.priStale (s2.cpu d) (w.val + 1) := by
    intro d hd
    rcases agent_cases d with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases hd with ⟨hself, hp⟩ | ⟨-, hp⟩
      · have hdself : (s2.cpu (aI j)).id + 1 = w.val + 1 := by
          rw [← hself, (hC2 (aI j)).self (by omega)]
        rw [hT.ids (aI j)] at hdself
        have ej : j = w := Fin.ext (by simp [aI] at hdself; omega)
        subst ej
        rw [(hR.cpu j).apc] at hp
        have hjp := phiA_stale _ (pc_lt_598 hr j) hp
        have hjl : (s.cpu j).l "l" = l := by
          have := (asleep_above hn hr j (by rw [hon]; exact hl)).2
          rw [hon] at this; exact this.symm
        have hjH : Holds (s.cpu j) (s.g "cls" l + 1) := by
          rw [← hjl]; exact outHolds hI (by unfold outerP; omega)
        have := hI.chains.one j k _ hjH hkH
        subst this
        unfold linkM at hkpc; omega
      · rw [(hR.cpu j).apc] at hp
        have := phiA_nomove _ (pc_lt_598 hr j) ⟨by omega, by omega⟩
        exact this
    · rcases hd with ⟨-, hp⟩ | ⟨ht, hp⟩
      · have := phiM_range (s.cpu j).pc; rw [← (hR.cpu j).mpc] at this; omega
      · rw [(hR.cpu j).mpc] at hp
        have hjp := phiM_stale _ (pc_lt_598 hr j) hp
        have hb : bM (s.cpu j).pc = true := by simp [bM, rg]; omega
        have ho : (s.cpu j).l "o" = w.val + 1 := by
          have : (s2.cpu (mI j)).l "t" = (s.cpu j).l "o" := by
            simpa [ρm] using (hR.cpu j).lm "o" (by simp [tracked, trM, hb])
          rw [← this, ht]
        obtain ⟨hjH, hjon⟩ := move_holds hn hr j (by omega)
        rw [ho, hon] at hjon
        rw [← hjon] at hjH
        have := hI.chains.one j k _ hjH hkH
        subst this
        unfold linkM at hkpc; omega
  have := hL.memPri l q (w.val + 1) hq (by rw [hR.lts]; exact hl0) hmem2 hns
  rwa [hR.mem.lw "tpri" (by decide)] at this

/-- A link ahead of a waiter on a list is an arrival the budget
counts. -/
theorem links_arrives (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l q p : Nat}
    {w k : Fin n} (hl : l ≠ 0) (hP : Placed s l q (w.val + 1) p) (hk : linksAt l q s k) :
    arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k := by
  obtain ⟨hkk, hlt⟩ := hk
  rw [placed_tpri hn hr hl hP hkk]
  refine ⟨?_, hlt⟩
  rcases hkk with h | ⟨hL, hl2⟩
  · exact Or.inl h
  · refine Or.inr ⟨hL, hl2, fun ho => ?_⟩
    exact moving_not_placed hn hr (m := k) ⟨by unfold linkM at hL; omega, ho, hl2⟩ l q p hP

/-! ## W4 -/

/-- A waiter that has lost waits on a lock. -/
theorem waits_lock (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hP : WaitsLost s l w) : 1 ≤ l := by
  have hI := inv_reach hr
  rcases hP with h | h
  · rw [← h.1]; exact ((hI.cpu w).lRange (by have := h.2.1; have := h.2.2.1; omega)).1
  · rcases gate_back hn hr w l h.2.1 with ho | ⟨hwl, hh⟩
    · have := h.1; omega
    · rw [← hwl]
      exact ((hI.cpu w).lRange (by have := h.2.2; unfold holdP at hh; omega)).1

/-- The measure W4 descends by: the threads ahead, one more unless
no other thread can take the lock before a further pop, the budget of
arrivals left, and one. -/
def PMeas (l : Nat) (w : Fin n) (A : Nat) (s : Sys n) (r : Nat) : Prop :=
  ∃ a u, Ahead s l w a ∧ (Quiet s l w ∨ u = 1) ∧ a + u + A + 1 ≤ r

theorem passed_ranked (hn : n ≤ MAX_CPUS) (l : Nat) (w : Fin n) (A0 : Nat) :
    PRanked prog (lockPrio l w) A0 (init n) (fun s => WaitsLost s l w) (takesOf l w)
      (PMeas l w) where
  pos := by
    rintro A s r - - ⟨a, u, -, -, h⟩; omega
  step := by
    rintro A A' s r k v hpr hP ⟨a, u, hA, hu, hle⟩ - hnext hP'
    have hr := hpr.reach
    have hl := waits_lock hn hr hP
    have hw := waits_not_enrol hn hr hP
    by_cases hpop : (s.cpu k).pc = 477 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "t" ≠ w.val + 1
    · obtain ⟨h1, hA'⟩ := ahead_pop hn hr hl hP hA k v hpop
      have hna : ¬ arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k := fun h => by
        have := h.1; have := hpop.1; omega
      have eA := hnext.2 hna
      refine ⟨a - 1 + 1 + A' + 1, ⟨a - 1, 1, hA', Or.inr rfl, Nat.le_refl _⟩, by omega,
        fun ht => ?_⟩
      have := (owner_set hr k 0 ht.2.1 ht.2.2).1; have := hpop.1; omega
    · by_cases harr : arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k
      · have eA := hnext.1 harr
        have hA' := ahead_step hn hr (by omega) hw hA k v 1 (fun _ _ _ _ => Nat.le_refl _)
        by_cases hT : takesOf l w s k
        · exfalso
          have := (owner_set hr k 0 hT.2.1 hT.2.2).1
          have := harr.1; omega
        · refine ⟨a + 1 + u + A' + 1, ⟨a + 1, u, hA', ?_, Nat.le_refl _⟩, by omega,
            fun ht => absurd ht hT⟩
          rcases hu with hQ | hu
          · exact Or.inl (quiet_step hn hr hl hP k v hP' hQ hpop)
          · exact Or.inr hu
      · have eA := hnext.2 harr
        have hA' := ahead_step hn hr (by omega) hw hA k v 0 (fun q p hPl hlk =>
          absurd (links_arrives hn hr (by omega) hPl hlk) harr)
        by_cases hT : takesOf l w s k
        · have hu1 : u = 1 := hu.resolve_left (take_not_quiet hr hT)
          have hQ' : Quiet (step prog s k v) l w := Or.inl (by
            rw [owner_step_any_choice hr k v l, hT.2.2]; omega)
          exact ⟨a + 0 + 0 + A' + 1, ⟨a + 0, 0, hA', Or.inl hQ', Nat.le_refl _⟩, by omega,
            fun _ => by omega⟩
        · refine ⟨a + 0 + u + A' + 1, ⟨a + 0, u, hA', ?_, Nat.le_refl _⟩, by omega,
            fun ht => absurd ht hT⟩
          rcases hu with hQ | hu
          · exact Or.inl (quiet_step hn hr hl hP k v hP' hQ hpop)
          · exact Or.inr hu

theorem upto_le_waiters (s : Sys n) (l : Nat) {p : Nat}
    (hp : p < Concurrency.Turnstile2.NPRIO) : upto s l p ≤ (waiters s l).length := by
  have h1 := upto_le_better s l hp
  have h2 : (waiters s l).length = better s l Concurrency.Turnstile2.NPRIO := by
    unfold waiters better
    rw [List.length_flatten, List.map_map]
    rfl
  omega

/-- **W4. While it waits on the queue having lost, others take the
lock at most `R + A + 2` times** (`WaiterPassed` of
concurrency/gatelock2_ws.lean, word for word). -/
theorem waiter_passed (n : Nat) : WaiterPassed n := by
  intro hn8 l w A0 A R s hpr hAL σ c hpaced haw
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  have hr := hpr.reach
  by_cases hP : WaitsLost s l w
  · have hA : Ahead s l w R := by
      refine ⟨hAL.1, fun m hm => ?_⟩
      obtain ⟨-, hon⟩ := move_holds hn hr m (by have := hm.1; omega)
      rw [hm.2.1, hm.2.2] at hon
      have h1 := hAL.2 hon (fun q p => moving_not_placed hn hr hm l q p)
      have h2 := upto_le_waiters s l (p_lt_move hn hr m (by have := hm.1; omega))
      omega
    have := (passed_ranked hn l w A0).bound hpr (r := R + A + 2)
      ⟨R, 1, hA, Or.inr rfl, by omega⟩ hpaced haw
    exact this
  · have := haw.zero_of_done hP; omega

/-- info: 'Concurrency.GateLock2.waiter_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiter_passed
/-- info: 'Concurrency.GateLock2.owner_step_any_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_step_any_choice
/-- info: 'Concurrency.GateLock2.level_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_step
/-- info: 'Concurrency.GateLock2.moveUp_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moveUp_reach

end Concurrency.GateLock2
