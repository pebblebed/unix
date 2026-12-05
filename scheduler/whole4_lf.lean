-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lr

/-!
# scheduler/whole4_lf.lean

The frame table of the relation R (Linear PEB-1171): the steps of
the loop that R survives with the related state `S` LEFT AS IT IS.
`R_frame` is of a reachable state `x` related to some `S`, and of a
step of the loop at one of 126 of its 284 pcs. It is one case of
the induction that is to show every step keeps R; the other cases
are not here, and NO REACHABLE-STATE THEOREM OF THE LISTS FOLLOWS
FROM THIS FILE.

## What a frame step is

A pc of the loop outside the four stretches and off 25, 31, 274
(scheduler/whole4_lv.lean, `inStep`: there the related state takes
the step too), and not one of the twenty-three BOUNDARY pcs below.
`frame_tbl`, decided of the loop's listing, says of each such pc
and each pc `q` its instruction can go to:

  - every clause of R that speaks at `q` spoke at the pc itself
    (no clause's range is entered), and a waker's or drainer's hand
    held at the pc is still held at `q` (none is left);
  - the instruction is plain, writes none of `current`, `prev`,
    `next` where a clause in range reads it, and assigns none of
    the locals a clause in range reads (`next`; `t`, `old`, `et`,
    `wc`, `bp`).

With scheduler/whole4_lv.lean's `loop_frame_reach` (the view of the
store is unchanged) and whole4_lw.lean's `own_frame` (another CPU's
words are not written), every clause of R reads after the step what
it read before.

## The boundary pcs, left to the cases that follow

    4            `current[me] := self`, the idle thread
                 PROVED: whole4_lb.lean, `R_b4`
    26           the test of the wake's compare-and-swap
                 PROVED: whole4_lb.lean, `R_b26`
    28           `ctxinit` (not a plain instruction)
                 PROVED: whole4_lb.lean, `R_b28`
    30           the base's choice: the seat's is the same choice
                 PROVED: whole4_lk.lean, `R_b30`
    33, 34       to the push or the enqueue; `et := t`
                 PROVED: whole4_lb.lean, `R_b33`, `R_b34`
    38, 39       into the arrival's enqueue
                 PROVED: whole4_le.lean, `R_arrive_enter`
    78           the push: the wake lists gain the thread
                 PROVED: whole4_lg.lean, `R_b78`
    91, 94       a drain takes a thread off its chain; `et := wc`
                 PROVED: whole4_lg.lean, `R_b91`, `R_b94`
    98, 99       into the drain's enqueue
                 PROVED: whole4_le.lean, `R_drain_enter`
    147          `next := NONE`
                 PROVED: whole4_lb.lean, `R_b147`
    152          into the pick, or past it
                 PROVED: whole4_le.lean, `R_pick_enter`
    206          `next := idl`
                 PROVED: whole4_lb.lean, `R_b206`
    210          to the switch, or out with no thread picked
                 PROVED: whole4_lb.lean, `R_b210`
    216          the switch
                 PROVED: whole4_lb.lean, `R_b216`
    227, 230, 275   `current[me] := n`: the seats change places
                 PROVED: whole4_lb.lean, `R_b227`, `R_b230`,
                 `R_b275`
    235, 236     into the yield's enqueue
                 PROVED: whole4_le.lean, `R_yield_enter`

and every pc of the four stretches, and 25, 31 and 274 (PROVED:
whole4_lk.lean, `R_b25`, `R_b31`, `R_b274`). All twenty-three are
proved. The theorem that puts the cases together is not.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The clauses' ranges -/

private def rg (lo hi p : Nat) : Bool := lo ≤ p && p ≤ hi

private def cNCur (p : Nat) : Bool := p ≤ 216 || p == 228 || rg 231 272 p || 276 ≤ p
private def cNPrev (p : Nat) : Bool :=
  rg 217 227 p || p == 229 || p == 230 || p == 273 || p == 274
private def cNDone (p : Nat) : Bool := p == 275
private def cORest (p : Nat) : Bool :=
  p ≤ 39 || rg 74 99 p || rg 134 147 p || p == 228 || p == 271 || p == 272 || 276 ≤ p
private def cONext (p : Nat) : Bool := rg 148 152 p || rg 183 216 p
private def cOPick (p : Nat) : Bool := rg 153 182 p
private def cONew (p : Nat) : Bool := rg 217 227 p || p == 229 || p == 230 || rg 273 275 p
private def cOYield (p : Nat) : Bool := rg 231 236 p
private def cOEnq (p : Nat) : Bool := rg 237 270 p
private def hWon (p : Nat) : Bool := rg 26 30 p
private def hBase (p : Nat) : Bool := p == 31
private def hHand (p : Nat) : Bool := rg 32 39 p || rg 76 78 p
private def hA (p : Nat) : Bool := rg 40 73 p
private def hD94 (p : Nat) : Bool := p == 94
private def hD (p : Nat) : Bool := rg 95 99 p
private def hB (p : Nat) : Bool := rg 100 133 p
private def fT (p : Nat) : Bool := rg 26 39 p
private def fP (p : Nat) : Bool := rg 76 78 p
private def fE (p : Nat) : Bool := rg 95 99 p

private def loopR : List (Nat → Bool) :=
  [cNCur, cNPrev, cNDone, cORest, cONext, cOPick, cONew, cOYield, cOEnq, hA, hB]
private def handR : List (Nat → Bool) := [hWon, hBase, hHand, hD94, hD]
private def fwdR : List (Nat → Bool) := [fT, fP, hD94, fE]
private def HL : List String := ["t", "old", "et", "wc", "bp"]

private def frameChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (loopR ++ handR).all (fun r => !r q || r p) &&
    fwdR.all (fun r => !r p || r q) &&
    (!cNCur q || i.keepsW "current") && (!(cNPrev q || cOYield q) || i.keepsW "prev") &&
    (!cONew q || i.keepsW "next") && (!cONext q || i.def? != some "next") &&
    (!(handR.any (fun r => r q) || fwdR.any (fun r => r p)) ||
      HL.all (fun x => i.def? != some x)) &&
    q != 26)

/-- The loop's boundary pcs off the stretches (the header). -/
def bdry : List Nat :=
  [4, 26, 28, 30, 33, 34, 38, 39, 78, 91, 94, 98, 99, 147, 152, 206, 210, 216, 227, 230, 235,
   236, 275]

/-- A pc whose step R survives with the related state unchanged. -/
def framePc (p : Nat) : Bool := !inStep p && !bdry.contains p

private theorem frame_tbl : allPcs prog 284 (fun p => !framePc p) frameChk = true := by
  decide +kernel

/-- The frame pcs number 126. -/
theorem framePc_count : ((List.range 284).filter framePc).length = 126 := by decide +kernel

/-! ## The frame step -/

/-- `LoopSeats` reads three words of the store, at the CPU's number. -/
theorem LoopSeats.of_g {g g' : Store} {lc N O : Cpu} (h : LoopSeats g lc N O)
    (e1 : g' "current" lc.id = g "current" lc.id) (e2 : g' "prev" lc.id = g "prev" lc.id)
    (e3 : g' "next" lc.id = g "next" lc.id) : LoopSeats g' lc N O :=
  ⟨fun hp => by rw [e1]; exact h.nCur hp, fun hp => by rw [e2]; exact h.nPrev hp, h.nDone,
   h.oRest, h.oNext, h.oPick, fun hp => by rw [e3]; exact h.oNew hp,
   fun hp => by rw [e2]; exact h.oYield hp, h.oEnq, h.oArr, h.oDrn⟩

/-- Unfolds a range to its bounds. -/
local macro "rsimp" : tactic => `(tactic|
  simp only [cNCur, cNPrev, cNDone, cORest, cONext, cOPick, cONew, cOYield, cOEnq, hWon, hBase,
    hHand, hA, hD94, hD, hB, fT, fP, fE, rg, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq])

local macro "rsimp" " at " h:ident : tactic => `(tactic|
  simp only [cNCur, cNPrev, cNDone, cORest, cONext, cOPick, cONew, cOYield, cOEnq, hWon, hBase,
    hHand, hA, hD94, hD, hB, fT, fP, fE, rg, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at $h:ident)

set_option maxHeartbeats 3200000 in
/-- **A frame step of the loop keeps R, the related state as it
was.** -/
theorem R_frame (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : framePc (x.p.cpu k).pc = true) : R Wk { x with p := step prog x.p k v } S := by
  by_cases nbound : ¬ (x.p.cpu k).pc < 284
  · have endPC : prog[(x.p.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact h
  have bound : (x.p.cpu k).pc < 284 := Classical.not_not.1 nbound
  have hfp := hp
  simp only [framePc, Bool.and_eq_true, Bool.not_eq_true'] at hfp
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  have own := own_jreach hr
  obtain ⟨i, hi, chk⟩ := allPcs_get frame_tbl bound (by simp [hp])
  simp only [frameChk, Bool.and_eq_true, List.all_eq_true] at chk
  obtain ⟨pl, hall⟩ := chk
  have hq := hall _ (step_pc_succs (v := v) hi pl)
  obtain ⟨⟨⟨⟨⟨⟨⟨hback, hfwd⟩, kc⟩, kp⟩, kn⟩, dn⟩, dl⟩, q26⟩ := hq
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hl : ∀ y, i.def? ≠ some y →
      ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y hy =>
    step_keeps_local prog x.p k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have backP : ∀ r, r ∈ loopR ++ handR → r ((step prog x.p k v).cpu k).pc = true →
      r (x.p.cpu k).pc = true := fun r hr' hq' => by
    have := hback r hr'; simpa [hq'] using this
  have fwdP : ∀ r, r ∈ fwdR → r (x.p.cpu k).pc = true →
      r ((step prog x.p k v).cpu k).pc = true := fun r hr' hp' => by
    have := hfwd r hr'; simpa [hp'] using this
  have hns : ¬ ((40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 73) ∨
      (100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 133) ∨
      (153 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 182) ∨
      (237 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 270) ∨ (x.p.cpu k).pc = 31) := by
    have := hfp.1
    simp only [inStep, inStretch, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at this
    omega
  have hnb : (x.p.cpu k).pc ≠ 26 ∧ (x.p.cpu k).pc ≠ 94 := by
    have := hfp.2
    constructor <;> intro e <;> rw [e] at this <;> revert this <;> decide
  have hq26 : ((step prog x.p k v).cpu k).pc ≠ 26 := by simpa using q26
  -- the locals a hand reads are kept, entering a hand's range or holding one
  have keepH : (handR.any (fun r => r ((step prog x.p k v).cpu k).pc) ||
      fwdR.any (fun r => r (x.p.cpu k).pc)) = true → ∀ y, y ∈ HL →
      ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun ha y hy => by
    rw [ha] at dl
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, bne_iff_ne, ne_eq] at dl
    exact hl y (dl y hy)
  have inH : ∀ r, r ∈ handR → r ((step prog x.p k v).cpu k).pc = true → ∀ y, y ∈ HL →
      ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun r hr' hq' =>
    keepH (by rw [Bool.or_eq_true]; exact Or.inl (List.any_eq_true.2 ⟨r, hr', hq'⟩))
  have inF : ∀ r, r ∈ fwdR → r (x.p.cpu k).pc = true → ∀ y, y ∈ HL →
      ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun r hr' hp' =>
    keepH (by rw [Bool.or_eq_true]; exact Or.inr (List.any_eq_true.2 ⟨r, hr', hp'⟩))
  -- a hand held after the step was held before it
  have backH : ∀ τ, inWakeHand ((step prog x.p k v).cpu k) τ → inWakeHand (x.p.cpu k) τ := by
    rintro τ (⟨h1, h2, ht, _⟩ | ⟨h1, h2, ht⟩ | ⟨h1, ht⟩ | ⟨h1, h2, ht⟩)
    · by_cases c1 : ((step prog x.p k v).cpu k).pc ≤ 30
      · have e : hWon ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
        have ep := backP hWon (by simp [loopR, handR]) e
        rsimp at ep
        rw [inH hWon (by simp [handR]) e "t" (by simp [HL])] at ht
        exact Or.inl ⟨ep.1, by omega, ht, fun e26 => absurd e26 hnb.1⟩
      · by_cases c2 : ((step prog x.p k v).cpu k).pc = 31
        · have e : hBase ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
          have ep := backP hBase (by simp [loopR, handR]) e
          rsimp at ep
          exact absurd (by omega) hns
        · have e : hHand ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
          have ep := backP hHand (by simp [loopR, handR]) e
          rsimp at ep
          rw [inH hHand (by simp [handR]) e "t" (by simp [HL])] at ht
          rcases ep with ep | ep
          · exact Or.inl ⟨by omega, by omega, ht, fun e26 => absurd e26 hnb.1⟩
          · exact Or.inr (Or.inl ⟨ep.1, ep.2, ht⟩)
    · have e : hHand ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
      have ep := backP hHand (by simp [loopR, handR]) e
      rsimp at ep
      rw [inH hHand (by simp [handR]) e "t" (by simp [HL])] at ht
      rcases ep with ep | ep
      · exact Or.inl ⟨by omega, by omega, ht, fun e26 => absurd e26 hnb.1⟩
      · exact Or.inr (Or.inl ⟨ep.1, ep.2, ht⟩)
    · have e : hD94 ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
      have ep := backP hD94 (by simp [loopR, handR]) e
      rsimp at ep
      exact absurd ep hnb.2
    · have e : hD ((step prog x.p k v).cpu k).pc = true := by rsimp; omega
      have ep := backP hD (by simp [loopR, handR]) e
      rsimp at ep
      rw [inH hD (by simp [handR]) e "et" (by simp [HL])] at ht
      exact Or.inr (Or.inr (Or.inr ⟨ep.1, ep.2, ht⟩))
  have lift : ∀ k' τ, inWakeHand ((step prog x.p k v).cpu k') τ → inWakeHand (x.p.cpu k') τ :=
    fun k' τ hk' => by
      by_cases e : k' = k
      · subst e; exact backH τ hk'
      · rw [step_cpu_other prog x.p k k' v e] at hk'; exact hk'
  refine ⟨h.store.trans (loop_frame_reach hn hr k v hfp.1).symm, h.lend, fun k' => ?_,
    fun k' w => ?_, h.listed, fun w hne => ?_,
    fun k1 k2 w h1 h2 => h.oneHand k1 k2 w (lift _ _ h1) (lift _ _ h2),
    fun w hW k1 hk1 => h.offHand w hW k1 (lift _ _ hk1)⟩
  · -- the two seats of each CPU
    by_cases hk' : k' = k
    · subst hk'
      obtain ⟨b, hb⟩ := h.loop k'
      refine ⟨b, ?_⟩
      show LoopSeats (step prog x.p k' v).g ((step prog x.p k' v).cpu k') _ _
      constructor
      · intro hq'
        have e : cNCur ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cNCur (by simp [loopR]) e
        rsimp at ep
        rw [e] at kc
        rw [hid, hg _ (by simpa using kc)]; exact hb.nCur (by omega)
      · intro hq'
        have e : cNPrev ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cNPrev (by simp [loopR]) e
        rsimp at ep
        rw [e] at kp
        rw [hid, hg _ (by simpa using kp)]; exact hb.nPrev (by omega)
      · intro hq'
        have e : cNDone ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cNDone (by simp [loopR]) e
        rsimp at ep
        exact hb.nDone (by omega)
      · intro hq'
        have e : cORest ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cORest (by simp [loopR]) e
        rsimp at ep
        exact hb.oRest (by omega)
      · intro hq'
        have e : cONext ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cONext (by simp [loopR]) e
        rsimp at ep
        rw [e] at dn
        rw [hid, hl _ (by simpa using dn)]; exact hb.oNext (by omega)
      · intro hq'
        have e : cOPick ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cOPick (by simp [loopR]) e
        rsimp at ep
        exact absurd (by omega) hns
      · intro hq'
        have e : cONew ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cONew (by simp [loopR]) e
        rsimp at ep
        rw [e] at kn
        rw [hid, hg _ (by simpa using kn)]; exact hb.oNew (by omega)
      · intro hq'
        have e : cOYield ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cOYield (by simp [loopR]) e
        rsimp at ep
        have e2 : (cNPrev ((step prog x.p k' v).cpu k').pc ||
            cOYield ((step prog x.p k' v).cpu k').pc) = true := by rw [e]; simp
        rw [e2] at kp
        rw [hid, hg _ (by simpa using kp)]; exact hb.oYield (by omega)
      · intro hq'
        have e : cOEnq ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP cOEnq (by simp [loopR]) e
        rsimp at ep
        exact absurd (by omega) hns
      · intro hq'
        have e : hA ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP hA (by simp [loopR]) e
        rsimp at ep
        exact absurd (by omega) hns
      · intro hq'
        have e : hB ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP hB (by simp [loopR]) e
        rsimp at ep
        exact absurd (by omega) hns
    · obtain ⟨b, hb⟩ := h.loop k'
      refine ⟨b, ?_⟩
      show LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k') _ _
      rw [step_cpu_other prog x.p k k' v hk']
      have ne : (x.p.cpu k').id ≠ k.val := by
        rw [ids k']; exact fun e => hk' (Fin.ext e)
      exact hb.of_g (own_frame ids own k v rfl ne) (own_frame ids own k v rfl ne)
        (own_frame ids own k v rfl ne)
  · -- a waker's or a drainer's hand
    by_cases hk' : k' = k
    · subst hk'
      have hw := h.hands k' w
      show WakeHand ((step prog x.p k' v).cpu k') _ _
      constructor
      · rintro ⟨h1, h2, ht, _⟩
        have e : hWon ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP hWon (by simp [loopR, handR]) e
        rsimp at ep
        rw [inH hWon (by simp [handR]) e "t" (by simp [HL])] at ht
        exact hw.won ⟨ep.1, ep.2, ht, fun e26 => absurd e26 hnb.1⟩
      · rintro ⟨h1, ht⟩
        have e : hBase ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP hBase (by simp [loopR, handR]) e
        rsimp at ep
        exact absurd (by omega) hns
      · rintro ⟨h1, ht⟩
        have e : hHand ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
        have ep := backP hHand (by simp [loopR, handR]) e
        rsimp at ep
        rw [inH hHand (by simp [handR]) e "t" (by simp [HL])] at ht
        exact hw.hand ⟨by omega, ht⟩
      · rintro (⟨h1, ht⟩ | ⟨h1, h2, ht⟩)
        · have e : hD94 ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
          have ep := backP hD94 (by simp [loopR, handR]) e
          rsimp at ep
          exact absurd ep hnb.2
        · have e : hD ((step prog x.p k' v).cpu k').pc = true := by rsimp; omega
          have ep := backP hD (by simp [loopR, handR]) e
          rsimp at ep
          rw [inH hD (by simp [handR]) e "et" (by simp [HL])] at ht
          exact hw.drain (Or.inr ⟨ep.1, ep.2, ht⟩)
    · show WakeHand ((step prog x.p k v).cpu k') _ _
      rw [step_cpu_other prog x.p k k' v hk']; exact h.hands k' w
  · -- a worker's seat off its rest is still in a hand
    rcases h.idleT w hne with ⟨k', hk'⟩ | hW
    · refine Or.inl ⟨k', ?_⟩
      by_cases e' : k' = k
      · subst e'
        show inWakeHand ((step prog x.p k' v).cpu k') _
        rcases hk' with ⟨h1, h2, ht, _⟩ | ⟨h1, h2, ht⟩ | ⟨h1, _⟩ | ⟨h1, h2, ht⟩
        · have e : fT (x.p.cpu k').pc = true := by rsimp; omega
          have eq := fwdP fT (by simp [fwdR]) e
          rsimp at eq
          refine Or.inl ⟨eq.1, eq.2, ?_, fun e26 => absurd e26 hq26⟩
          rw [inF fT (by simp [fwdR]) e "t" (by simp [HL])]; exact ht
        · have e : fP (x.p.cpu k').pc = true := by rsimp; omega
          have eq := fwdP fP (by simp [fwdR]) e
          rsimp at eq
          refine Or.inr (Or.inl ⟨eq.1, eq.2, ?_⟩)
          rw [inF fP (by simp [fwdR]) e "t" (by simp [HL])]; exact ht
        · exact absurd h1 hnb.2
        · have e : fE (x.p.cpu k').pc = true := by rsimp; omega
          have eq := fwdP fE (by simp [fwdR]) e
          rsimp at eq
          refine Or.inr (Or.inr (Or.inr ⟨eq.1, eq.2, ?_⟩))
          rw [inF fE (by simp [fwdR]) e "et" (by simp [HL])]; exact ht
      · show inWakeHand ((step prog x.p k v).cpu k') _
        rw [step_cpu_other prog x.p k k' v e']; exact hk'
    · exact Or.inr hW

/-- info: 'Scheduler.Whole4.R_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_frame

end Scheduler.Whole4
