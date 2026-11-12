-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w4

/-!
# concurrency/turnstile2_w5.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.5): the wake's writes that change no list.
Proved: 69 (`tprev` of the thread after the gap), 70 (`on` of the
thread unlinked), 72 (the count).

* 72, `cnt[ts] := c - 1`: `cntHigh` closes and the count is the
  lists' total again (`cntHighOK` at 72, `cLoaded71`). No other CPU
  reads this turnstile's count: one in another chain section has
  another lock's turnstile (`tsActive`, `ltsInj`), and one handing
  back a turnstile (pcs 74 to 77) has a count of 0 (`lastOne`), while
  this one is at least 1.
* 70, `on[t] := 0`: `unlinked` closes, and the thread names no lock,
  so `onMem` does not ask of it. The thread is a sleeping CPU's
  (`popSpin`), so no CPU at 18 to 40 reads its `on` as its own; no
  other waker has it (`popU`), and a mover's thread names the mover's
  lock (`onT`), which is not this one.
* 69, `tprev[n] := 0`: `prevStale` closes. The thread after the gap
  is the head of its level now (`gapW`), so the mirror asks 0 of it.

The frame is concurrency/turnstile2_w3.lean's `Inv.frameB`, the
other CPUs' clauses by `CpuOK.sameB2`, `CpuOK.sameB` with what it
asks of the CPU's own thread asked only at the pcs that read it: a
sleeping CPU's thread is the word these steps write.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-- `CpuOK.sameB` with the CPU's own thread's `on`, `tnext` and
`tprev` asked of the step only at the pcs whose clauses read them. -/
theorem CpuOK.sameB2 {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameB g g') (hcur : g' "current" c.id = g "current" c.id)
    (ho : (18 ≤ c.pc ∧ c.pc ≤ 40) → g' "on" (c.id + 1) = g "on" (c.id + 1))
    (hn : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = g "tnext" (c.id + 1))
    (hp : (29 ≤ c.pc ∧ c.pc ≤ 32) → g' "tprev" (c.id + 1) = g "tprev" (c.id + 1))
    (hT : ((60 ≤ c.pc ∧ c.pc ≤ 70) ∨ (98 ≤ c.pc ∧ c.pc ≤ 122)) →
      g' "on" (c.l "t") = g "on" (c.l "t") ∧ g' "tnext" (c.l "t") = g "tnext" (c.l "t") ∧
      g' "tprev" (c.l "t") = g "tprev" (c.l "t"))
    (h99 : c.pc = 100 → g' "tpri" (c.l "t") = g "tpri" (c.l "t"))
    (hm96 : c.pc = 97 → c.l "m" = c.l "l" → g' "on" (c.l "t") = c.l "l")
    (hcnt : (c.pc = 36 ∨ (72 ≤ c.pc ∧ c.pc ≤ 91)) → g' "cnt" (c.l "ts") = g "cnt" (c.l "ts"))
    (hpo : (71 ≤ c.pc ∧ c.pc ≤ 92) → g' "on" (poppedT c) = g "on" (poppedT c)) :
    CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  have a1 : (18 ≤ c.pc ∧ c.pc ≤ 40) → g' "on" (c.id + 1) = c.l "l" := fun hh => by
    rw [ho hh]; exact h.onSelf hh
  have a2 : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → g' "on" (c.l "t") = c.l "l" := fun hh => by
    rw [(hT (Or.inl (by omega))).1]; exact h.onPop hh
  have a4 : (98 ≤ c.pc ∧ c.pc ≤ 122) → g' "on" (c.l "t") = c.l "l" ∧ c.l "t" ≠ 0 := fun hh => by
    rw [(hT (Or.inr hh)).1]; exact h.onT hh
  have a5 : (27 ≤ c.pc ∧ c.pc ≤ 40) → g' "tnext" (c.id + 1) = 0 := fun hh => by
    rw [hn hh]; exact h.tnextSelf hh
  have a6 : (61 ≤ c.pc ∧ c.pc ≤ 63) → g' "tnext" (c.l "t") = c.l "n" := fun hh => by
    rw [(hT (Or.inl (by omega))).2.1]; exact h.nNext hh
  have a7 : ((104 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → g' "tnext" (c.l "t") = c.l "n" :=
    fun hh => by rw [(hT (Or.inr (by omega))).2.1]; exact h.nNext2 hh
  have a8 : (114 ≤ c.pc ∧ c.pc ≤ 119) → g' "tnext" (c.l "t") = 0 := fun hh => by
    rw [(hT (Or.inr (by omega))).2.1]; exact h.tnextT hh
  have a9 : (29 ≤ c.pc ∧ c.pc ≤ 32) → g' "tprev" (c.id + 1) = c.l "tl" := fun hh => by
    rw [hp hh]; exact h.tprevSelf hh
  have a10 : (c.pc = 62 ∨ c.pc = 63) → c.l "pv" = 0 ∧ g' "tprev" (c.l "t") = 0 := fun hh => by
    rw [(hT (Or.inl (by omega))).2.2]; exact h.pv0 hh
  have a11 : (c.pc = 105 ∨ c.pc = 106 ∨ c.pc = 108) → g' "tprev" (c.l "t") = c.l "pv" :=
    fun hh => by rw [(hT (Or.inr (by omega))).2.2]; exact h.pvPrev hh
  have a12 : (116 ≤ c.pc ∧ c.pc ≤ 119) → g' "tprev" (c.l "t") = c.l "tl" := fun hh => by
    rw [(hT (Or.inr (by omega))).2.2]; exact h.tprevT hh
  have a13 : c.pc = 100 → g' "tpri" (c.l "t") = c.l "q" := fun hh => by
    rw [h99 hh]; exact h.qPri hh
  have a14 : c.pc = 36 → g' "cnt" (c.l "ts") = c.l "c" := fun hh => by
    rw [hcnt (Or.inl hh)]; exact h.cLoaded hh
  have a15 : c.pc = 72 → g' "cnt" (c.l "ts") = c.l "c" := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.cLoaded71 hh
  have a16 : c.pc = 73 → g' "cnt" (c.l "ts") + 1 = c.l "c" := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.c72 hh
  have a17 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "cnt" (c.l "ts") = 0 ∧
      ∀ j, j < NPRIO → W (c.l "ts" * NPRIO + j) = [] := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.lastOne hh
  have a18 : (78 ≤ c.pc ∧ c.pc ≤ 91) → 1 ≤ g' "cnt" (c.l "ts") := fun hh => by
    rw [hcnt (Or.inr (by omega))]; exact h.left hh
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [hg.state]; exact h.blockedT hh
  have a19 : (71 ≤ c.pc ∧ c.pc ≤ 92) → g' "on" (poppedT c) = 0 := fun hh => by
    rw [hpo hh]; exact h.onClr hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [hg.head, hg.tail, hg.lts, hg.ts, hg.state, hcur, e]; assumption)

/-! ## The count (pc 72) -/

set_option maxHeartbeats 4000000 in
/-- The store of the count: `cntHigh` closes, the count is the lists'
total again. No other CPU reads this turnstile's count: one in
another chain section has another lock's turnstile, and one handing a
turnstile back has a count of 0, where this one's is at least 1. -/
theorem step_72 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hcl := (hC k).cLoaded71 hp
  have hhigh := hL.cntHighOK k ((s.cpu k).l "l") ⟨rfl, by omega⟩
  rw [hts] at hhigh
  have hc1 : 1 ≤ (s.cpu k).l "c" := by omega
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hown hhigh hg hk
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]), ?_, ?_, ?_,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]), ?_,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    · -- `cntOK`: the waker's lock's count is its total again
      intro l hl hlo hhi
      simp only [hg.lts] at hl ⊢
      by_cases e : s.g "lts" l = (s.cpu k).l "ts"
      · rw [e]; simp [Store.set_def]; omega
      · simp only [Store.set_def, e, and_false, ↓reduceIte]
        refine hL.cntOK l hl (fun c hc => ?_) (fun c hc => ?_)
        · by_cases hck : c = k
          · subst hck; simp [cntLow, hp] at hc
          · exact hlo c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · by_cases hck : c = k
          · subst hck; exact e (by rw [← hc.1]; exact hts)
          · exact hhi c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · intro c l hc
      by_cases hck : c = k
      · subst hck; simp [upd_same, cntLow] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (h.win_unique hC (inCrit_of_cntLow hc) hk hc.1 (hown l e).symm)
        simp only [hg.lts, Store.set_def, hne, and_false, ↓reduceIte]
        exact hL.cntLowOK c l hc
    · intro c l hc
      by_cases hck : c = k
      · subst hck; simp [upd_same, cntHigh, moving] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
          hck (h.win_unique hC (inCrit_of_cntHigh hc) hk hc.1 (hown l e).symm)
        simp only [hg.lts, Store.set_def, hne, and_false, ↓reduceIte]
        exact hL.cntHighOK c l hc
    · intro u hu hw
      have e : u ≠ (s.cpu k).l "ts" := fun e => hu ((s.cpu k).l "l") (hts.trans e.symm)
      have := hL.inactive u hu (fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [sobjWin, hp] at hc
        · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
      simp only [Store.set_def, e, and_false, ↓reduceIte]
      simpa using this
  · intro c hck
    refine (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm) (fun hh => ?_)
      (fun _ => by simp [Store.set_def])
    have hne : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun e => by
      by_cases h73 : 74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77
      · have := ((hC c).lastOne h73).1
        rw [e] at this; omega
      · obtain ⟨htc, htc0⟩ := (hC c).tsActive (by omega)
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk (hown _ (htc.trans e)))
    simp [Store.set_def, hne]

/-! ## The thread unlinked names no lock (pc 70) -/

/-- The thread a waker holds at pcs 64 to 70 is a sleeping CPU's, on
no list, and no other CPU's in a role that reads its `t`. -/
theorem pop_t_other (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k : Fin n}
    (hpk : (s.cpu k).pc = 64 ∨ (66 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 70)) (c : Fin n) (hck : c ≠ k)
    (hpc : (60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) :
    (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
  intro e
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hpop : popping (s.cpu k) := by unfold popping; omega
  have hpt : poppedT (s.cpu k) = (s.cpu k).l "t" := by
    have : ¬ (81 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 89) := by omega
    simp [poppedT, this]
  have hnot := hL.popNot k hpop
  rw [hpt] at hnot
  have honk := (hC k).onPop hpk
  rcases hpc with hpc | hpc
  · by_cases h63 : (s.cpu c).pc ≤ 63
    · obtain ⟨ht0, -, hhd⟩ := (hC c).found ⟨hpc.1, h63⟩
      have := hL.chain (iQ (s.cpu c)); rw [hhd] at this
      exact hnot _ (e ▸ this.head_mem ht0)
    · have hpc' : popping (s.cpu c) := by have := (hC c).dead; unfold popping; omega
      have hpt' : poppedT (s.cpu c) = (s.cpu c).l "t" := by
        have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
        simp [poppedT, this]
      exact hck (hL.popU c k hpc' hpop (by rw [hpt, hpt', e]))
  · have := ((hC c).onT hpc).1
    rw [e, honk] at this
    exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk this.symm)

set_option maxHeartbeats 4000000 in
/-- The exchange on the unlinked thread's `on`: `unlinked` closes and
the thread names no lock. No other CPU reads the word: the thread is
a sleeping CPU's, no other waker's (`popU`), and on no list. -/
theorem step_70 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hpop : popping (s.cpu k) := by unfold popping; omega
  have hpt : poppedT (s.cpu k) = (s.cpu k).l "t" := by simp [poppedT, hp]
  have hnot := hL.popNot k hpop
  rw [hpt] at hnot
  obtain ⟨cw, ecw, hsl⟩ := hL.popSpin k hpop
  rw [hpt] at ecw
  have honk := (hC k).onPop (by omega)
  have hlive : live s ((s.cpu k).l "t") := ⟨cw, ecw, by unfold sleeping at hsl; omega⟩
  have ht0 : (s.cpu k).l "t" ≠ 0 := by omega
  have hnm : ∀ l, ¬ member s W l ((s.cpu k).l "t") := fun l ⟨p, _, hm⟩ => hnot _ hm
  have hoth := fun c hck hpc => pop_t_other h hL hC (k := k) (Or.inr ⟨by omega, by omega⟩) c hck hpc
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "on" ((s.cpu k).l "t") 0) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg hoth hnm hnot
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun l τ hl hm => by
        have : τ ≠ (s.cpu k).l "t" := fun e => hnm l (e ▸ hm)
        simp [Store.set_def, this]), ?_,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun τ hl => by
            have : τ ≠ (s.cpu k).l "t" := fun e => hl (e ▸ hlive)
            simp [Store.set_def, this])
          (by simp [Store.set_def, Ne.symm ht0])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun τ hl => by
            have : τ ≠ (s.cpu k).l "t" := fun e => hl (e ▸ hlive)
            simp [Store.set_def, this])
          (by simp [Store.set_def, Ne.symm ht0])).2⟩
    -- `onMem`: the unlinked thread names no lock; another's word is unchanged
    intro τ hon hu he
    have hτ : τ ≠ (s.cpu k).l "t" := fun e => by subst e; simp [Store.set_def] at hon
    have e : s.g.set "on" ((s.cpu k).l "t") 0 "on" τ = s.g "on" τ := by
      simp [Store.set_def, hτ]
    dsimp only at hon ⊢
    rw [e] at hon ⊢
    obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon
      (fun c hc => by
        by_cases hck : c = k
        · subst hck; exact hτ hc.1.symm
        · exact hu c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
      (fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [enrolling, hp] at hc
        · exact he c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
    have el : ∀ i, s.g.set "on" ((s.cpu k).l "t") 0 "lts" i = s.g "lts" i := hg.lts
    have etp : ∀ i, s.g.set "on" ((s.cpu k).l "t") 0 "tpri" i = s.g "tpri" i := fun i => by
      simp [Store.set_def]
    simp only [member, el, etp]
    simp only [member] at h2
    refine ⟨h1, h2, fun hh => h3 (fun c hc => hh c ?_)⟩
    by_cases hck : c = k
    · subst hck; simp [priStale, hp] at hc
    · simp only [upd_ne _ _ _ _ hck]; exact hc
  · intro c hck
    have hck' : (18 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) → c.val + 1 ≠ (s.cpu k).l "t" :=
      fun hh e => by
        have : c = cw := Fin.ext (by omega)
        subst this; unfold sleeping at hsl; omega
    refine (hC c).sameB2 hg (by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, h.ids c, hck' hh]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, hoth c hck hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => ?_) (fun _ => by simp [Store.set_def]) (fun hh => by
        have hpc : popping (s.cpu c) := by unfold popping; omega
        have hne : poppedT (s.cpu c) ≠ (s.cpu k).l "t" := fun e =>
          hck (hL.popU c k hpc hpop (by rw [e, hpt]))
        simp [Store.set_def, hne])
    have hmon := (hC c).mOn hh hm
    have ht : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => by
      rw [e, honk] at hmon
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk hmon.symm)
    simp [Store.set_def, ht]; exact hmon

/-! ## The back link after the gap (pc 69) -/

set_option maxHeartbeats 4000000 in
/-- The store of `tprev` of the thread after the gap: it is the head
of its level now, and `prevStale` closes. No other CPU reads its back
link: one in another chain section holds another lock's thread, and
the thread's CPU is asleep. -/
theorem step_69 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨hhd, hpv, hq⟩ := (hC k).gapW (by omega)
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  -- the thread after the gap heads the level, a sleeper of the lock
  have hnL : (s.cpu k).l "n" ≠ 0 → ∃ L', W (iQ (s.cpu k)) = (s.cpu k).l "n" :: L' := fun hn0 => by
    have := hL.chain (iQ (s.cpu k)); rw [hhd] at this
    obtain ⟨_, L', e, -, -⟩ := this.uncons hn0; exact ⟨L', e⟩
  have hnm : (s.cpu k).l "n" ≠ 0 → (s.cpu k).l "n" ∈ W (iQ (s.cpu k)) := fun hn0 => by
    obtain ⟨L', e⟩ := hnL hn0; rw [e]; exact List.mem_cons_self
  have hnmem : (s.cpu k).l "n" ≠ 0 → member s W ((s.cpu k).l "l") ((s.cpu k).l "n") :=
    fun hn0 => ⟨_, hq, by rw [hts]; exact hnm hn0⟩
  -- a thread a CPU in another chain section reads is not it
  have hoth : ∀ c, c ≠ k → ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨
      (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) → (s.cpu c).l "t" ≠ (s.cpu k).l "n" := by
    intro c hck hpc e
    rcases hpc with hpc | hpc
    · by_cases h63 : (s.cpu c).pc ≤ 63
      · obtain ⟨ht0, hqc, hhdc⟩ := (hC c).found ⟨hpc.1, h63⟩
        have hm := (hL.chain (iQ (s.cpu c))); rw [hhdc] at hm
        have hm' := hm.head_mem ht0
        rw [e] at hm' ht0
        have hi := hL.disj _ _ _ hm' (hnm ht0)
        have hu := (idx_eq hqc hq hi).1
        obtain ⟨htc, -⟩ := (hC c).tsActive (by omega)
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk (hown _ (htc.trans hu)))
      · have hpc' : popping (s.cpu c) := by have := (hC c).dead; unfold popping; omega
        have hpt' : poppedT (s.cpu c) = (s.cpu c).l "t" := by
          have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
          simp [poppedT, this]
        obtain ⟨c', e', -⟩ := hL.popSpin c hpc'
        have hn0 : (s.cpu k).l "n" ≠ 0 := by rw [← e, ← hpt']; omega
        exact hL.popNot c hpc' _ (by rw [hpt', e]; exact hnm hn0)
    · obtain ⟨hon, ht0⟩ := (hC c).onT hpc
      rw [e] at hon ht0
      have := hL.memOn _ _ (by rw [hts]; exact hts0) (hnmem ht0)
      rw [hon] at this
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk this)
  have hself : ∀ c : Fin n, c ≠ k → (29 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 32) →
      c.val + 1 ≠ (s.cpu k).l "n" := by
    intro c hck hpc e
    have hn0 : (s.cpu k).l "n" ≠ 0 := by omega
    obtain ⟨c0, e0, hl0, ha, -⟩ := hL.mem _ _ (by rw [hts]; exact hts0) (hnmem hn0)
    have : c0 = c := Fin.ext (by omega)
    subst this
    rcases ha with ha | ha
    · exact hck (h.sameLock hC c0 k (inCrit_of_appended ha) hk hl0)
    · unfold sleeping at ha; omega
  step_simp hp prog_eq
  rw [hpv]
  have hg : GSameB s.g (s.g.set "tprev" ((s.cpu k).l "n") 0) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg hoth hself hnmem hnm hnL hown
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]), ?_,
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    -- the mirror: the thread after the gap is the head, its back link 0
    intro i l1 b l2 e hst
    by_cases hb : b = (s.cpu k).l "n"
    · subst hb
      have hb0 : (s.cpu k).l "n" ≠ 0 :=
        (hL.chain i).mem_ne_zero (by rw [e]; simp)
      obtain ⟨L', eL⟩ := hnL hb0
      have hi := hL.disj _ _ _ (by rw [e]; simp) (hnm hb0)
      rw [hi, eL] at e
      have hnd := hL.nodup (iQ (s.cpu k))
      rw [eL] at hnd
      have hl1 : l1 = [] := by
        rcases l1 with _ | ⟨a, l1'⟩
        · rfl
        · simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e'⟩ := e
          rw [List.nodup_cons] at hnd
          exact absurd (by rw [e']; simp) hnd.1
      subst hl1
      simp [Store.set_def]
    · have e' : s.g.set "tprev" ((s.cpu k).l "n") 0 "tprev" b = s.g "tprev" b := by
        simp [Store.set_def, hb]
      dsimp only
      rw [e']
      refine hL.mirror i l1 b l2 e (fun c hc => ?_)
      by_cases hck : c = k
      · subst hck; exact hb hc.2.1.symm
      · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hck
    exact (hC c).sameB2 hg (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, h.ids c, hself c hck hh])
      (fun hh => by simp [Store.set_def, hoth c hck hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_72

/-- info: 'Concurrency.Turnstile2.step_70' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_70

/-- info: 'Concurrency.Turnstile2.step_69' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_69

end Concurrency.Turnstile2
