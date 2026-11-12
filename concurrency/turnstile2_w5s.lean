-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w5

/-!
# concurrency/turnstile2_w5s.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.5): the swap, pcs 87 and 88. A waker whose
woken thread `w` carries the lock's turnstile `ts` gives it the
turnstile `m` of the best sleeper left, its partner `t` (87), and
gives the partner `ts` (88). Between the two stores both name `m` and
nobody `ts` (`swapWin`, `carry0`).

* 87, `ts[w] := m`. That nobody names `ts` after it (`swapFree`, the
  clause T.3b added, made here) is `ownInj`: `w` was the only one
  (`carries`), and a swap under way elsewhere is another waker's, whose
  threads are not `w` (`popU`, `popNot`). That no lock names `m`
  (`no_lock_m`) is `carry` and `ownInj` again: a lock that named it
  would have a carrier naming it besides the partner, which is a
  sleeper of this lock only. So no other lock's carriers change, and
  `w` and `t` are the pair `ownInj` excuses at 88.
* 88, `ts[t] := ts`. The partner, a sleeper of the lock, is its one
  carrier again (`swapFree` at 88 says no other thread names `ts`), and
  `w` keeps `m`, which the partner gave up.

The frame. `ListsOK.congrU` is concurrency/turnstile2_w1.lean's
`ListsOK.congrT` (`ts` and liveness let go) with `swapWin` let go too:
`carry` and `carry0` are asked of the step whole. `CpuOK.sameU` is
`CpuOK.sameP` with what it asks of the CPU's own thread asked at pc 23
alone.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The frame with `ts`, liveness and the swap let go -/

/-- `RolesEqT` less what it says of the swap. -/
structure RolesEqU (c c' : Cpu) : Prop where
  rTailStale : ∀ i, tailStale c i → tailStale c' i
  rPrevStale : ∀ b, prevStale c b → prevStale c' b
  rPriStale  : ∀ τ, priStale c τ → priStale c' τ
  rEnrolling : ∀ τ, enrolling c τ → enrolling c' τ
  rUnlinked  : ∀ τ, unlinked c τ → unlinked c' τ
  rCntLow    : ∀ l, cntLow c' l ↔ cntLow c l
  rCntHigh   : ∀ l, cntHigh c' l ↔ cntHigh c l
  rEmptyWin  : ∀ l, emptyWin c l → emptyWin c' l
  rSobjWin   : ∀ u, sobjWin c u → sobjWin c' u
  rPopping   : popping c' ↔ popping c
  rMoving    : moving c' ↔ moving c
  rPoppedT   : popping c → poppedT c' = poppedT c
  movT      : moving c → c'.l "t" = c.l "t"
  movL      : moving c → c'.l "l" = c.l "l"
  lockL     : (appended c ∨ sleeping c) → c'.l "l" = c.l "l"
  rApp      : appended c' ↔ appended c
  rSleep    : sleeping c' ↔ sleeping c
  pc40      : c'.pc = 40 ↔ c.pc = 40
  live      : 3 ≤ c'.pc ↔ 3 ≤ c.pc

theorem RolesEqU.rfl {c : Cpu} : RolesEqU c c :=
  ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => Iff.rfl,
   fun _ => Iff.rfl, fun _ => id, fun _ => id, Iff.rfl, Iff.rfl, fun _ => Eq.refl _,
   fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

section congrU

variable {s s' : Sys n} {W : Nat → List Nat}

theorem live_congrU (hr : ∀ c, RolesEqU (s.cpu c) (s'.cpu c)) (τ : Nat) :
    live s' τ ↔ live s τ :=
  ⟨fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.1 h⟩, fun ⟨c, e, h⟩ => ⟨c, e, (hr c).live.2 h⟩⟩

/-- `ListsOK.congrT` with the swap let go too: `carry` and `carry0`
are asked of the step whole, and the step writes `ts` alone. -/
theorem ListsOK.congrU (h : ListsOK s W)
    (hgT : GSameT s.g s'.g) (hst : ∀ i, s'.g "state" i = s.g "state" i)
    (hr : ∀ c, RolesEqU (s.cpu c) (s'.cpu c))
    (hCarry : ∀ l, s'.g "lts" l ≠ 0 → (∀ c, ¬ swapWin (s'.cpu c) l) →
      ∃ τ, carrier s' W l τ ∧ ∀ τ', carrier s' W l τ' → τ' = τ)
    (hCarry0 : ∀ c l, s'.g "lts" l ≠ 0 → swapWin (s'.cpu c) l → ∀ τ, ¬ carrier s' W l τ)
    (hInj : ∀ τ τ', live s' τ → live s' τ' → τ ≠ τ' →
      (∀ c, ¬ ((s'.cpu c).pc = 88 ∧ (((s'.cpu c).l "w" = τ ∧ (s'.cpu c).l "t" = τ') ∨
        ((s'.cpu c).l "w" = τ' ∧ (s'.cpu c).l "t" = τ)))) →
      s'.g "ts" τ ≠ s'.g "ts" τ')
    (hLT : ∀ τ, live s' τ → live s' (s'.g "ts" τ))
    (hOD : ∀ τ, ¬ live s τ → s'.g "ts" τ = s.g "ts" τ)
    (hD0 : s'.g "ts" 0 = s.g "ts" 0) : ListsOK s' W where
  chain i := by
    rw [hgT.head]
    exact (h.chain i).congr_on (fun a _ b => by simp only [Nxt, hgT.tnext])
  nodup := h.nodup
  disj := h.disj
  tail i hst' := by
    rw [hgT.tail]; exact h.tail i (fun c hc => hst' c ((hr c).rTailStale i hc))
  mirror i l1 b l2 e hst' := by
    rw [hgT.tprev]; exact h.mirror i l1 b l2 e (fun c hc => hst' c ((hr c).rPrevStale b hc))
  memPri l p τ hp hl hm hst' := by
    rw [hgT.lts] at hl hm; rw [hgT.tpri]
    exact h.memPri l p τ hp hl hm (fun c hc => hst' c ((hr c).rPriStale τ hc))
  memOn l τ hl hm := by
    rw [hgT.lts] at hl; rw [hgT.on]; exact h.memOn l τ hl ((member_congrT hgT l τ).1 hm)
  onMem τ hon hu he := by
    rw [hgT.on] at hon
    obtain ⟨h1, h2, h3⟩ := h.onMem τ hon (fun c hc => hu c ((hr c).rUnlinked τ hc))
      (fun c hc => he c ((hr c).rEnrolling τ hc))
    simp only [hgT.on, hgT.lts, hgT.tpri, member_congrT hgT]
    exact ⟨h1, h2, fun hp => h3 (fun c hc => hp c ((hr c).rPriStale τ hc))⟩
  mem l τ hl hm := by
    rw [hgT.lts] at hl
    obtain ⟨c, e, hll, ha, hb⟩ := h.mem l τ hl ((member_congrT hgT l τ).1 hm)
    refine ⟨c, e, ?_, ?_, ?_⟩
    · rw [(hr c).lockL ha]; exact hll
    · rcases ha with ha | ha
      · exact Or.inl ((hr c).rApp.2 ha)
      · exact Or.inr ((hr c).rSleep.2 ha)
    · intro hh; rw [hst]; refine hb ?_
      rcases hh with hh | hh
      · exact Or.inl ((hr c).pc40.1 hh)
      · exact Or.inr ((hr c).rSleep.1 hh)
  spinMem c hs hb := by
    rw [hst] at hb
    rcases h.spinMem c ((hr c).rSleep.1 hs) hb with h1 | ⟨c', hp, e⟩ | ⟨c', hm, e⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨c', (hr c').rPopping.2 hp, by rw [(hr c').rPoppedT hp]; exact e⟩)
    · exact Or.inr (Or.inr ⟨c', (hr c').rMoving.2 hm, by rw [(hr c').movT hm]; exact e⟩)
  popSpin c hp := by
    have hp' := (hr c).rPopping.1 hp
    obtain ⟨c', e, hs⟩ := h.popSpin c hp'
    exact ⟨c', by rw [(hr c).rPoppedT hp']; exact e, (hr c').rSleep.2 hs⟩
  popNot c hp i := by
    have hp' := (hr c).rPopping.1 hp
    rw [(hr c).rPoppedT hp']; exact h.popNot c hp' i
  popU c c' hp hp' e := by
    have h1 := (hr c).rPopping.1 hp
    have h2 := (hr c').rPopping.1 hp'
    rw [(hr c).rPoppedT h1, (hr c').rPoppedT h2] at e
    exact h.popU c c' h1 h2 e
  movNot c hm i := by
    have hm' := (hr c).rMoving.1 hm
    rw [(hr c).movT hm']; exact h.movNot c hm' i
  movSpin c hm := by
    have hm' := (hr c).rMoving.1 hm
    obtain ⟨hb, c', e, hs, hl⟩ := h.movSpin c hm'
    rw [(hr c).movT hm', hst]
    exact ⟨hb, c', e, (hr c').rSleep.2 hs, ((hr c').lockL (Or.inr hs)).trans (hl.trans ((hr c).movL hm').symm)⟩
  cntOK l hl hlo hhi := by
    rw [hgT.lts] at hl ⊢; rw [hgT.cnt]
    exact h.cntOK l hl (fun c hc => hlo c (((hr c).rCntLow l).2 hc))
      (fun c hc => hhi c (((hr c).rCntHigh l).2 hc))
  cntLowOK c l hc := by
    rw [hgT.lts, hgT.cnt]; exact h.cntLowOK c l (((hr c).rCntLow l).1 hc)
  cntHighOK c l hc := by
    rw [hgT.lts, hgT.cnt]; exact h.cntHighOK c l (((hr c).rCntHigh l).1 hc)
  actNE l hl hw := by
    rw [hgT.lts] at hl ⊢
    exact h.actNE l hl (fun c hc => hw c ((hr c).rEmptyWin l hc))
  carry := hCarry
  carry0 := hCarry0
  sobjOK l hl hw := by
    rw [hgT.lts] at hl hw ⊢; rw [hgT.sobj]
    exact h.sobjOK l hl (fun c hc => hw c ((hr c).rSobjWin _ hc))
  inactive u hu hw := by
    have := h.inactive u (fun l => by rw [← hgT.lts]; exact hu l)
      (fun c hc => hw c ((hr c).rSobjWin u hc))
    simp only [hgT.tail, hgT.cnt, hgT.sobj]; exact this
  ownInj := hInj
  ownLiveT := hLT
  ltsLive l hl := by
    rw [hgT.lts] at hl ⊢; exact (live_congrU hr _).2 (h.ltsLive l hl)
  ltsInj l l' hl e := by
    rw [hgT.lts] at hl e; rw [hgT.lts] at e; exact h.ltsInj l l' hl e
  dead := by simp only [hgT.tnext, hD0, hgT.on]; exact h.dead
  ownDead τ hl := by
    have hl' : ¬ live s τ := fun hh => hl ((live_congrU hr τ).2 hh)
    rw [hOD τ hl', hgT.on]; exact h.ownDead τ hl'
  ltsDead l hl := by rw [hgT.lts]; exact h.ltsDead l hl
  zero := h.zero

end congrU

/-- `CpuOK.sameP` with the CPU's own thread's `ts` asked at pc 23
alone, and `state` unchanged. -/
theorem CpuOK.sameU {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : GSameT g g') (hcur : g' "current" c.id = g "current" c.id)
    (hst : ∀ i, g' "state" i = g "state" i)
    (ht1 : c.pc = 23 → g' "ts" (c.id + 1) = g "ts" (c.id + 1))
    (ht2 : popping c → g' "ts" (poppedT c) = g "ts" (poppedT c))
    (ht3 : (86 ≤ c.pc ∧ c.pc ≤ 88) → g' "ts" (c.l "t") = g "ts" (c.l "t"))
    (ht4 : c.pc = 88 → ∀ τ, g' "ts" τ ≠ c.l "ts") :
    CpuOK g' W c := by
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, hg.head]
  have hbT : popping c → g' "state" (poppedT c) = BLOCKED := fun hh => by
    rw [hst]; exact h.blockedT hh
  have a1 : c.pc = 23 → g' "ts" (c.id + 1) = c.l "ts" ∧ g' "lts" (c.l "l") = 0 := fun hh => by
    rw [ht1 hh, hg.lts]; exact h.tsOwn hh
  have a2 : c.pc = 79 → g' "ts" (c.l "t") = c.l "m" := fun hh => by
    have hp : popping c := by unfold popping; omega
    have e' : poppedT c = c.l "t" := by simp [poppedT, hh]
    have := ht2 hp; rw [e'] at this; rw [this]; exact h.mLoaded hh
  have a3 : (80 ≤ c.pc ∧ c.pc ≤ 87) → g' "ts" (poppedT c) = c.l "ts" := fun hh => by
    rw [ht2 (by unfold popping; omega)]; exact h.carries hh
  have a4 : c.pc = 87 → g' "ts" (c.l "t") = c.l "m" ∧ c.l "m" ≠ c.l "ts" := fun hh => by
    rw [ht3 (by omega)]; exact h.m86 hh
  have a5 : c.pc = 88 → g' "ts" (c.l "w") = c.l "m" ∧ g' "ts" (c.l "t") = c.l "m" := fun hh => by
    have hp : popping c := by unfold popping; omega
    have e' : poppedT c = c.l "w" := by simp [poppedT, hh]
    have := ht2 hp; rw [e'] at this
    rw [this, ht3 (by omega)]; exact h.p87 hh
  have a6 : (74 ≤ c.pc ∧ c.pc ≤ 77) → g' "ts" (c.l "t") = c.l "ts" := fun hh => by
    have hn : ¬ (81 ≤ c.pc ∧ c.pc ≤ 89) := by omega
    have e' : poppedT c = c.l "t" := by simp [poppedT, hn]
    have := ht2 (by unfold popping; omega); rw [e'] at this; rw [this]; exact h.lastKeeps hh
  have hcur' : 1 ≤ c.pc → g' "current" c.id = c.id + 1 := fun hh => by
    rw [hcur]; exact h.cur hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [hg.head, hg.tnext, hg.tail, hg.tprev, hg.tpri, hg.on, hg.lts, hg.cnt,
          hst, e]; assumption)

/-! ## The state at the swap -/

section swap

variable {W : Nat → List Nat}

/-- A CPU at 86 to 88 for a lock whose partner is on a level of
another CPU's turnstile is that CPU: the partner is a sleeper of its
lock only. -/
theorem partner_same (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hk : 78 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 91)
    (hc : 86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 88) {j : Nat} (hj : j < NPRIO)
    (hm : (s.cpu c).l "t" ∈ W ((s.cpu k).l "ts" * NPRIO + j)) : c = k := by
  obtain ⟨-, j', hj', hm'⟩ := (hC c).partner hc
  have hu := (idx_eq hj' hj (hL.disj _ _ _ hm' hm)).1
  obtain ⟨htc, htc0⟩ := (hC c).tsActive (by omega)
  obtain ⟨htk, htk0⟩ := (hC k).tsActive (by omega)
  have hl := hL.ltsInj _ _ (by rw [htc]; exact htc0) (htc.trans (hu.trans htk.symm))
  exact h.sameLock hC c k (by unfold inCrit; omega) (by unfold inCrit; omega) hl

/-- The partner is no CPU's popped thread or blocker, nor a mover's. -/
theorem partner_not_transit (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k : Fin n} (hk : 86 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 88) (c : Fin n) (l : Nat) :
    ¬ transit (s.cpu c) l ((s.cpu k).l "t") := by
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner hk
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hmem : member s W ((s.cpu k).l "l") ((s.cpu k).l "t") := ⟨j, hj, by rw [hts]; exact hm⟩
  rintro ⟨-, ⟨hpc, e⟩ | ⟨hpc, e⟩ | ⟨hmv, e⟩⟩
  · obtain ⟨c0, e0, hl0, ha, -⟩ := hL.mem _ _ (by rw [hts]; exact hts0) hmem
    have hs := (hC c).self (by omega)
    rw [h.ids c] at hs
    have : c0 = c := Fin.ext (by omega)
    subst this
    rcases ha with ha | ha
    · unfold appended at ha; omega
    · unfold sleeping at ha; omega
  · exact hL.popNot c (by unfold popping; omega) _ (by rw [e]; exact hm)
  · exact hL.movNot c hmv _ (by rw [e]; exact hm)

/-- The partner is live. -/
theorem partner_live (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) {k : Fin n}
    (hk : 86 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 88) : live s ((s.cpu k).l "t") := by
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner hk
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨c0, e0, -, ha, -⟩ := hL.mem _ _ (by rw [hts]; exact hts0) ⟨j, hj, by rw [hts]; exact hm⟩
  refine ⟨c0, e0, ?_⟩
  rcases ha with ha | ha
  · unfold appended at ha; omega
  · unfold sleeping at ha; omega

/-- The woken thread, held from 81 to 89 in `w`, is a sleeping CPU's,
on no list, and live. -/
theorem woken_facts (hL : ListsOK s W) {k : Fin n} (hk : 81 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 89) :
    popping (s.cpu k) ∧ poppedT (s.cpu k) = (s.cpu k).l "w" ∧ (∀ i, (s.cpu k).l "w" ∉ W i) ∧
      live s ((s.cpu k).l "w") ∧ ∃ cw : Fin n, cw.val + 1 = (s.cpu k).l "w" ∧ sleeping (s.cpu cw) := by
  have hpop : popping (s.cpu k) := by unfold popping; omega
  have hpt : poppedT (s.cpu k) = (s.cpu k).l "w" := by simp [poppedT, hk]
  obtain ⟨cw, ecw, hsl⟩ := hL.popSpin k hpop
  rw [hpt] at ecw
  refine ⟨hpop, hpt, fun i => hpt ▸ hL.popNot k hpop i, ⟨cw, ecw, ?_⟩, cw, ecw, hsl⟩
  unfold sleeping at hsl; omega

/-- No lock names the partner's turnstile `m` at 87: a lock that did
would have, besides the partner, a carrier naming `m`. -/
theorem no_lock_m (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (hp : (s.cpu k).pc = 87) (l' : Nat) : s.g "lts" l' ≠ (s.cpu k).l "m" := by
  intro e
  obtain ⟨htm, hmts⟩ := (hC k).m86 hp
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have htl := partner_live hL hC (k := k) (by omega)
  have hm0 : (s.cpu k).l "m" ≠ 0 := by
    obtain ⟨c, ec, -⟩ := hL.ownLiveT _ htl; rw [htm] at ec; omega
  have hl0 : s.g "lts" l' ≠ 0 := by rw [e]; exact hm0
  by_cases hsw : ∃ c, swapWin (s.cpu c) l'
  · obtain ⟨c, hcl, hc88⟩ := hsw
    have hf := (hC c).swapFree hc88 ((s.cpu k).l "t")
    have hlts := ((hC c).tsActive (by omega)).1
    rw [hcl] at hlts
    exact hf (htm.trans (e.symm.trans hlts))
  · obtain ⟨τ, ⟨hτ, hτts⟩, -⟩ := hL.carry l' hl0 (fun c hc => hsw ⟨c, hc⟩)
    by_cases hτt : τ = (s.cpu k).l "t"
    · subst hτt
      rcases hτ with ⟨p, hp', hm'⟩ | ⟨c, hc⟩
      · rw [e] at hm'
        have := (idx_eq hp' hj (hL.disj _ _ _ hm' hm)).1
        exact hmts this
      · exact partner_not_transit h hL hC (k := k) (by omega) c l' hc
    · have hτl : live s τ := by
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hL.ownDead τ hn).1
        rw [h0] at hτts; exact hl0 hτts.symm
      refine hL.ownInj τ _ hτl htl hτt (fun c hc => ?_) (hτts.trans (e.trans htm.symm))
      obtain ⟨h88, hc⟩ := hc
      have hck : c ≠ k := fun e' => by rw [e'] at h88; omega
      rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hck (partner_same h hL hC (k := k) (by omega) (by omega) hj (by rw [h2]; exact hm))
      · have hpop : popping (s.cpu c) := by unfold popping; omega
        have : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h88]
        exact hL.popNot c hpop _ (by rw [this, h1]; exact hm)

end swap

/-! ## The woken thread gives up the lock's turnstile (pc 87) -/

set_option hygiene false in
/-- The swapping CPU's roles before and after its step; the others'
are the same. -/
macro "u_roles" : tactic =>
  `(tactic| (intro c
             by_cases hck : c = k
             · rw [hck]
               constructor <;>
                 simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh,
                   emptyWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ,
                   hp, hk1, hk2] <;> omega
             · rw [hcpu c hck]; exact RolesEqU.rfl))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the store `ts[w] := m`. -/
theorem ListsOK.swap1 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 87) (s' : Sys n)
    (hg : ∀ w i, w ≠ "ts" → s'.g w i = s.g w i)
    (hw : s'.g "ts" ((s.cpu k).l "w") = (s.cpu k).l "m")
    (hts' : ∀ τ, τ ≠ (s.cpu k).l "w" → s'.g "ts" τ = s.g "ts" τ)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 88) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have hgT : GSameT s.g s'.g := ⟨fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide)⟩
  have hst : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨htm, hmts⟩ := (hC k).m86 hp
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  have hcar := (hC k).carries (by omega)
  obtain ⟨hpop, hpt, hwn, hwl, cw, ecw, hsl⟩ := woken_facts hL (k := k) (by omega)
  rw [hpt] at hcar
  have htl := partner_live hL hC (k := k) (by omega)
  have hnlm := no_lock_m h hL hC k hp
  have hwt : (s.cpu k).l "t" ≠ (s.cpu k).l "w" := fun e => hwn _ (e ▸ hm)
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  -- nobody but the woken thread names the lock's turnstile
  have hA : ∀ τ, τ ≠ (s.cpu k).l "w" → s.g "ts" τ ≠ (s.cpu k).l "ts" := by
    intro τ hτ e
    by_cases hτl : live s τ
    · refine hL.ownInj _ _ hwl hτl (Ne.symm hτ) (fun c hc => ?_) (hcar.trans e.symm)
      obtain ⟨h88, hc⟩ := hc
      have hck : c ≠ k := fun e' => by rw [e'] at h88; omega
      have hpopc : popping (s.cpu c) := by unfold popping; omega
      have hptc : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h88]
      rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hck (hL.popU c k hpopc hpop (by rw [hptc, hpt, h1]))
      · obtain ⟨-, j', hj', hm'⟩ := (hC c).partner (by omega)
        exact hwn _ (h2 ▸ hm')
    · rw [(hL.ownDead τ hτl).1] at e; exact hts0 e.symm
  have hr : ∀ c, RolesEqU (s.cpu c) (s'.cpu c) := by u_roles
  have hl' : ∀ l, s'.g "lts" l = s.g "lts" l := hgT.lts
  -- another lock's carriers are the same
  have hcarI : ∀ l τ, l ≠ (s.cpu k).l "l" → s.g "lts" l ≠ 0 →
      (carrier s' W l τ ↔ carrier s W l τ) := by
    intro l τ hlk hl0
    have htr : ∀ c, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
      intro c
      by_cases hck : c = k
      · rw [hck]; unfold transit; rw [hk2]
        constructor
        · rintro ⟨e, -⟩; exact absurd e.symm hlk
        · rintro ⟨e, -⟩; exact absurd e.symm hlk
      · rw [hcpu c hck]
    have hte : s'.g "ts" τ = s'.g "lts" l ↔ s.g "ts" τ = s.g "lts" l := by
      rw [hl']
      by_cases hτ : τ = (s.cpu k).l "w"
      · subst hτ
        rw [hw, hcar]
        exact ⟨fun e => absurd e.symm (hnlm l), fun e => absurd (hown l e.symm) hlk⟩
      · rw [hts' τ hτ]
    unfold carrier
    rw [member_congrT hgT, hte]
    simp only [htr]
  -- the partner names `m`, as `w` will; no other thread does
  have hTm : ∀ τ', live s τ' → τ' ≠ (s.cpu k).l "t" → s.g "ts" τ' ≠ (s.cpu k).l "m" := by
    intro τ' hl2 hne e
    refine hL.ownInj _ _ htl hl2 (Ne.symm hne) (fun c hc => ?_) (htm.trans e.symm)
    obtain ⟨h88, hc⟩ := hc
    have hck : c ≠ k := fun e' => by rw [e'] at h88; omega
    rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
    · have hpopc : popping (s.cpu c) := by unfold popping; omega
      have : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h88]
      exact hL.popNot c hpopc _ (by rw [this, h1]; exact hm)
    · exact hck (partner_same h hL hC (k := k) (by omega) (by omega) hj (by rw [h2]; exact hm))
  refine hL.congrU hgT hst hr ?_ ?_ ?_ ?_ ?_ ?_
  · -- `carry`: the lock is in its swap; another lock's carriers are the same
    intro l hl hsw
    rw [hl'] at hl
    have hlk : l ≠ (s.cpu k).l "l" := fun e => hsw k ⟨by rw [hk2, e], hk1⟩
    obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => by
      by_cases hck : c = k
      · rw [hck] at hc; exact absurd hc.2 (by omega)
      · exact hsw c (by rw [hcpu c hck]; exact hc))
    exact ⟨τ, (hcarI l τ hlk hl).2 h1, fun τ' h' => h2 τ' ((hcarI l τ' hlk hl).1 h')⟩
  · -- `carry0`: in the swap nobody names the lock's turnstile
    intro c l hl hsw τ hcar'
    rw [hl'] at hl
    by_cases hck : c = k
    · rw [hck] at hsw
      obtain ⟨hll, -⟩ := hsw
      rw [hk2] at hll
      have e := hcar'.2
      rw [hl', ← hll, hts] at e
      by_cases hτ : τ = (s.cpu k).l "w"
      · subst hτ; rw [hw] at e; exact hmts e
      · rw [hts' τ hτ] at e; exact hA τ hτ e
    · rw [hcpu c hck] at hsw
      have hlk : l ≠ (s.cpu k).l "l" := fun e =>
        hck (h.sameLock hC c k (inCrit_of_swapWin hsw) hk (hsw.1.trans e))
      exact hL.carry0 c l hl hsw τ ((hcarI l τ hlk hl).1 hcar')
  · -- `ownInj`: `w` and the partner are the pair the swap excuses
    intro τ τ' h1 h2 hne hsw
    rw [live_congrU hr] at h1 h2
    by_cases e1 : τ = (s.cpu k).l "w" <;> by_cases e2 : τ' = (s.cpu k).l "w"
    · exact absurd (e1.trans e2.symm) hne
    · subst e1
      rw [hw, hts' τ' e2]
      have : τ' ≠ (s.cpu k).l "t" := fun e => hsw k ⟨hk1, Or.inl ⟨by rw [hk2], by rw [hk2, e]⟩⟩
      exact fun e => hTm τ' h2 this e.symm
    · subst e2
      rw [hw, hts' τ e1]
      have : τ ≠ (s.cpu k).l "t" := fun e => hsw k ⟨hk1, Or.inr ⟨by rw [hk2], by rw [hk2, e]⟩⟩
      exact hTm τ h1 this
    · rw [hts' τ e1, hts' τ' e2]
      refine hL.ownInj τ τ' h1 h2 hne (fun c hc => ?_)
      by_cases hck : c = k
      · rw [hck] at hc; exact absurd hc.1 (by omega)
      · exact hsw c (by rw [hcpu c hck]; exact hc)
  · -- `ownLiveT`: `m` is the partner's, a live thread's
    intro τ hτ
    rw [live_congrU hr] at hτ ⊢
    by_cases e : τ = (s.cpu k).l "w"
    · subst e; rw [hw, ← htm]; exact hL.ownLiveT _ htl
    · rw [hts' τ e]; exact hL.ownLiveT τ hτ
  · intro τ hτ
    exact hts' τ (fun e => hτ (e ▸ hwl))
  · exact hts' 0 (by omega)

/-- Another CPU's clauses after `ts[w] := m`. -/
theorem CpuOK.afterSwap1 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 87) (g' : Store)
    (hg : ∀ w i, w ≠ "ts" → g' w i = s.g w i)
    (hw : g' "ts" ((s.cpu k).l "w") = (s.cpu k).l "m")
    (hts' : ∀ τ, τ ≠ (s.cpu k).l "w" → g' "ts" τ = s.g "ts" τ)
    (c : Fin n) (hck : c ≠ k) : CpuOK g' W (s.cpu c) := by
  have hgT : GSameT s.g g' := ⟨fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide)⟩
  obtain ⟨hpop, hpt, hwn, hwl, cw, ecw, hsl⟩ := woken_facts hL (k := k) (by omega)
  have hnlm := no_lock_m h hL hC k hp
  refine (hC c).sameU hgT (hg _ _ (by decide)) (fun i => hg _ i (by decide)) (fun hh => ?_)
    (fun hh => ?_) (fun hh => ?_) (fun hh τ => ?_)
  · refine hts' _ (fun e => ?_)
    rw [h.ids c] at e
    have : c = cw := Fin.ext (by omega)
    subst this; unfold sleeping at hsl; omega
  · refine hts' _ (fun e => hck (hL.popU c k hh hpop (by rw [e, hpt])))
  · obtain ⟨-, j', hj', hm'⟩ := (hC c).partner hh
    exact hts' _ (fun e => hwn _ (e ▸ hm'))
  · by_cases e : τ = (s.cpu k).l "w"
    · subst e; rw [hw]
      have := ((hC c).tsActive (by omega)).1
      rw [← this]; exact fun e => hnlm _ e.symm
    · rw [hts' τ e]; exact (hC c).swapFree hh τ

set_option maxHeartbeats 4000000 in
/-- The store `ts[w] := m`: the woken thread takes the partner's
turnstile, and nobody names the lock's (`swapFree`). -/
theorem step_87 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) := by
  obtain ⟨htm, hmts⟩ := (hC k).m86 hp
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  obtain ⟨hpop, hpt, hwn, hwl, cw, ecw, hsl⟩ := woken_facts hL (k := k) (by omega)
  have hcar := (hC k).carries (by omega)
  rw [hpt] at hcar
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hwt : (s.cpu k).l "t" ≠ (s.cpu k).l "w" := fun e => hwn _ (e ▸ hm)
  have hA : ∀ τ, τ ≠ (s.cpu k).l "w" → s.g "ts" τ ≠ (s.cpu k).l "ts" := by
    intro τ hτ e
    by_cases hτl : live s τ
    · refine hL.ownInj _ _ hwl hτl (Ne.symm hτ) (fun c hc => ?_) (hcar.trans e.symm)
      obtain ⟨h88, hc⟩ := hc
      have hck : c ≠ k := fun e' => by rw [e'] at h88; omega
      have hpopc : popping (s.cpu c) := by unfold popping; omega
      have hptc : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h88]
      rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hck (hL.popU c k hpopc hpop (by rw [hptc, hpt, h1]))
      · obtain ⟨-, j', hj', hm'⟩ := (hC c).partner (by omega)
        exact hwn _ (h2 ▸ hm')
    · rw [(hL.ownDead τ hτl).1] at e; exact hts0 e.symm
  have hg : ∀ w i, w ≠ "ts" →
      s.g.set "ts" ((s.cpu k).l "w") ((s.cpu k).l "m") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have hw : s.g.set "ts" ((s.cpu k).l "w") ((s.cpu k).l "m") "ts" ((s.cpu k).l "w") =
      (s.cpu k).l "m" := by simp [Store.set_def]
  have hts' : ∀ τ, τ ≠ (s.cpu k).l "w" →
      s.g.set "ts" ((s.cpu k).l "w") ((s.cpu k).l "m") "ts" τ = s.g "ts" τ :=
    fun τ hτ => by simp [Store.set_def, hτ]
  have hA' : ∀ τ, s.g.set "ts" ((s.cpu k).l "w") ((s.cpu k).l "m") "ts" τ ≠ (s.cpu k).l "ts" := by
    intro τ
    by_cases hτ : τ = (s.cpu k).l "w"
    · rw [hτ, hw]; exact hmts
    · rw [hts' τ hτ]; exact hA τ hτ
  have htm' : s.g.set "ts" ((s.cpu k).l "w") ((s.cpu k).l "m") "ts" ((s.cpu k).l "t") =
      (s.cpu k).l "m" := by rw [hts' _ hwt]; exact htm
  step_simp hp prog_eq
  refine Inv.frameL (W := W) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · exact ListsOK.swap1 h hL hC k hp _ hg hw hts' (fun c hck => by simp only [upd_ne _ _ _ _ hck])
      (by simp [hp]) (by simp)
  · clear hA hts' hg
    b_own hp
  · exact CpuOK.afterSwap1 h hL hC k hp _ hg hw hts'

/-! ## The partner takes the lock's turnstile (pc 88) -/

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the store `ts[t] := ts`. -/
theorem ListsOK.swap2 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 88) (s' : Sys n)
    (hg : ∀ w i, w ≠ "ts" → s'.g w i = s.g w i)
    (hT : s'.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts")
    (hts' : ∀ τ, τ ≠ (s.cpu k).l "t" → s'.g "ts" τ = s.g "ts" τ)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 89) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have hgT : GSameT s.g s'.g := ⟨fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide)⟩
  have hst : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  have hfree := (hC k).swapFree hp
  have htl := partner_live hL hC (k := k) (by omega)
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hts0) (hts.trans e.symm)).symm
  have hr : ∀ c, RolesEqU (s.cpu c) (s'.cpu c) := by u_roles
  have hl' : ∀ l, s'.g "lts" l = s.g "lts" l := hgT.lts
  have hmemt : member s W ((s.cpu k).l "l") ((s.cpu k).l "t") := ⟨j, hj, by rw [hts]; exact hm⟩
  -- the partner is a carrier of no other lock
  have hnot : ∀ l, l ≠ (s.cpu k).l "l" → ¬ (member s W l ((s.cpu k).l "t") ∨
      ∃ c, transit (s.cpu c) l ((s.cpu k).l "t")) := by
    intro l hlk hh
    rcases hh with ⟨p, hp', hm'⟩ | ⟨c, hc⟩
    · have hu := (idx_eq hp' hj (hL.disj _ _ _ hm' hm)).1
      exact hlk (hown l hu)
    · exact partner_not_transit h hL hC (k := k) (by omega) c l hc
  have hcarI : ∀ l τ, l ≠ (s.cpu k).l "l" → (carrier s' W l τ ↔ carrier s W l τ) := by
    intro l τ hlk
    have htr : ∀ c, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
      intro c
      by_cases hck : c = k
      · rw [hck]; unfold transit; rw [hk2]
        constructor
        · rintro ⟨e, -⟩; exact absurd e.symm hlk
        · rintro ⟨e, -⟩; exact absurd e.symm hlk
      · rw [hcpu c hck]
    unfold carrier
    rw [member_congrT hgT]
    simp only [htr]
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ
      exact ⟨fun ⟨h1, _⟩ => absurd h1 (hnot l hlk), fun ⟨h1, _⟩ => absurd h1 (hnot l hlk)⟩
    · rw [hts' τ hτ, hl']
  refine hL.congrU hgT hst hr ?_ ?_ ?_ ?_ ?_ ?_
  · -- `carry`: the partner is the lock's one carrier again
    intro l hl hsw
    rw [hl'] at hl
    by_cases hlk : l = (s.cpu k).l "l"
    · subst hlk
      refine ⟨(s.cpu k).l "t", ⟨Or.inl ((member_congrT hgT _ _).2 hmemt), by rw [hT, hl', hts]⟩,
        fun τ' hc' => ?_⟩
      refine Classical.byContradiction fun hne => ?_
      have e := hc'.2
      rw [hts' τ' hne, hl', hts] at e
      exact hfree τ' e
    · obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => by
        by_cases hck : c = k
        · rw [hck] at hc; exact hlk hc.1.symm
        · exact hsw c (by rw [hcpu c hck]; exact hc))
      exact ⟨τ, (hcarI l τ hlk).2 h1, fun τ' h' => h2 τ' ((hcarI l τ' hlk).1 h')⟩
  · intro c l hl hsw τ hcar'
    rw [hl'] at hl
    have hck : c ≠ k := fun e => by rw [e] at hsw; exact absurd hsw.2 (by omega)
    rw [hcpu c hck] at hsw
    have hlk : l ≠ (s.cpu k).l "l" := fun e =>
      hck (h.sameLock hC c k (inCrit_of_swapWin hsw) hk (hsw.1.trans e))
    exact hL.carry0 c l hl hsw τ ((hcarI l τ hlk).1 hcar')
  · -- `ownInj`: nobody else names the lock's turnstile (`swapFree`)
    intro τ τ' h1 h2 hne hsw
    rw [live_congrU hr] at h1 h2
    by_cases e1 : τ = (s.cpu k).l "t" <;> by_cases e2 : τ' = (s.cpu k).l "t"
    · exact absurd (e1.trans e2.symm) hne
    · subst e1; rw [hT, hts' τ' e2]; exact fun e => hfree τ' e.symm
    · subst e2; rw [hT, hts' τ e1]; exact hfree τ
    · rw [hts' τ e1, hts' τ' e2]
      refine hL.ownInj τ τ' h1 h2 hne (fun c hc => ?_)
      by_cases hck : c = k
      · rw [hck] at hc
        rcases hc.2 with ⟨-, e⟩ | ⟨-, e⟩
        · exact e2 e.symm
        · exact e1 e.symm
      · exact hsw c (by rw [hcpu c hck]; exact hc)
  · intro τ hτ
    rw [live_congrU hr] at hτ ⊢
    by_cases e : τ = (s.cpu k).l "t"
    · subst e; rw [hT, ← hts]; exact hL.ltsLive _ (by rw [hts]; exact hts0)
    · rw [hts' τ e]; exact hL.ownLiveT τ hτ
  · intro τ hτ
    exact hts' τ (fun e => hτ (e ▸ htl))
  · exact hts' 0 (fun e => ht0 e.symm)

/-- Another CPU's clauses after `ts[t] := ts`. -/
theorem CpuOK.afterSwap2 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 88) (g' : Store)
    (hg : ∀ w i, w ≠ "ts" → g' w i = s.g w i)
    (hT : g' "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts")
    (hts' : ∀ τ, τ ≠ (s.cpu k).l "t" → g' "ts" τ = s.g "ts" τ)
    (c : Fin n) (hck : c ≠ k) : CpuOK g' W (s.cpu c) := by
  have hgT : GSameT s.g g' := ⟨fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide), fun i => hg _ i (by decide), fun i => hg _ i (by decide),
    fun i => hg _ i (by decide)⟩
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  obtain ⟨c0, e0, hl0, ha0, -⟩ := hL.mem _ _ (by rw [hts]; exact hts0)
    ⟨j, hj, by rw [hts]; exact hm⟩
  refine (hC c).sameU hgT (hg _ _ (by decide)) (fun i => hg _ i (by decide)) (fun hh => ?_)
    (fun hh => ?_) (fun hh => ?_) (fun hh τ => ?_)
  · refine hts' _ (fun e => ?_)
    rw [h.ids c] at e
    have : c = c0 := Fin.ext (by omega)
    subst this
    rcases ha0 with ha0 | ha0
    · unfold appended at ha0; omega
    · unfold sleeping at ha0; omega
  · exact hts' _ (fun e => hL.popNot c hh _ (by rw [e]; exact hm))
  · exact hts' _ (fun e => hck (partner_same h hL hC (k := k) (by omega) hh hj (by rw [e]; exact hm)))
  · by_cases e : τ = (s.cpu k).l "t"
    · subst e; rw [hT]
      exact Ne.symm (other_ts h hL hC hk hts hts0 hck (by omega))
    · rw [hts' τ e]; exact (hC c).swapFree hh τ

set_option maxHeartbeats 4000000 in
/-- The store `ts[t] := ts`: the partner, a sleeper of the lock, names
its turnstile, and the swap's window closes. -/
theorem step_88 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by
  obtain ⟨ht0, j, hj, hm⟩ := (hC k).partner (by omega)
  have hg : ∀ w i, w ≠ "ts" →
      s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "ts") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have hT : s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "ts") "ts" ((s.cpu k).l "t") =
      (s.cpu k).l "ts" := by simp [Store.set_def]
  have hts' : ∀ τ, τ ≠ (s.cpu k).l "t" →
      s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "ts") "ts" τ = s.g "ts" τ :=
    fun τ hτ => by simp [Store.set_def, hτ]
  step_simp hp prog_eq
  refine Inv.frameL (W := W) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · exact ListsOK.swap2 h hL hC k hp _ hg hT hts' (fun c hck => by simp only [upd_ne _ _ _ _ hck])
      (by simp [hp]) (by simp)
  · clear hts' hg
    b_own hp
  · exact CpuOK.afterSwap2 h hL hC k hp _ hg hT hts'

/-! No `sorry` beneath the lemmas. -/

/-- info: 'Concurrency.Turnstile2.no_lock_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lock_m

/-- info: 'Concurrency.Turnstile2.step_87' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_87

/-- info: 'Concurrency.Turnstile2.step_88' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_88

end Concurrency.Turnstile2
