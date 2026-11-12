-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w6t

/-!
# concurrency/turnstile2_w6l.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.6): the move's link. Pc 117 (the head of an
empty level) or pc 119 (the old tail's link) puts the move's thread
`t` at the end of level `p` of the lock's turnstile; pc 120 writes the
tail word and pc 121 the thread's `tpri`.

The link is concurrency/turnstile2_w4.lean's `ListsOK.link` with the
mover's thread for the blocker's (`ListsOK.linkM`): the witness after
it is `wlink W i t`, the new chain is the one node at 117 (`tl0b`, its
link 0 by `tnextT`) or `append_last` from the old tail at 119
(`tlLastb`), and the back link is the old tail (`tprevT`). The thread
leaves `moving`, `unlinked`, `cntHigh`, `emptyWin` and `transit` and
enters the lock's sleepers, `priStale` and `tailStale`: its level and
the tail are behind until 121 and 120, and the count is the lists'
total again. The carrier it was in transit it is now as a sleeper.

* `step_117` and `step_119` are proved under one hypothesis, `hlk`:
  the thread moved is the thread of a CPU asleep on the mover's lock.
  `mem` asks that of every sleeper, and `Inv` does not give it of a
  thread off the lists: `movSpin` says only that the thread is
  BLOCKED and some CPU's, asleep, not on which lock. Without it a
  state where the moved thread's CPU sleeps on another lock satisfies
  `Inv`, and the link breaks `mem`. The clause owed (the grain did not
  add it, by its rules): in turnstile2_inv.lean's `ListsOK.movSpin`,
  `(s.cpu c').l "l" = (s.cpu c).l "l"` beside `sleeping (s.cpu c')`,
  made at the unlink (106, 108) by `mem` of the thread taken (as
  `ListsOK.cut` makes `movSpin` now) and kept since: a sleeping CPU's
  `l` is not written (`RolesEqB.lockL`) and the mover's is not
  either. concurrency/turnstile2_sim.py's 40 runs keep it in every
  moving state (49988 of them; a wrapper, not yet in `check_inv`).
  With it `hlk` is the clause, and T.7 calls the two with it.
* At 117 the level is empty, so a waker handing back a turnstile (74
  to 77, all its levels empty) may have the mover's; `no_last_tsM`
  says it has not, as `no_last_ts` does for the block: the lock's one
  carrier would be the thread moved, and the woken thread names the
  same turnstile, which `ownInj` forbids (they differ: the woken one's
  `on` is 0, `onClr`, the moved one's the lock, `onT`).
* `step_120` and `step_121` are proved.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Whose the moved thread is not -/

section who

variable {W : Nat → List Nat}

/-- A thread a waker has unlinked is not the thread a mover holds:
the waker's names its lock until 70 and no lock after, the mover's
names the mover's lock. -/
theorem popped_not_moved (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hpc : 98 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 122) (hp : popping (s.cpu c)) :
    poppedT (s.cpu c) ≠ (s.cpu k).l "t" := by
  intro e
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have honk := ((hC k).onT hpc).1
  have hl1 := ((hC k).lRange (by omega)).1
  by_cases h70 : (s.cpu c).pc ≤ 70
  · have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by
      have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
      simp [poppedT, this]
    have hon := (hC c).onPop (by unfold popping at hp; omega)
    rw [← hpt, e, honk] at hon
    have := h.sameLock hC c k (inCrit_of_popping hp) hk hon.symm
    subst this; unfold popping at hp; omega
  · have hon := (hC c).onClr (by unfold popping at hp; omega)
    rw [e, honk] at hon; omega

/-- A thread one mover holds is not another's. -/
theorem moved_not_moved (h : Inv s) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hpc : 98 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 122) (hck : c ≠ k)
    (hm : moving (s.cpu c)) : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
  intro e
  have hon := ((hC c).onT (by unfold moving at hm; omega)).1
  rw [e, ((hC k).onT hpc).1] at hon
  exact hck (h.sameLock hC c k (inCrit_of_moving hm) (by unfold inCrit; omega) hon.symm)

end who

/-- No CPU handing back a turnstile (pcs 74 to 77) has the turnstile of
a mover at 117. If it had, the lock's levels would be empty
(`lastOne`), and no other CPU is in the lock's section, so the lock's
one carrier (`carry`) is the thread moved; the woken thread names the
same turnstile (`lastKeeps`), and the two are live, distinct and in
no swap, which `ownInj` forbids. -/
theorem no_last_tsM (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 117) :
    ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
  intro c hc e
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hmv : moving (s.cpu k) := by unfold moving; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hsw : ∀ c', ¬ swapWin (s.cpu c') ((s.cpu k).l "l") := fun c' ⟨hl, h87⟩ => by
    have := h.sameLock hC c' k (by unfold inCrit; omega) hkin hl
    subst this; omega
  obtain ⟨τ, ⟨hτm, hτts⟩, -⟩ := hL.carry _ (by rw [hts]; exact hT0) hsw
  -- the carrier is the thread moved
  have hτ : τ = (s.cpu k).l "t" := by
    rcases hτm with ⟨p, hp', hm⟩ | ⟨c'', hl, hwin⟩
    · rw [hts, ← e, ((hC c).lastOne hc).2 p hp'] at hm; simp at hm
    · have hin : inCrit (s.cpu c'') := by unfold inCrit; unfold moving at hwin; omega
      have := h.sameLock hC c'' k hin hkin hl
      subst this
      rcases hwin with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨-, hw⟩
      · omega
      · omega
      · exact hw.symm
  subst hτ
  -- the woken thread is another CPU's, asleep
  have hpop : popping (s.cpu c) := by unfold popping; omega
  have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by
    have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
    simp [poppedT, this]
  obtain ⟨cw, ecw, hsl⟩ := hL.popSpin c hpop
  rw [hpt] at ecw
  have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
    rw [← hpt]; exact popped_not_moved h hL hC (by omega) hpop
  have hlw : live s ((s.cpu c).l "t") := ⟨cw, ecw, by unfold sleeping at hsl; omega⟩
  obtain ⟨-, cm, ecm, hslm⟩ := hL.movSpin k hmv
  have hlk : live s ((s.cpu k).l "t") := ⟨cm, ecm, by unfold sleeping at hslm; omega⟩
  refine hL.ownInj _ _ hlw hlk hne (fun c3 ⟨h87, hsw3⟩ => ?_)
    (((hC c).lastKeeps hc).trans (e.trans (hts.symm.trans hτts.symm)))
  rcases hsw3 with ⟨-, ht3⟩ | ⟨hw3, -⟩
  · -- the swap's partner is on a list, and the thread moved is not
    obtain ⟨-, j, -, hm⟩ := (hC c3).partner (by omega)
    rw [ht3] at hm
    exact hL.movNot k hmv _ hm
  · -- the swap's woken thread is a waker's, and the thread moved is not
    have hpop3 : popping (s.cpu c3) := by unfold popping; omega
    have : poppedT (s.cpu c3) = (s.cpu c3).l "w" := by simp [poppedT, h87]
    exact popped_not_moved h hL hC (k := k) (by omega) hpop3 (by rw [this, hw3])

/-! ## The lists after the move's link -/

section linkM

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the mover plays neither before nor after its link is the
same of every CPU. -/
macro "l_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the link at 117 or 119, with the thread moved
appended to its new level, given that the thread's CPU sleeps on the
mover's lock (`hlk`, the clause owed: this file's header). The step
gives the new chain of the level (`hch`) and says it changes `head`
only there and `tnext` only off the other lists. -/
theorem ListsOK.linkM (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119)
    (hlk : ∀ c0 : Fin n, c0.val + 1 = (s.cpu k).l "t" → sleeping (s.cpu c0) →
      (s.cpu c0).l "l" = (s.cpu k).l "l")
    (s' : Sys n)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → s'.g w i = s.g w i)
    (hhd : ∀ i, i ≠ iP (s.cpu k) → s'.g "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iP (s.cpu k)) → s'.g "tnext" a = s.g "tnext" a)
    (hn0 : s'.g "tnext" 0 = 0)
    (hch : Chain (Nxt s'.g) (s'.g "head" (iP (s.cpu k))) (W (iP (s.cpu k)) ++ [(s.cpu k).l "t"]))
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = (s.cpu k).pc + 1) (hk2 : (s'.cpu k).l = (s.cpu k).l) :
    ListsOK s' (wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) := by
  -- the words
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => hg _ i (by decide) (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide) (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide) (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide) (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide) (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide) (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide) (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide) (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide) (by decide)
  -- the state at the link
  have hpc : 117 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 119 := by omega
  have hmv : moving (s.cpu k) := by unfold moving; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  obtain ⟨honk, ht0⟩ := (hC k).onT (by omega)
  have hnl := hL.movNot k hmv
  obtain ⟨hblk, c0, e0, hsl0⟩ := hL.movSpin k hmv
  have hl0 := hlk c0 e0 hsl0
  have hc0k : c0 ≠ k := by intro e; rw [e] at hsl0; unfold sleeping at hsl0; omega
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hsame : ∀ c, inCrit (s.cpu c) → (s.cpu c).l "l" = (s.cpu k).l "l" → c = k :=
    fun c hc e => h.sameLock hC c k hc hkin e
  have hown : ∀ l, s.g "lts" l = (s.cpu k).l "ts" → l = (s.cpu k).l "l" := fun l e =>
    (hL.ltsInj _ _ (by rw [hts]; exact hT0) (hts.trans e.symm)).symm
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  have hpnm : ∀ c, popping (s.cpu c) → poppedT (s.cpu c) ≠ (s.cpu k).l "t" :=
    fun c hp' => popped_not_moved h hL hC (by omega) hp'
  have hmnm : ∀ c, c ≠ k → moving (s.cpu c) → (s.cpu c).l "t" ≠ (s.cpu k).l "t" :=
    fun c hck hm => moved_not_moved h hC (by omega) hck hm
  -- membership: the thread moved joins its lock's sleepers
  have hmem : ∀ l τ, member s' (wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) l τ ↔
      member s W l τ ∨ (l = (s.cpu k).l "l" ∧ τ = (s.cpu k).l "t") := by
    intro l τ
    unfold member
    rw [el]
    constructor
    · rintro ⟨p, hp', hm⟩
      rcases mem_wlink.1 hm with hm | ⟨e, e'⟩
      · exact Or.inl ⟨p, hp', hm⟩
      · rw [hI] at e
        exact Or.inr ⟨hown l (idx_eq hp' hpr e).1, e'⟩
    · rintro (⟨p, hp', hm⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p, hp', mem_wlink.2 (Or.inl hm)⟩
      · exact ⟨_, hpr, mem_wlink.2 (Or.inr ⟨by rw [hts, hI], rfl⟩)⟩
  -- the roles
  have rTail : ∀ c i, tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rTailK : tailStale (s'.cpu k) (iP (s.cpu k)) := by
    unfold tailStale iP; rw [hk2]; left; exact ⟨rfl, by omega⟩
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by l_role prevStale
  have rPri : ∀ c τ, priStale (s.cpu c) τ → priStale (s'.cpu c) τ := by
    intro c τ hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold priStale at hc; omega
    · rw [hcpu c hck]; exact hc
  have rPriK : priStale (s'.cpu k) ((s.cpu k).l "t") := by
    unfold priStale; rw [hk2]; right; exact ⟨rfl, by omega⟩
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by l_role enrolling
  have rUnl : ∀ c τ, unlinked (s.cpu c) τ → τ ≠ (s.cpu k).l "t" → unlinked (s'.cpu c) τ := by
    intro c τ hc hτ
    by_cases hck : c = k
    · rw [hck] at hc; exact absurd hc.1.symm hτ
    · rw [hcpu c hck]; exact hc
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by l_role cntLow
  have rHigh : ∀ c l, cntHigh (s.cpu c) l → l ≠ (s.cpu k).l "l" → cntHigh (s'.cpu c) l := by
    intro c l hc hl
    by_cases hck : c = k
    · rw [hck] at hc; exact absurd hc.1.symm hl
    · rw [hcpu c hck]; exact hc
  have rHigh' : ∀ c l, cntHigh (s'.cpu c) l → cntHigh (s.cpu c) l := by
    intro c l hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntHigh moving at hc; rw [hk2, hk1] at hc; omega
    · rw [hcpu c hck] at hc; exact hc
  have rEmpty : ∀ c l, emptyWin (s.cpu c) l → l ≠ (s.cpu k).l "l" → emptyWin (s'.cpu c) l := by
    intro c l hc hl
    by_cases hck : c = k
    · rw [hck] at hc; exact absurd hc.1.symm hl
    · rw [hcpu c hck]; exact hc
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by l_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by l_role sobjWin
  have htrK : transit (s.cpu k) ((s.cpu k).l "l") ((s.cpu k).l "t") := by
    unfold transit; exact ⟨rfl, Or.inr (Or.inr ⟨hmv, rfl⟩)⟩
  have trK : ∀ l τ, transit (s.cpu k) l τ → l = (s.cpu k).l "l" ∧ τ = (s.cpu k).l "t" := by
    intro l τ htr
    unfold transit at htr
    obtain ⟨e, htr⟩ := htr
    rcases htr with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, e'⟩
    · omega
    · omega
    · exact ⟨e.symm, e'.symm⟩
  have ntrK : ∀ l τ, ¬ transit (s'.cpu k) l τ := by
    intro l τ htr
    unfold transit moving at htr
    obtain ⟨-, htr⟩ := htr
    rw [hk1] at htr
    rcases htr with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  have rPop : ∀ c, popping (s'.cpu c) ∨ sleeping (s'.cpu c) ∨
      (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping sleeping at hc; rw [hk1] at hc; omega
    · exact hcpu c hck
  have rPop' : ∀ c, popping (s.cpu c) ∨ sleeping (s.cpu c) ∨
      (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping sleeping at hc; omega
    · exact hcpu c hck
  have rMov : ∀ c, moving (s'.cpu c) → c ≠ k ∧ s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold moving at hc; rw [hk1] at hc; omega
    · exact ⟨hck, hcpu c hck⟩
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; rw [hck] at hc; omega
      · rw [hcpu c hck]; exact hc
  have hcar : ∀ l τ, carrier s' (wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) l τ ↔
      carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      rcases h1 with (hm | ⟨rfl, rfl⟩) | ⟨c, hc⟩
      · exact Or.inl hm
      · exact Or.inr ⟨k, htrK⟩
      · by_cases hck : c = k
        · rw [hck] at hc; exact absurd hc (ntrK _ _)
        · rw [hcpu c hck] at hc; exact Or.inr ⟨c, hc⟩
    · rintro ⟨h1, e⟩
      refine ⟨?_, e⟩
      rcases h1 with hm | ⟨c, hc⟩
      · exact Or.inl (Or.inl hm)
      · by_cases hck : c = k
        · rw [hck] at hc; obtain ⟨rfl, rfl⟩ := trK _ _ hc; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨c, by rw [hcpu c hck]; exact hc⟩
  have hlowL : ∀ c, ¬ cntLow (s.cpu c) ((s.cpu k).l "l") := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold cntLow at hc; omega
    · exact hck (hsame c (inCrit_of_cntLow hc) hc.1)
  have hhighL : ∀ c, c ≠ k → ¬ cntHigh (s.cpu c) ((s.cpu k).l "l") := by
    intro c hck hc
    exact hck (hsame c (inCrit_of_cntHigh hc) hc.1)
  have hhighK : cntHigh (s.cpu k) ((s.cpu k).l "l") := by
    unfold cntHigh; exact ⟨rfl, Or.inr (Or.inr hmv)⟩
  exact {
    chain := fun i => by
      by_cases e : i = iP (s.cpu k)
      · rw [e, wlink_self]; exact hch
      · rw [wlink_ne e, hhd i e]
        exact (hL.chain i).congr_on (fun a ha b => by
          have : a ∉ W (iP (s.cpu k)) := fun ha' => e (hL.disj _ _ _ ha ha')
          simp only [Nxt, htn a this])
    nodup := fun i => by
      by_cases e : i = iP (s.cpu k)
      · rw [e, wlink_self]; exact nodup_snoc (hnl _) (hL.nodup _)
      · rw [wlink_ne e]; exact hL.nodup i
    disj := fun i i' τ h1 h2 => by
      rcases mem_wlink.1 h1 with h1 | ⟨e1, e1'⟩ <;> rcases mem_wlink.1 h2 with h2 | ⟨e2, e2'⟩
      · exact hL.disj i i' τ h1 h2
      · exact absurd (e2' ▸ h1) (hnl i)
      · exact absurd (e1' ▸ h2) (hnl i')
      · exact e1.trans e2.symm
    tail := fun i hst => by
      rw [et]
      by_cases e : i = iP (s.cpu k)
      · exact (hst k (by rw [e]; exact rTailK)).elim
      · rw [wlink_ne e]; exact hL.tail i (fun c hc => hst c (rTail c i hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]
      by_cases ei : i = iP (s.cpu k)
      · rw [ei, wlink_self] at e
        rcases split_last e.symm with ⟨rfl, rfl, -⟩ | ⟨l2', -, e'⟩
        · rw [(hC k).tprevT (by omega)]
          rcases hp with hp | hp
          · obtain ⟨h0, hw⟩ := (hC k).tl0b hp; rw [h0, hw]; rfl
          · obtain ⟨-, hw⟩ := (hC k).tlLastb hp; rw [hw]; rfl
        · exact hL.mirror _ l1 b l2' e' (fun c hc => hst c ((rPrev c b).2 hc))
      · rw [wlink_ne ei] at e
        exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      rcases mem_wlink.1 hm with hm | ⟨-, rfl⟩
      · exact hL.memPri l p τ hp' hl hm (fun c hc => hst c (rPri c τ hc))
      · exact (hst k rPriK).elim
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]
      rcases (hmem l τ).1 hm with hm | ⟨rfl, rfl⟩
      · exact hL.memOn l τ hl hm
      · exact honk
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      by_cases ex : τ = (s.cpu k).l "t"
      · subst ex
        rw [honk, el, hts]
        exact ⟨hT0, (hmem _ _).2 (Or.inr ⟨rfl, rfl⟩), fun hh => (hh k rPriK).elim⟩
      · have hu' : ∀ c, ¬ unlinked (s.cpu c) τ := fun c hc => hu c (rUnl c τ hc ex)
        have he' : ∀ c, ¬ enrolling (s.cpu c) τ := fun c hc => he c ((rEnr c τ).2 hc)
        obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon hu' he'
        rw [el, eq]
        refine ⟨h1, (hmem _ _).2 (Or.inl h2), fun hh => ?_⟩
        obtain ⟨h4, h5⟩ := h3 (fun c hc => hh c (rPri c τ hc))
        exact ⟨h4, mem_wlink.2 (Or.inl h5)⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      rcases (hmem l τ).1 hm with hm | ⟨rfl, rfl⟩
      · obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl hm
        have hck : s'.cpu c = s.cpu c := by
          by_cases hck : c = k
          · rw [hck] at ha; unfold appended sleeping at ha; omega
          · exact hcpu c hck
        refine ⟨c, ec', by rw [hck]; exact hll, by rw [hck]; exact ha, ?_⟩
        rw [hck, est]; exact hb
      · refine ⟨c0, e0, by rw [hcpu c0 hc0k]; exact hl0, by rw [hcpu c0 hc0k]; exact Or.inr hsl0,
          fun _ => by rw [est]; exact hblk⟩
    spinMem := fun c hs hb => by
      have q := rPop c (Or.inr (Or.inl hs))
      rw [q] at hs; rw [est] at hb
      rcases hL.spinMem c hs hb with ⟨i, hi⟩ | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl ⟨i, mem_wlink.2 (Or.inl hi)⟩
      · have q := rPop' c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [q]; exact hp', by rw [q]; exact e⟩)
      · by_cases hck : c' = k
        · subst hck
          exact Or.inl ⟨iP (s.cpu c'), mem_wlink.2 (Or.inr ⟨rfl, e.symm⟩)⟩
        · exact Or.inr (Or.inr ⟨c', by rw [hcpu c' hck]; exact hm, by rw [hcpu c' hck]; exact e⟩)
    popSpin := fun c hpp => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
      exact ⟨c', e, by rw [rPop' c' (Or.inr (Or.inl hs))]; exact hs⟩
    popNot := fun c hpp i => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      intro hm
      rcases mem_wlink.1 hm with hm | ⟨-, e⟩
      · exact hL.popNot c hpp i hm
      · exact hpnm c hpp e
    popU := fun c c' h1 h2 e => by
      have q1 := rPop c (Or.inl h1)
      have q2 := rPop c' (Or.inl h2)
      rw [q1] at h1 e; rw [q2] at h2 e
      exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      obtain ⟨hck, q⟩ := rMov c hm
      rw [q] at hm ⊢
      intro hm'
      rcases mem_wlink.1 hm' with hm' | ⟨-, e⟩
      · exact hL.movNot c hm i hm'
      · exact hmnm c hck hm e
    movSpin := fun c hm => by
      obtain ⟨hck, q⟩ := rMov c hm
      rw [q] at hm ⊢
      obtain ⟨hb, c', e, hs⟩ := hL.movSpin c hm
      rw [est]
      exact ⟨hb, c', e, by rw [rPop' c' (Or.inr (Or.inl hs))]; exact hs⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      by_cases e : l = (s.cpu k).l "l"
      · subst e
        rw [hts, total_wlinkP W _ hpr]
        have := hL.cntHighOK k _ hhighK
        rw [hts] at this; exact this
      · have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e' => e (hown l e')
        rw [total_wlinkN W _ hpr hne]
        exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c (rHigh c l hc e))
    cntLowOK := fun c l hc => by
      rw [el, ec]
      have hc' := (rLow c l).1 hc
      have hck : c ≠ k := fun e => by rw [e] at hc'; unfold cntLow at hc'; omega
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hck (hsame c (inCrit_of_cntLow hc') (hc'.1.trans (hown l e)))
      rw [total_wlinkN W _ hpr hne]
      exact hL.cntLowOK c l hc'
    cntHighOK := fun c l hc => by
      rw [el, ec]
      have hc' := rHigh' c l hc
      have hck : c ≠ k := by
        intro e; rw [e] at hc; unfold cntHigh moving at hc; rw [hk2, hk1] at hc; omega
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hck (hsame c (inCrit_of_cntHigh hc') (hc'.1.trans (hown l e)))
      rw [total_wlinkN W _ hpr hne]
      exact hL.cntHighOK c l hc'
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      by_cases e : s.g "lts" l = (s.cpu k).l "ts"
      · rw [e, total_wlinkP W _ hpr]; omega
      · rw [total_wlinkN W _ hpr e]
        have hl' : l ≠ (s.cpu k).l "l" := fun e' => e (by rw [e']; exact hts)
        exact hL.actNE l hl (fun c hc => hw c (rEmpty c l hc hl'))
    carry := fun l hl hsw => by
      rw [el] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ).2 h1, fun τ' h' => h2 τ' ((hcar l τ').1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      rw [el] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ).1 hcar')
    sobjOK := fun l hl hw => by
      rw [el] at hl hw ⊢; rw [eso]
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _).2 hc))
    inactive := fun u hu hw => by
      have hu' : ∀ l, s.g "lts" l ≠ u := fun l => by rw [← el]; exact hu l
      have hne : u ≠ (s.cpu k).l "ts" := fun e => hu' _ (hts.trans e.symm)
      have hi := hL.inactive u hu' (fun c hc => hw c ((rSobj c u).2 hc))
      refine ⟨fun p hp' => ?_, by rw [ec]; exact hi.2.1, by rw [eso]; exact hi.2.2⟩
      have hne' : u * NPRIO + p ≠ iP (s.cpu k) := fun e => hne (idx_eq hp' hpr (e.trans hI)).1
      rw [wlink_ne hne', et]; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [rPop' c (Or.inr (Or.inr hc.1))]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [hn0, es, eo]; exact ⟨rfl, hL.dead.2⟩
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := fun p hp' => by
      have : p ≠ iP (s.cpu k) := by
        rw [hI]; simp only [NPRIO] at hp' ⊢; omega
      rw [wlink_ne this]; exact hL.zero p hp' }

end linkM

/-! ## The other CPUs' clauses after the move's link -/

section afterM

variable {W : Nat → List Nat}

set_option maxHeartbeats 4000000 in
/-- Every other CPU's clauses after the move's link at 117 or 119,
given that no CPU handing back a turnstile (pcs 74 to 77) has the
mover's. -/
theorem CpuOK.afterLinkM (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119)
    (h73 : ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) → (s.cpu c).l "ts" ≠ (s.cpu k).l "ts")
    (c : Fin n) (hck : c ≠ k) (g' : Store)
    (hg : ∀ w i, w ≠ "head" → w ≠ "tnext" → g' w i = s.g w i)
    (hhd : ∀ i, i ≠ iP (s.cpu k) → g' "head" i = s.g "head" i)
    (htn : ∀ a, a ∉ W (iP (s.cpu k)) → g' "tnext" a = s.g "tnext" a) :
    CpuOK g' (wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) (s.cpu c) := by
  have hidc := h.ids c
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  have hot := fun hpc => other_ts h hL hC hkin hts hT0 hck hpc
  -- an index of another turnstile, at a level below NPRIO, is not the mover's
  have hidx : ∀ u j, u ≠ (s.cpu k).l "ts" → j < NPRIO → u * NPRIO + j ≠ iP (s.cpu k) :=
    fun u j hu hj e => hu (idx_eq hj hpr (e.trans hI)).1
  -- a thread on another turnstile's list is not on the mover's level
  have hoff : ∀ u j τ, u ≠ (s.cpu k).l "ts" → j < NPRIO → τ ∈ W (u * NPRIO + j) →
      τ ∉ W (iP (s.cpu k)) := fun u j τ hu hj hm hm' =>
    hidx u j hu hj (hL.disj _ _ _ hm hm')
  refine (hC c).sameK hg (fun i τ hm => mem_wlink.2 (Or.inl hm)) ?_ ?_ ?_ ?_ ?_ ?_
  · -- the CPU's own thread is on no list of the mover's lock
    intro hh
    rw [hidc]
    refine htn _ (fun hm => ?_)
    have hmem : member s W ((s.cpu k).l "l") (c.val + 1) := ⟨_, hpr, by rw [hts]; exact hm⟩
    obtain ⟨c0, e0, hl0, -, -⟩ := hL.mem _ _ (by rw [hts]; exact hT0) hmem
    have : c0 = c := Fin.ext (by omega)
    subst this
    exact hck (h.sameLock hC c0 k (by unfold inCrit; omega) hkin hl0)
  · intro hh
    refine htn _ ?_
    by_cases h62 : 61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63
    · obtain ⟨ht0, hq, hhd'⟩ := (hC c).found (by omega)
      have hm : (s.cpu c).l "t" ∈ W (iQ (s.cpu c)) := by
        have := hL.chain (iQ (s.cpu c)); rw [hhd'] at this; exact this.head_mem ht0
      exact hoff _ _ _ (hot (by omega)) hq hm
    by_cases hmv : moving (s.cpu c)
    · intro hm; exact hL.movNot c hmv _ hm
    by_cases h117 : (s.cpu c).pc = 118
    · have hm := mem_of_getLast? ((hC c).last2 (Or.inl h117))
      exact hoff _ _ _ (hot (by omega)) ((hC c).pRange (by omega)) hm
    · have hm := (hC c).inLevel (by unfold moving at hmv; omega)
      exact hoff _ _ _ (hot (by omega)) ((hC c).qLt (by unfold moving at hmv; omega)) hm
  · -- the scans read their own turnstile's heads, at levels below NPRIO
    intro hh j hj
    have hq : (s.cpu c).l "q" < NPRIO := by
      by_cases h84 : (s.cpu c).pc ≤ 85
      · have := (hC c).dead
        by_cases e1 : (s.cpu c).pc = 55 ∨ (s.cpu c).pc = 58 ∨ (s.cpu c).pc = 81 ∨ (s.cpu c).pc = 84
        · exact (hC c).scanLt e1
        by_cases e2 : (s.cpu c).pc = 56 ∨ (s.cpu c).pc = 59 ∨ (s.cpu c).pc = 82 ∨ (s.cpu c).pc = 85
        · exact ((hC c).tHead e2).2
        by_cases e3 : (s.cpu c).pc = 57 ∨ (s.cpu c).pc = 83
        · exact ((hC c).tNone e3).2.2
        · exact (hC c).qLtW (by omega)
      · -- at 86 the partner is on a level at or past the scan's
        obtain ⟨-, j0, hj0, hm⟩ := (hC c).partner (by omega)
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hC c).below hh j0 (by omega)
        have := hL.chain ((s.cpu c).l "ts" * NPRIO + j0)
        rw [h0] at this
        rw [this.zero] at hm; simp at hm
    have hu : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := by
      by_cases e : 74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77
      · exact h73 c e
      · exact hot (by omega)
    exact hhd _ (hidx _ _ hu (by omega))
  · intro hh
    have hu := hot (by omega)
    have hpc := (hC c).pRange (by omega)
    exact wlink_ne (hidx _ _ hu hpc)
  · intro hh
    have hu := hot (by omega)
    have hq := (hC c).qLt (by omega)
    exact wlink_ne (hidx _ _ hu hq)
  · intro hh j hj
    exact wlink_ne (hidx _ _ (h73 c hh) hj)

end afterM

/-! ## The tail (pc 120) -/

section tailK2

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the mover plays the same at 120 and 121 is the same of every
CPU. -/
macro "t2_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the tail store: the level's tail is its last
thread again, and `tailStale` closes. -/
theorem ListsOK.tailK2 (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 120) (s' : Sys n)
    (hg : ∀ w i, w ≠ "tail" → s'.g w i = s.g w i)
    (htl : ∀ i, i ≠ iP (s.cpu k) → s'.g "tail" i = s.g "tail" i)
    (htlI : s'.g "tail" (iP (s.cpu k)) = (s.cpu k).l "t")
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 121) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have eh : ∀ i, s'.g "head" i = s.g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => hg _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hlast := (hC k).last2 (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  -- the roles: all but `tailStale` the same
  have rTail : ∀ c i, i ≠ iP (s.cpu k) → tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hi hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc
      rcases hc with ⟨e, -⟩ | ⟨-, -, hc⟩
      · exact absurd e.symm hi
      · omega
    · rw [hcpu c hck]; exact hc
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by t2_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by t2_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by t2_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by t2_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by t2_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by t2_role cntHigh, moving
  have rEmpty : ∀ c l, emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l := by t2_role emptyWin, moving
  have rTransit : ∀ c l τ, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
    intro c l τ
    by_cases hck : c = k
    · rw [hck]; simp only [transit, moving, hk2]
      constructor <;> intro hh <;> omega
    · rw [hcpu c hck]
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by t2_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by t2_role sobjWin
  have rPop : ∀ c, popping (s'.cpu c) ∨ moving (s'.cpu c) ∨ sleeping (s'.cpu c) ∨
      (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rPop' : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; rw [hck] at hc; omega
      · rw [hcpu c hck]; exact hc
  have hmem : ∀ l τ, member s' W l τ ↔ member s W l τ := fun l τ => by unfold member; rw [el]
  have hcar : ∀ l τ, carrier s' W l τ ↔ carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).1 hc⟩), e⟩
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).2 hc⟩), e⟩
  exact {
    chain := fun i => by
      rw [eh]; exact (hL.chain i).congr_on (fun a _ b => by simp only [Nxt, en])
    nodup := hL.nodup
    disj := hL.disj
    tail := fun i hst => by
      by_cases e : i = iP (s.cpu k)
      · rw [e, htlI, hlast]; rfl
      · rw [htl i e]; exact hL.tail i (fun c hc => hst c (rTail c i e hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]; exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      exact hL.memPri l p τ hp' hl hm (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]; exact hL.memOn l τ hl ((hmem l τ).1 hm)
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c ((rUnl c τ).2 hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      rw [el, eq, hmem]
      exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c ((rPri c τ).2 hc))⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl ((hmem l τ).1 hm)
      by_cases hck : c = k
      · exfalso; rw [hck] at ha; unfold appended sleeping at ha; omega
      · refine ⟨c, ec', by rw [hcpu c hck]; exact hll, by rw [hcpu c hck]; exact ha, ?_⟩
        rw [hcpu c hck, est]; exact hb
    spinMem := fun c hs hb => by
      have q := rPop c (Or.inr (Or.inr (Or.inl hs)))
      rw [q] at hs; rw [est] at hb
      rcases hL.spinMem c hs hb with h1 | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · have q := rPop' c' (Or.inl hp')
        exact Or.inr (Or.inl ⟨c', by rw [q]; exact hp', by rw [q]; exact e⟩)
      · have q := rPop' c' (Or.inr (Or.inl hm))
        exact Or.inr (Or.inr ⟨c', by rw [q]; exact hm, by rw [q]; exact e⟩)
    popSpin := fun c hpp => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp
      exact ⟨c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact hs⟩
    popNot := fun c hpp i => by
      have q := rPop c (Or.inl hpp)
      rw [q] at hpp ⊢; exact hL.popNot c hpp i
    popU := fun c c' h1 h2 e => by
      have q1 := rPop c (Or.inl h1)
      have q2 := rPop c' (Or.inl h2)
      rw [q1] at h1 e; rw [q2] at h2 e
      exact hL.popU c c' h1 h2 e
    movNot := fun c hm i => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢; exact hL.movNot c hm i
    movSpin := fun c hm => by
      have q := rPop c (Or.inr (Or.inl hm))
      rw [q] at hm ⊢
      obtain ⟨hb, c', e, hs⟩ := hL.movSpin c hm
      rw [est]
      exact ⟨hb, c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact hs⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]; exact hL.cntLowOK c l ((rLow c l).1 hc)
    cntHighOK := fun c l hc => by
      rw [el, ec]; exact hL.cntHighOK c l ((rHigh c l).1 hc)
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      exact hL.actNE l hl (fun c hc => hw c ((rEmpty c l).2 hc))
    carry := fun l hl hsw => by
      rw [el] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ).2 h1, fun τ' h' => h2 τ' ((hcar l τ').1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      rw [el] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ).1 hcar')
    sobjOK := fun l hl hw => by
      rw [el] at hl hw ⊢; rw [eso]
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _).2 hc))
    inactive := fun u hu hw => by
      have hu' : ∀ l, s.g "lts" l ≠ u := fun l => by rw [← el]; exact hu l
      have hne : u ≠ (s.cpu k).l "ts" := fun e => hu' _ (hts.trans e.symm)
      have hi := hL.inactive u hu' (fun c hc => hw c ((rSobj c u).2 hc))
      refine ⟨fun p hp' => ?_, by rw [ec]; exact hi.2.1, by rw [eso]; exact hi.2.2⟩
      have hne' : u * NPRIO + p ≠ iP (s.cpu k) := fun e => hne (idx_eq hp' hpr (e.trans hI)).1
      rw [htl _ hne']; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [rPop' c (Or.inr (Or.inr (Or.inr hc.1)))]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := hL.zero }

end tailK2


/-! ## The move's link (pcs 117 and 119) -/

set_option hygiene false in
/-- The mover's own clauses after its link. -/
macro "l_own " hp:ident : tactic =>
  `(tactic| (have hq := hC k
             cases hq
             constructor <;> (try intro hh) <;>
               simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                 chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow,
                 wlink_self] at * <;>
               simp_all <;> omega))

set_option maxHeartbeats 4000000 in
/-- The head store of an empty level: the thread moved is the level's
one sleeper. Under `hlk`, the clause owed (this file's header). -/
theorem step_117 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117)
    (hlk : ∀ c0 : Fin n, c0.val + 1 = (s.cpu k).l "t" → sleeping (s.cpu c0) →
      (s.cpu c0).l "l" = (s.cpu k).l "l") :
    Inv (step prog s k v) := by
  have h73 := no_last_tsM h hL hC k hp
  have htnx := (hC k).tnextT (by omega)
  have ht0 := ((hC k).onT (by omega)).2
  have hW0 := ((hC k).tl0b hp).2
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") w i = s.g w i :=
    fun w i hw _ => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") "head" i =
        s.g "head" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "p") := hi
    simp [Store.set_def, this]
  have htn : ∀ a, a ∉ W (iP (s.cpu k)) →
      s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") "tnext" a =
        s.g "tnext" a := fun a _ => by simp [Store.set_def]
  step_simp hp prog_eq
  refine Inv.frameL (W := wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · refine ListsOK.linkM h hL hC k (Or.inl hp) hlk _ hg hhd htn
      (by simp [Store.set_def]; exact hL.dead.1)
      ?_ (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
    rw [hW0]
    have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") "head"
        (iP (s.cpu k)) = (s.cpu k).l "t" := by simp [Store.set_def, iP, NPRIO]
    dsimp only
    rw [e1]
    exact .cons ht0 (by simp [Nxt, Store.set_def, htnx]) .nil
  · clear hg hhd htn h73 hlk
    l_own hp
  · intro c hck
    exact CpuOK.afterLinkM h hL hC k (Or.inl hp) h73 c hck _ hg hhd htn

set_option maxHeartbeats 4000000 in
/-- The old tail's link: the thread moved follows it, the last of its
new level. A CPU handing back a turnstile has all its levels empty,
and this one is not. Under `hlk`, the clause owed (this file's
header). -/
theorem step_119 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 119)
    (hlk : ∀ c0 : Fin n, c0.val + 1 = (s.cpu k).l "t" → sleeping (s.cpu c0) →
      (s.cpu c0).l "l" = (s.cpu k).l "l") :
    Inv (step prog s k v) := by
  have hmv : moving (s.cpu k) := by unfold moving; omega
  have htnx := (hC k).tnextT (by omega)
  have ht0 := ((hC k).onT (by omega)).2
  obtain ⟨htl0, htlast⟩ := (hC k).tlLastb hp
  have htlm := mem_of_getLast? htlast
  have hxtl : (s.cpu k).l "t" ≠ (s.cpu k).l "tl" := fun e =>
    hL.movNot k hmv _ (by rw [e]; exact htlm)
  have hpr := (hC k).pRange (by omega)
  have h73 : ∀ c : Fin n, (74 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 77) →
      (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun c hc e => by
    have := ((hC c).lastOne hc).2 _ hpr
    rw [e] at this
    rw [show iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" from rfl, this] at htlm
    simp at htlm
  have hg : ∀ w i, w ≠ "head" → w ≠ "tnext" →
      s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t") w i = s.g w i :=
    fun w i _ hw => by simp [Store.set_def, hw]
  have hhd : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t") "head" i = s.g "head" i :=
    fun i _ => by simp [Store.set_def]
  have htn : ∀ a, a ∉ W (iP (s.cpu k)) →
      s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t") "tnext" a = s.g "tnext" a := fun a ha => by
    have : a ≠ (s.cpu k).l "tl" := fun e => ha (by rw [e]; exact htlm)
    simp [Store.set_def, this]
  step_simp hp prog_eq
  refine Inv.frameL (W := wlink W (iP (s.cpu k)) ((s.cpu k).l "t")) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · refine ListsOK.linkM h hL hC k (Or.inr hp) hlk _ hg hhd htn ?_ ?_
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
    · have : ¬ ((0 : Nat) = (s.cpu k).l "tl") := fun e => htl0 e.symm
      simp [Store.set_def, this]; exact hL.dead.1
    · have := Chain.append_last (R' := Nxt (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")))
        (t := (s.cpu k).l "t") (hL.chain (iP (s.cpu k))) (hL.nodup _) htlast
        (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def])
        ht0 (by simp [Nxt, Store.set_def, hxtl, htnx])
      have e1 : s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t") "head" (iP (s.cpu k)) =
          s.g "head" (iP (s.cpu k)) := by simp [Store.set_def]
      dsimp only; rw [e1]; exact this
  · clear hg hhd htn h73 hlk
    l_own hp
  · intro c hck
    exact CpuOK.afterLinkM h hL hC k (Or.inr hp) h73 c hck _ hg hhd htn

/-! ## The tail and the level (pcs 120 and 121) -/

set_option maxHeartbeats 4000000 in
/-- The store of the tail: the level's tail word is its last thread,
the one moved. No other CPU reads the index: one that reads a tail is
in a chain section for another lock, at another turnstile. -/
theorem step_120 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) := by
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  have hI : iP (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p" := rfl
  have hg : ∀ w i, w ≠ "tail" →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have htl : ∀ i, i ≠ iP (s.cpu k) →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") "tail" i =
        s.g "tail" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "p") := hi
    simp [Store.set_def, this]
  step_simp hp prog_eq
  refine Inv.frameL h k _ _ _ ?_ ?_ rfl ?_ ?_
    (ListsOK.tailK2 h hL hC k hp _ hg htl (by simp [Store.set_def, iP, NPRIO])
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp) (by simp)) ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg htl
    b_own hp
  · intro c hck
    refine (hC c).sameTail hg (fun hh => htl _ (fun e => ?_))
    have hu := other_ts h hL hC hkin hts hT0 hck (by omega)
    have hpc := (hC c).pRange (by omega)
    exact hu (idx_eq hpc hpr (e.trans hI)).1

set_option maxHeartbeats 4000000 in
/-- The store of `tpri`: the moved thread's level is written and
`priStale` closes. The level said is the level it is on, by `disj`; a
mover in another chain section holds another lock's thread. -/
theorem step_121 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hpr := (hC k).pRange (by omega)
  obtain ⟨honk, ht0⟩ := (hC k).onT (by omega)
  have hmemk : (s.cpu k).l "t" ∈ W ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") :=
    mem_of_getLast? ((hC k).last2 (by omega))
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "tpri" ((s.cpu k).l "t") ((s.cpu k).l "p")) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]), ?_,
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]), ?_,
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
    · -- `memPri`: the level the thread says is the level it is on
      intro l p τ hp' hl hm hst
      simp only [Store.set_def, hg.lts] at hl hm ⊢
      by_cases e : τ = (s.cpu k).l "t"
      · subst e
        have := hL.disj _ _ _ hm hmemk
        simp only [NPRIO] at this hp' hpr
        simp; omega
      · simp only [e, and_false, ↓reduceIte]
        refine hL.memPri l p τ hp' hl hm (fun c hc => ?_)
        by_cases hck : c = k
        · subst hck
          rcases hc with ⟨_, hc⟩ | ⟨e', _⟩
          · omega
          · exact e e'.symm
        · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · -- `onMem`: the thread sleeps where it says
      intro τ hon hu he
      dsimp only at hon hu he ⊢
      by_cases e : τ = (s.cpu k).l "t"
      · subst e
        have hon' : s.g.set "tpri" ((s.cpu k).l "t") ((s.cpu k).l "p") "on" ((s.cpu k).l "t") =
            (s.cpu k).l "l" := by simp [Store.set_def, honk]
        have htp : s.g.set "tpri" ((s.cpu k).l "t") ((s.cpu k).l "p") "tpri" ((s.cpu k).l "t") =
            (s.cpu k).l "p" := by simp [Store.set_def]
        rw [hon', htp, member_congrB hg]
        refine ⟨by rw [hg.lts, hts]; exact hts0, ⟨_, hpr, by rw [hts]; exact hmemk⟩,
          fun _ => ⟨hpr, by rw [hg.lts, hts]; exact hmemk⟩⟩
      · have hon' : s.g.set "tpri" ((s.cpu k).l "t") ((s.cpu k).l "p") "on" τ = s.g "on" τ := by
          simp [Store.set_def]
        have htp : s.g.set "tpri" ((s.cpu k).l "t") ((s.cpu k).l "p") "tpri" τ = s.g "tpri" τ := by
          simp [Store.set_def, e]
        rw [hon'] at hon ⊢
        rw [htp, member_congrB hg, hg.lts]
        obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon
          (fun c hc => by
            by_cases hck : c = k
            · subst hck; simp [unlinked, moving, hp] at hc
            · exact hu c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
          (fun c hc => by
            by_cases hck : c = k
            · subst hck; simp [enrolling, hp] at hc
            · exact he c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
        refine ⟨h1, h2, fun hst => h3 (fun c hc => ?_)⟩
        by_cases hck : c = k
        · subst hck
          rcases hc with ⟨_, hc⟩ | ⟨e', _⟩
          · omega
          · exact e e'.symm
        · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hck
    refine (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun hh => ?_) (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have ht : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => by
      have := ((hC c).onT (by omega)).1
      rw [e, honk] at this
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk this.symm)
    simp [Store.set_def, ht]

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_117' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_117

/-- info: 'Concurrency.Turnstile2.step_119' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_119

/-- info: 'Concurrency.Turnstile2.step_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_120

/-- info: 'Concurrency.Turnstile2.step_121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_121

end Concurrency.Turnstile2
