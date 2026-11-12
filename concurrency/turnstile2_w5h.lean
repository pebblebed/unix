-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w5

/-!
# concurrency/turnstile2_w5h.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.5): the turnstile handed back, pcs 74 and
75. The waker took the lock's last sleeper (the count was 1, pc 73),
who keeps the turnstile (`lastKeeps`); the lock names no turnstile
after 74 and the turnstile names no lock after 75.

Each holds under one hypothesis that `Inv` does not give (PLAN.md,
B2's T.5, says which clause would give it; turnstile2_sim.py's runs
keep both):

* `step_74` under `h74 : lts[l] = ts`: the store must know which
  turnstile it unnames. `tsActive` speaks to pc 73 and stops; at 74 no
  clause ties the lock's word to the CPU's `ts`, and with another
  turnstile there the store would leave that one named by no lock with
  its sleepers (`inactive`). The clause owed: `tsActive`'s range to
  take in 74.
* `step_75` under `hon : on[t] = 0`: after the store of `sobj`
  `inactive` asks that no lock name `ts`. Another lock `l'` that did
  would have a carrier naming `ts`, which by `ownInj` is the thread
  handed back, `t`; and `t`, on no list and no other waker's, is in
  `l'`'s transit only as a mover's thread. That a mover does not hold
  `t` is what `on[t] = 0` says (a mover's thread names its lock,
  `onT`). The clause owed: T.1's `onClr`, `on` of the popped thread 0
  from 71 to 92 (PLAN.md, B2's T.1).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The lock lets go of the turnstile (pc 74) -/

section handback

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the waker plays neither at 74 nor at 75 is the same of every
CPU. -/
macro "h_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2, hk1, hp]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after `lts[l] := 0`, the lock's turnstile being `ts`. -/
theorem ListsOK.handBack (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 74) (h74 : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts")
    (s' : Sys n)
    (hg : ∀ w i, w ≠ "lts" → s'.g w i = s.g w i)
    (hl0 : s'.g "lts" ((s.cpu k).l "l") = 0)
    (hl' : ∀ l, l ≠ (s.cpu k).l "l" → s'.g "lts" l = s.g "lts" l)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 75) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have eh : ∀ i, s'.g "head" i = s.g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => hg _ i (by decide)
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => hg _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hcnt0, hempty⟩ := (hC k).lastOne (by omega)
  -- a lock that names a turnstile after the store is another lock
  have hne : ∀ l, s'.g "lts" l ≠ 0 → l ≠ (s.cpu k).l "l" := fun l hl e => by
    rw [e] at hl; exact hl hl0
  have hlx : ∀ l, s'.g "lts" l ≠ 0 → s'.g "lts" l = s.g "lts" l := fun l hl => hl' l (hne l hl)
  -- nobody sleeps on the lock
  have hnm : ∀ τ, ¬ member s W ((s.cpu k).l "l") τ := fun τ ⟨p, hp', hm⟩ => by
    rw [h74, hempty p hp'] at hm; simp at hm
  -- the roles
  have rTail : ∀ c i, tailStale (s'.cpu c) i ↔ tailStale (s.cpu c) i := by h_role tailStale
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by h_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by h_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by h_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by h_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by h_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by h_role cntHigh, moving
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by h_role swapWin
  have rEmpty : ∀ c l, l ≠ (s.cpu k).l "l" → (emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l) := by
    intro c l hl
    by_cases hck : c = k
    · rw [hck]; simp only [emptyWin, moving, hk2, hk1, hp]
      constructor
      · rintro ⟨e, -⟩; exact absurd e.symm hl
      · rintro ⟨e, -⟩; exact absurd e.symm hl
    · rw [hcpu c hck]
  have rTransit : ∀ c l τ, l ≠ (s.cpu k).l "l" → (transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ) := by
    intro c l τ hl
    by_cases hck : c = k
    · rw [hck]; simp only [transit, hk2]
      constructor
      · rintro ⟨e, -⟩; exact absurd e.symm hl
      · rintro ⟨e, -⟩; exact absurd e.symm hl
    · rw [hcpu c hck]
  have rSobj : ∀ c u, u ≠ (s.cpu k).l "ts" → (sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u) := by
    intro c u hu
    by_cases hck : c = k
    · rw [hck]; simp only [sobjWin, hk2, hk1, hp]
      constructor
      · rintro ⟨e, -⟩; exact absurd e.symm hu
      · rintro ⟨e, -⟩; exact absurd e.symm hu
    · rw [hcpu c hck]
  have rSobjK : sobjWin (s'.cpu k) ((s.cpu k).l "ts") := by
    simp [sobjWin, hk2, hk1]
  have rPopI : ∀ c, popping (s'.cpu c) ↔ popping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [popping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rPopT : ∀ c, popping (s.cpu c) → poppedT (s'.cpu c) = poppedT (s.cpu c) := by
    intro c _
    by_cases hck : c = k
    · rw [hck]; simp [poppedT, hk1, hk2, hp]
    · rw [hcpu c hck]
  have rMovI : ∀ c, moving (s'.cpu c) ↔ moving (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [moving, hk1, hp]; omega
    · rw [hcpu c hck]
  have rMovT : ∀ c, moving (s.cpu c) → (s'.cpu c).l "t" = (s.cpu c).l "t" := by
    intro c hm
    by_cases hck : c = k
    · rw [hck] at hm; unfold moving at hm; omega
    · rw [hcpu c hck]
  have rSl : ∀ c, sleeping (s'.cpu c) ↔ sleeping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [sleeping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rAS : ∀ c, appended (s.cpu c) ∨ sleeping (s.cpu c) → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold appended sleeping at hc; omega
    · exact hcpu c hck
  have r88 : ∀ c, (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck, hk1] at hc; omega
    · exact hcpu c hck
  have r88' : ∀ c, (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck, hp] at hc; omega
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
  have hmem : ∀ l τ, l ≠ (s.cpu k).l "l" → (member s' W l τ ↔ member s W l τ) := by
    intro l τ hl; unfold member; rw [hl' l hl]
  have hcar : ∀ l τ, l ≠ (s.cpu k).l "l" → (carrier s' W l τ ↔ carrier s W l τ) := by
    intro l τ hl
    unfold carrier
    rw [hmem l τ hl, es, hl' l hl]
    constructor
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ hl).1 hc⟩), e⟩
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ hl).2 hc⟩), e⟩
  -- the waker's lock's windows are its own
  have hlone : ∀ c, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
    fun c hck hc e => hck (h.sameLock hC c k hc hk e)
  exact {
    chain := fun i => by
      rw [eh]; exact (hL.chain i).congr_on (fun a _ b => by simp only [Nxt, en])
    nodup := hL.nodup
    disj := hL.disj
    tail := fun i hst => by
      rw [et]; exact hL.tail i (fun c hc => hst c ((rTail c i).2 hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]; exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [hlx l hl] at hm; rw [eq]
      exact hL.memPri l p τ hp' (by rw [← hlx l hl]; exact hl) hm
        (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      rw [eo]
      exact hL.memOn l τ (by rw [← hlx l hl]; exact hl) ((hmem l τ (hne l hl)).1 hm)
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c ((rUnl c τ).2 hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      have hl : s.g "on" τ ≠ (s.cpu k).l "l" := fun e => hnm τ (e ▸ h2)
      rw [hl' _ hl, hmem _ τ hl, eq]
      exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c ((rPri c τ).2 hc))⟩
    mem := fun l τ hl hm => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl
      obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl ((hmem l τ hl1).1 hm)
      have q := rAS c ha
      refine ⟨c, ec', by rw [q]; exact hll, by rw [q]; exact ha, ?_⟩
      rw [q, est]; exact hb
    spinMem := fun c hs hb => by
      rw [est] at hb
      rcases hL.spinMem c ((rSl c).1 hs) hb with h1 | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c', (rPopI c').2 hp', by rw [rPopT c' hp']; exact e⟩)
      · exact Or.inr (Or.inr ⟨c', (rMovI c').2 hm, by rw [rMovT c' hm]; exact e⟩)
    popSpin := fun c hpp => by
      have hpp' := (rPopI c).1 hpp
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp'
      exact ⟨c', by rw [rPopT c hpp']; exact e, (rSl c').2 hs⟩
    popNot := fun c hpp i => by
      have hpp' := (rPopI c).1 hpp
      rw [rPopT c hpp']; exact hL.popNot c hpp' i
    popU := fun c c' h1 h2 e => by
      have h1' := (rPopI c).1 h1
      have h2' := (rPopI c').1 h2
      rw [rPopT c h1', rPopT c' h2'] at e
      exact hL.popU c c' h1' h2' e
    movNot := fun c hm i => by
      have hm' := (rMovI c).1 hm
      rw [rMovT c hm']; exact hL.movNot c hm' i
    movSpin := fun c hm => by
      have hm' := (rMovI c).1 hm
      obtain ⟨hb, c', e, hs⟩ := hL.movSpin c hm'
      rw [rMovT c hm', est]
      exact ⟨hb, c', e, (rSl c').2 hs⟩
    cntOK := fun l hl hlo hhi => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl ⊢; rw [ec]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      have hc' := (rLow c l).1 hc
      have hck : c ≠ k := fun e => by rw [e] at hc'; unfold cntLow at hc'; omega
      have hl1 : l ≠ (s.cpu k).l "l" := fun e => hlone c hck (inCrit_of_cntLow hc') (hc'.1.trans e)
      rw [hl' l hl1, ec]; exact hL.cntLowOK c l hc'
    cntHighOK := fun c l hc => by
      have hc' := (rHigh c l).1 hc
      have hl1 : l ≠ (s.cpu k).l "l" := fun e => by
        by_cases hck : c = k
        · rw [hck] at hc'; unfold cntHigh moving at hc'; omega
        · exact hlone c hck (inCrit_of_cntHigh hc') (hc'.1.trans e)
      rw [hl' l hl1, ec]; exact hL.cntHighOK c l hc'
    actNE := fun l hl hw => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl ⊢
      exact hL.actNE l hl (fun c hc => hw c ((rEmpty c l hl1).2 hc))
    carry := fun l hl hsw => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ hl1).2 h1, fun τ' h' => h2 τ' ((hcar l τ' hl1).1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ hl1).1 hcar')
    sobjOK := fun l hl hw => by
      have hl1 := hne l hl
      rw [hl' l hl1] at hl hw ⊢; rw [eso]
      have hu : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e =>
        hl1 ((hL.ltsInj _ _ hl (e.trans h74.symm)))
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _ hu).2 hc))
    inactive := fun u hu hw => by
      have hu' : u ≠ (s.cpu k).l "ts" := fun e => hw k (e ▸ rSobjK)
      have hu2 : ∀ l, s.g "lts" l ≠ u := fun l e => by
        by_cases hl : l = (s.cpu k).l "l"
        · rw [hl, h74] at e; exact hu' e.symm
        · exact hu l (by rw [hl' l hl]; exact e)
      have hi := hL.inactive u hu2 (fun c hc => hw c ((rSobj c u hu').2 hc))
      simp only [et, ec, eso]; exact hi
    ownInj := fun τ τ' h1 h2 hne' hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne' (fun c hc => hsw c (by
        rw [r88' c hc.1]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      have hl2 := hlx l hl
      rw [hl2] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      have h1 := hne l1 hl
      have h2 : l2 ≠ (s.cpu k).l "l" := fun e => by rw [e, hl0] at e12; exact hl e12
      rw [hl' l1 h1, hl' l2 h2] at e12; rw [hl' l1 h1] at hl
      exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by
      by_cases e : l = (s.cpu k).l "l"
      · rw [e]; exact hl0
      · rw [hl' l e]; exact hL.ltsDead l hl
    zero := hL.zero }

end handback

set_option maxHeartbeats 4000000 in
/-- The lock lets go of the turnstile handed back, given that the lock
names it (`h74`; PLAN.md, B2's T.5: the clause owed is `tsActive` at
74). The waker's `sobjWin` opens; no other CPU reads the lock's word,
since one in a chain section holds another lock. -/
theorem step_74 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74)
    (h74 : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") : Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hg : ∀ w i, w ≠ "lts" → s.g.set "lts" ((s.cpu k).l "l") 0 w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have hl' : ∀ l, l ≠ (s.cpu k).l "l" → s.g.set "lts" ((s.cpu k).l "l") 0 "lts" l = s.g "lts" l :=
    fun l hl => by simp [Store.set_def, hl]
  step_simp hp prog_eq
  refine Inv.frameL (W := W) h k _ _ _ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · exact ListsOK.handBack h hL hC k hp h74 _ hg (by simp [Store.set_def]) hl'
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp [hp]) (by simp)
  · clear hg hl'
    b_own hp
  · intro c hck
    exact (hC c).sameD hg (fun hc => hl' _ (fun e => hck (h.sameLock hC c k hc hk e)))

/-! ## The turnstile lets go of the lock (pc 75) -/

/-- At 75 no lock names the turnstile handed back, given that the
thread handed it names no lock (`hon`; PLAN.md, B2's T.5: T.1's
`onClr`). Another lock that named it would have a carrier naming it,
which `ownInj` makes the thread handed back, and that thread is no
sleeper, no blocker, no other waker's, and (by `hon`) no mover's. -/
theorem no_lock_ts75 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 75)
    (hon : s.g "on" ((s.cpu k).l "t") = 0) (l' : Nat) : s.g "lts" l' ≠ (s.cpu k).l "ts" := by
  intro e
  have hgone := (hC k).ltsGone (by omega)
  have hkeep := (hC k).lastKeeps (by omega)
  have hpop : popping (s.cpu k) := by unfold popping; omega
  have hpt : poppedT (s.cpu k) = (s.cpu k).l "t" := by simp [poppedT, hp]
  obtain ⟨cw, ecw, hsl⟩ := hL.popSpin k hpop
  rw [hpt] at ecw
  have htl : live s ((s.cpu k).l "t") := ⟨cw, ecw, by unfold sleeping at hsl; omega⟩
  have hts0 : (s.cpu k).l "ts" ≠ 0 := by
    obtain ⟨c, ec, -⟩ := hL.ownLiveT _ htl; rw [hkeep] at ec; omega
  have hl0 : s.g "lts" l' ≠ 0 := by rw [e]; exact hts0
  have hlk : l' ≠ (s.cpu k).l "l" := fun e' => by rw [e', hgone] at hl0; exact hl0 rfl
  have hnot := hL.popNot k hpop
  rw [hpt] at hnot
  by_cases hsw : ∃ c, swapWin (s.cpu c) l'
  · obtain ⟨c, hcl, hc88⟩ := hsw
    have hf := (hC c).swapFree hc88 ((s.cpu k).l "t")
    have hlts := ((hC c).tsActive (by omega)).1
    rw [hcl] at hlts
    exact hf (hkeep.trans (e.symm.trans hlts))
  · obtain ⟨τ, ⟨hτ, hτts⟩, -⟩ := hL.carry l' hl0 (fun c hc => hsw ⟨c, hc⟩)
    by_cases hτt : τ = (s.cpu k).l "t"
    · subst hτt
      rcases hτ with ⟨p, hp', hm⟩ | ⟨c, hcl, hc⟩
      · exact hnot _ hm
      · rcases hc with ⟨hpc, hself⟩ | ⟨hpc, hpopc⟩ | ⟨hmv, ht⟩
        · have hs := (hC c).self (by omega)
          rw [h.ids c] at hs
          have : c = cw := Fin.ext (by omega)
          subst this; unfold sleeping at hsl; omega
        · have hpc' : popping (s.cpu c) := by unfold popping; omega
          have := hL.popU c k hpc' hpop (by rw [hpopc, hpt])
          subst this; exact hlk hcl.symm
        · have hon' := ((hC c).onT (by unfold moving at hmv; omega)).1
          rw [ht, hon] at hon'
          have := ((hC c).lRange (by unfold moving at hmv; omega)).1
          omega
    · have hτl : live s τ := by
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hL.ownDead τ hn).1
        rw [h0] at hτts; exact hl0 hτts.symm
      refine hL.ownInj τ _ hτl htl hτt (fun c hc => ?_) (hτts.trans (e.trans hkeep.symm))
      obtain ⟨h88, hc⟩ := hc
      have hck : c ≠ k := fun e' => by rw [e'] at h88; omega
      rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
      · obtain ⟨-, j, hj, hm⟩ := (hC c).partner (by omega)
        rw [h2] at hm; exact hnot _ hm
      · have hpopc : popping (s.cpu c) := by unfold popping; omega
        have : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h88]
        exact hck (hL.popU c k hpopc hpop (by rw [this, hpt, h1]))

set_option maxHeartbeats 4000000 in
/-- The store `sobj[ts] := 0`: `sobjWin` closes and the turnstile is
inactive, empty, its count 0 and its tails 0. -/
theorem step_75 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 75)
    (hon : s.g "on" ((s.cpu k).l "t") = 0) : Inv (step prog s k v) := by
  have hnl := no_lock_ts75 h hL hC k hp hon
  obtain ⟨hcnt0, hempty⟩ := (hC k).lastOne (by omega)
  -- the turnstile's tails are its lists' ends: a CPU behind on one is in
  -- a chain section whose lock names the turnstile
  have htail : ∀ p, p < NPRIO → s.g "tail" ((s.cpu k).l "ts" * NPRIO + p) = 0 := by
    intro p hp'
    rw [hL.tail _ (fun c hc => ?_), hempty p hp']; · rfl
    rcases hc with ⟨e, hpc⟩ | ⟨e, -, hpc⟩
    · have hpr := (hC c).pRange (by omega)
      have hu := (idx_eq hpr hp' e).1
      exact hnl _ (((hC c).tsActive (by omega)).1.trans hu)
    · have hq : (s.cpu c).l "q" < NPRIO := by
        rcases hpc with h1 | h1 | h1 | h1 | h1 | h1
        all_goals first
          | exact (hC c).qLtW (by omega)
          | exact (hC c).qLt (by omega)
      have hu := (idx_eq hq hp' e).1
      exact hnl _ (((hC c).tsActive (by omega)).1.trans hu)
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "sobj" ((s.cpu k).l "ts") 0) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg htail hnl
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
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
          (by b_same hp [cntHigh, moving])).2.2, ?_, ?_,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    · -- `sobjOK`: no lock names the turnstile let go
      intro l hl hw
      show s.g.set "sobj" _ _ "sobj" (s.g "lts" l) = l
      change s.g "lts" l ≠ 0 at hl
      have e := hnl l
      simp only [Store.set_def, e, and_false, ↓reduceIte]
      refine hL.sobjOK l hl (fun c hc => ?_)
      by_cases hck : c = k
      · subst hck; exact e hc.1.symm
      · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · -- `inactive`: the turnstile let go is empty, its tails and count 0
      intro u hu hw
      by_cases e : u = (s.cpu k).l "ts"
      · subst e
        refine ⟨fun p hp' => ⟨hempty p hp', ?_⟩, ?_, ?_⟩
        · simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte]
          exact htail p hp'
        · simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte]
          exact hcnt0
        · simp [Store.set_def]
      · have := hL.inactive u hu (fun c hc => by
          by_cases hck : c = k
          · subst hck; exact e hc.1.symm
          · exact hw c (by simp only [upd_ne _ _ _ _ hck]; exact hc))
        simp only [Store.set_def, Ne.symm e, e, and_false, ↓reduceIte]
        simpa using this
  · intro c hck
    exact (hC c).sameB hg (by simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def])

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_74' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_74

/-- info: 'Concurrency.Turnstile2.step_75' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_75

end Concurrency.Turnstile2
