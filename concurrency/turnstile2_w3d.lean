-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w3

/-!
# concurrency/turnstile2_w3d.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.3 and T.3b): the donation, pc 23, the store
`lts[l] := ts` by which a blocker that found its lock with no
turnstile lends it its own. The last of the block's writes that
change no list.

Before the store (`CpuOK.tsOwn`) the lock names no turnstile and the
blocker's thread names `ts`. Two facts of the state carry the step:

* `don_free`: no lock names `ts`. A lock that did would have a
  carrier (`carry`) other than the blocker's thread (which is no
  sleeper and in no CPU's hand: pc 23 is before its transit), and two
  live threads would name one turnstile outside a swap (`ownInj`); or
  that lock would be in its swap's instruction, where no thread names
  the lock's turnstile (`swapFree`, the clause T.3b added).
* `don_empty`: `ts`'s lists are empty and its count 0: `inactive`, or
  `lastOne` for a turnstile just handed back at pc 75.

After it the lock names `ts`, which holds nobody: the lock's clauses
hold vacuously (`memPri`, `memOn`, `mem`, `cntOK`) or are excused by
the blocker's new roles at pc 24 (`emptyWin`, `sobjWin`), and its one
carrier is the blocker's thread in transit. No other CPU reads the
lock's word: one inside a chain section holds another lock
(`Inv.sameLock`), and `lts` is read only there.

The frame. `Inv.frameL` is `Inv.frameB` with the lists' clauses
proved whole by the step (`ListsOK.donate`), and `CpuOK.sameD` is
`CpuOK.same` with the one index of `lts` let go, which no CPU in a
chain section for another lock reads.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The frame -/

/-- The invariant across a step of CPU `k` alone whose lists' clauses
the step proves whole (`hL'`), with every CPU's own clauses. -/
theorem Inv.frameL (h : Inv s) {W : Nat → List Nat}
    (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (hlo : ∀ b, g' "lk_owner" b = s.g "lk_owner" b) (hln : ∀ b, g' "lk_next" b = s.g "lk_next" b)
    (hid : c'.id = (s.cpu k).id)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧
      c'.l "b" = (s.cpu k).l "b")
    (hL' : ListsOK ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) W)
    (hc' : CpuOK g' W c')
    (hoth : ∀ c, c ≠ k → CpuOK g' W (s.cpu c)) :
    Inv ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) where
  ids c := by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  small := h.small
  lkLe b := by show g' "lk_owner" b ≤ g' "lk_next" b; rw [hlo, hln]; exact h.lkLe b
  lkCpu c := by
    show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
    rw [hlo, hln]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h.lkCpu c
  lkTk c c'' hne hc hc'' hb := by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc
      rw [htk]; exact h.lkTk _ c'' hne hk hc'' (hbb ▸ hb)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc''
      rw [htk]; exact h.lkTk c _ hne hc hk (hbb ▸ hb)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb
  lists := ⟨W, hL', fun c => by
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact hc'
      · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck⟩

/-- `CpuOK.same` with `lts` let go at one index: a CPU in a chain
section for another lock does not read it. -/
theorem CpuOK.sameD {g g' : Store} {W : Nat → List Nat} {c : Cpu} (h : CpuOK g W c)
    (hg : ∀ w i, w ≠ "lts" → g' w i = g w i)
    (hl : inCrit c → g' "lts" (c.l "l") = g "lts" (c.l "l")) : CpuOK g' W c := by
  have eh : ∀ i, g' "head" i = g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, g' "tnext" i = g "tnext" i := fun i => hg _ i (by decide)
  have et : ∀ i, g' "tail" i = g "tail" i := fun i => hg _ i (by decide)
  have ep : ∀ i, g' "tprev" i = g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, g' "tpri" i = g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, g' "on" i = g "on" i := fun i => hg _ i (by decide)
  have ec : ∀ i, g' "cnt" i = g "cnt" i := fun i => hg _ i (by decide)
  have es : ∀ i, g' "ts" i = g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, g' "state" i = g "state" i := fun i => hg _ i (by decide)
  have ecu : ∀ i, g' "current" i = g "current" i := fun i => hg _ i (by decide)
  have e : ∀ ts m, emptyBelow g' ts m ↔ emptyBelow g ts m := fun ts m => by
    simp only [emptyBelow, eh]
  have a1 : (c.pc = 21 ∨ c.pc = 50) → g' "lts" (c.l "l") = c.l "ts" := fun hh => by
    rw [hl (by unfold inCrit; omega)]; exact h.tsLoaded hh
  have a2 : c.pc = 22 → g' "lts" (c.l "l") = 0 := fun hh => by
    rw [hl (by unfold inCrit; omega)]; exact h.tsNone hh
  have a3 : c.pc = 23 → g' "ts" (c.id + 1) = c.l "ts" ∧ g' "lts" (c.l "l") = 0 := fun hh => by
    rw [hl (by unfold inCrit; omega), es]; exact h.tsOwn hh
  have a4 : ((24 ≤ c.pc ∧ c.pc ≤ 40) ∨ (54 ≤ c.pc ∧ c.pc ≤ 74) ∨ (78 ≤ c.pc ∧ c.pc ≤ 91) ∨
      (99 ≤ c.pc ∧ c.pc ≤ 122)) → g' "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0 := fun hh => by
    rw [hl (by unfold inCrit; omega)]; exact h.tsActive hh
  have a5 : (75 ≤ c.pc ∧ c.pc ≤ 77) → g' "lts" (c.l "l") = 0 := fun hh => by
    rw [hl (by unfold inCrit; omega)]; exact h.ltsGone hh
  have a6 : c.pc = 92 → (c.l "more" = 0 ↔ g' "lts" (c.l "l") = 0) := fun hh => by
    rw [hl (by unfold inCrit; omega)]; exact h.more91 hh
  cases h
  constructor <;>
    first
      | assumption
      | (simp only [eh, en, et, ep, eq, eo, ec, es, est, ecu, e]; assumption)

/-! ## The state at the donation -/

section donation

variable {W : Nat → List Nat}

/-- No lock names the blocker's turnstile at the donation. -/
theorem don_free (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (hp : (s.cpu k).pc = 23) (l' : Nat) : s.g "lts" l' ≠ (s.cpu k).l "ts" := by
  intro e
  obtain ⟨hts, -⟩ := (hC k).tsOwn hp
  rw [h.ids k] at hts
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  have hlive : live s (k.val + 1) := ⟨k, rfl, by omega⟩
  have hT0 : (s.cpu k).l "ts" ≠ 0 := by
    obtain ⟨c, ec, -⟩ := hL.ownLiveT _ hlive; rw [hts] at ec; omega
  have hl'0 : s.g "lts" l' ≠ 0 := by rw [e]; exact hT0
  by_cases hsw : ∃ c, swapWin (s.cpu c) l'
  · obtain ⟨c, hcl, hc87⟩ := hsw
    have hf := (hC c).swapFree hc87 (k.val + 1)
    have hlts := ((hC c).tsActive (by omega)).1
    rw [hcl] at hlts
    exact hf (hts.trans (e.symm.trans hlts))
  · obtain ⟨τ, ⟨hτ, hτts⟩, -⟩ := hL.carry l' hl'0 (fun c hc => hsw ⟨c, hc⟩)
    by_cases hτk : τ = k.val + 1
    · subst hτk
      rcases hτ with hm | ⟨c, hcl, hc⟩
      · exact blk_not_member hL hna hns l' hl'0 hm
      · rcases hc with ⟨hpc, hself⟩ | ⟨hpc, hpop⟩ | ⟨hmov, ht⟩
        · have hs := (hC c).self (by omega)
          rw [h.ids c] at hs
          have hck : c = k := Fin.ext (by omega)
          subst hck; omega
        · exact blk_not_popped hL hns c (by unfold popping; omega) hpop
        · exact blk_not_moved hL hns c hmov ht
    · have hτl : live s τ := by
        refine Classical.byContradiction fun hn => ?_
        have h0 := (hL.ownDead τ hn).1
        rw [h0] at hτts; exact hl'0 hτts.symm
      refine hL.ownInj τ (k.val + 1) hτl hlive hτk (fun c hc => ?_)
        (hτts.trans (e.trans hts.symm))
      obtain ⟨h87, hc⟩ := hc
      have hpop : popping (s.cpu c) := by unfold popping; omega
      have hw : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, h87]
      have hwk : (s.cpu c).l "w" ≠ k.val + 1 := hw ▸ blk_not_popped hL hns c hpop
      have htk : (s.cpu c).l "t" ≠ k.val + 1 := by
        obtain ⟨-, j, hj, hm⟩ := (hC c).partner (by omega)
        obtain ⟨hlts, hts0'⟩ := (hC c).tsActive (by omega)
        intro et
        exact blk_not_member hL hna hns _ (by rw [hlts]; exact hts0')
          ⟨j, hj, by rw [hlts, ← et]; exact hm⟩
      rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact htk h2
      · exact hwk h1

/-- The blocker's turnstile holds nobody at the donation. -/
theorem don_empty (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (hp : (s.cpu k).pc = 23) :
    (∀ p, p < NPRIO → W ((s.cpu k).l "ts" * NPRIO + p) = []) ∧
      s.g "cnt" ((s.cpu k).l "ts") = 0 := by
  by_cases hw : ∃ c, sobjWin (s.cpu c) ((s.cpu k).l "ts")
  · obtain ⟨c, e, hc⟩ := hw
    rcases hc with hc | hc
    · exact absurd (((hC c).tsActive (by omega)).1.trans e) (don_free h hL hC k hp _)
    · obtain ⟨h1, h2⟩ := (hC c).lastOne (by omega)
      rw [e] at h1 h2; exact ⟨h2, h1⟩
  · have hi := hL.inactive _ (fun l => don_free h hL hC k hp l) (fun c hc => hw ⟨c, hc⟩)
    exact ⟨fun p hp => (hi.1 p hp).1, hi.2.1⟩

theorem total_of_empty {W : Nat → List Nat} {u : Nat} (hz : ∀ p, p < NPRIO → W (u * NPRIO + p) = []) :
    total W u = 0 := by
  have h0 := hz 0 (by decide); have h1 := hz 1 (by decide)
  have h2 := hz 2 (by decide); have h3 := hz 3 (by decide)
  simp only [NPRIO, Nat.add_zero] at h0 h1 h2 h3
  simp [total, NPRIO, List.range, List.range.loop, h0, h1, h2, h3]

/-! ## The lists after the donation -/

set_option hygiene false in
/-- A role the blocker plays at neither pc 23 nor pc 24 is the same of
every CPU before and after. -/
macro "d_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · subst hck; simp [$fs,*, hk1, hk2, hp]
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the donation, with the witness unchanged. -/
theorem ListsOK.donate (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 23) (s' : Sys n)
    (hg : ∀ w i, s'.g w i = if w = "lts" ∧ i = (s.cpu k).l "l" then (s.cpu k).l "ts" else s.g w i)
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 24) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  -- the words
  have ew : ∀ w i, w ≠ "lts" → s'.g w i = s.g w i := fun w i hw => by rw [hg]; simp [hw]
  have eh : ∀ i, s'.g "head" i = s.g "head" i := fun i => ew _ i (by decide)
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => ew _ i (by decide)
  have et : ∀ i, s'.g "tail" i = s.g "tail" i := fun i => ew _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => ew _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => ew _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => ew _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => ew _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => ew _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => ew _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => ew _ i (by decide)
  have hlts : ∀ i, s'.g "lts" i = if i = (s.cpu k).l "l" then (s.cpu k).l "ts" else s.g "lts" i :=
    fun i => by rw [hg]; simp
  -- the state at the donation
  obtain ⟨hts, hl0⟩ := (hC k).tsOwn hp
  rw [h.ids k] at hts
  have hlr := (hC k).lRange (by omega)
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hlive : live s (k.val + 1) := ⟨k, rfl, by omega⟩
  have hTlive : live s ((s.cpu k).l "ts") := by rw [← hts]; exact hL.ownLiveT _ hlive
  have hT0 : (s.cpu k).l "ts" ≠ 0 := by obtain ⟨c, ec', -⟩ := hTlive; omega
  have hfree := don_free h hL hC k hp
  obtain ⟨hemp, hcnt0⟩ := don_empty h hL hC k hp
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hsame : ∀ c, inCrit (s.cpu c) → (s.cpu c).l "l" = (s.cpu k).l "l" → c = k :=
    fun c hc e => h.sameLock hC c k hc hkin e
  have hcnot : ∀ c, inCrit (s.cpu c) → c ≠ k → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
    fun c hc hck e => hck (hsame c hc e)
  -- the roles the step leaves alone
  have rTail : ∀ c i, tailStale (s'.cpu c) i ↔ tailStale (s.cpu c) i := by
    d_role tailStale
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by d_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by d_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by d_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by d_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by d_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by d_role cntHigh, moving
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by d_role swapWin
  have rApp : ∀ c, (appended (s'.cpu c) ∨ sleeping (s'.cpu c)) → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · subst hck; unfold appended sleeping at hc; omega
    · exact hcpu c hck
  have rPop : ∀ c, popping (s'.cpu c) ∨ moving (s'.cpu c) ∨ sleeping (s'.cpu c) ∨
      (s'.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · subst hck; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rPop' : ∀ c, popping (s.cpu c) ∨ moving (s.cpu c) ∨ sleeping (s.cpu c) ∨
      (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · subst hck; unfold popping moving sleeping at hc; omega
    · exact hcpu c hck
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · subst hck; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · subst hck; omega
      · rw [hcpu c hck]; exact hc
  -- the roles the step starts, of the donated lock alone
  have rEmpty : ∀ c l, l ≠ (s.cpu k).l "l" → (emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l) := by
    intro c l hl
    by_cases hck : c = k
    · subst hck; unfold emptyWin moving; rw [hk2, hk1, hp]
      constructor
      · rintro ⟨e, -⟩; exact absurd e.symm hl
      · rintro ⟨-, h'⟩; omega
    · rw [hcpu c hck]
  have rTransit : ∀ c l τ, l ≠ (s.cpu k).l "l" → (transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ) := by
    intro c l τ hl
    by_cases hck : c = k
    · subst hck; unfold transit moving poppedT; rw [hk2, hk1, hp]
      constructor
      · rintro ⟨e, -⟩; exact absurd e.symm hl
      · rintro ⟨-, h'⟩; omega
    · rw [hcpu c hck]
  have rSobj : ∀ c u, sobjWin (s.cpu c) u → sobjWin (s'.cpu c) u := by
    intro c u hc
    by_cases hck : c = k
    · subst hck; unfold sobjWin at hc; omega
    · rw [hcpu c hck]; exact hc
  have hmemL : ∀ τ, ¬ member s' W ((s.cpu k).l "l") τ := by
    rintro τ ⟨p, hp', hm⟩
    rw [hlts, ite_eq_left rfl, hemp p hp'] at hm; simp at hm
  have hmemO : ∀ l τ, l ≠ (s.cpu k).l "l" → (member s' W l τ ↔ member s W l τ) := by
    intro l τ hl; unfold member; rw [hlts, ite_eq_right hl]
  have rCarrier : ∀ l τ, l ≠ (s.cpu k).l "l" → (carrier s' W l τ ↔ carrier s W l τ) := by
    intro l τ hl
    unfold carrier
    rw [hmemO l τ hl, es, hlts, ite_eq_right hl]
    constructor
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ hl).1 hc⟩), e⟩
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ hl).2 hc⟩), e⟩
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
      by_cases e : l = (s.cpu k).l "l"
      · rw [hlts, ite_eq_left e, hemp p hp'] at hm; simp at hm
      · rw [hlts, ite_eq_right e] at hl hm
        rw [eq]; exact hL.memPri l p τ hp' hl hm (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      by_cases e : l = (s.cpu k).l "l"
      · rw [e] at hm; exact absurd hm (hmemL τ)
      · rw [hmemO l τ e] at hm; rw [hlts, ite_eq_right e] at hl
        rw [eo]; exact hL.memOn l τ hl hm
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c ((rUnl c τ).2 hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      have hne : s.g "on" τ ≠ (s.cpu k).l "l" := fun e => h1 (by rw [e]; exact hl0)
      rw [hlts, ite_eq_right hne, hmemO _ _ hne, eq]
      exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c ((rPri c τ).2 hc))⟩
    mem := fun l τ hl hm => by
      by_cases e : l = (s.cpu k).l "l"
      · rw [e] at hm; exact absurd hm (hmemL τ)
      · rw [hmemO l τ e] at hm; rw [hlts, ite_eq_right e] at hl
        obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl hm
        have hck : s'.cpu c = s.cpu c := by
          by_cases hck : c = k
          · subst hck; unfold appended sleeping at ha; omega
          · exact hcpu c hck
        refine ⟨c, ec', by rw [hck]; exact hll, by rw [hck]; exact ha, ?_⟩
        rw [hck, est]; exact hb
    spinMem := fun c hs hb => by
      have q := rPop c (Or.inr (Or.inr (Or.inl hs)))
      rw [q] at hs
      rw [est] at hb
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
      obtain ⟨hb, c', e, hs, hl⟩ := hL.movSpin c hm
      rw [est]
      exact ⟨hb, c', e, by rw [rPop' c' (Or.inr (Or.inr (Or.inl hs)))]; exact ⟨hs, hl⟩⟩
    cntOK := fun l hl hlo hhi => by
      by_cases e : l = (s.cpu k).l "l"
      · rw [hlts, ite_eq_left e, ec, hcnt0, total_of_empty hemp]
      · rw [hlts, ite_eq_right e] at hl ⊢
        rw [ec]; exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc))
          (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      have hc' := (rLow c l).1 hc
      have e : l ≠ (s.cpu k).l "l" := by
        intro e
        have hck : c = k := hsame c (inCrit_of_cntLow hc') (hc'.1.trans e)
        subst hck; unfold cntLow at hc'; omega
      rw [hlts, ite_eq_right e, ec]; exact hL.cntLowOK c l hc'
    cntHighOK := fun c l hc => by
      have hc' := (rHigh c l).1 hc
      have e : l ≠ (s.cpu k).l "l" := by
        intro e
        have hck : c = k := hsame c (inCrit_of_cntHigh hc') (hc'.1.trans e)
        subst hck; unfold cntHigh moving at hc'; omega
      rw [hlts, ite_eq_right e, ec]; exact hL.cntHighOK c l hc'
    actNE := fun l hl hw => by
      by_cases e : l = (s.cpu k).l "l"
      · exfalso; refine hw k ?_
        unfold emptyWin; rw [hk2, hk1]; exact ⟨e.symm, Or.inl ⟨by omega, by omega⟩⟩
      · rw [hlts, ite_eq_right e] at hl ⊢
        exact hL.actNE l hl (fun c hc => hw c ((rEmpty c l e).2 hc))
    carry := fun l hl hsw => by
      by_cases e : l = (s.cpu k).l "l"
      · refine ⟨k.val + 1, ⟨Or.inr ⟨k, ?_⟩, ?_⟩, ?_⟩
        · unfold transit; rw [hk2, hk1]
          exact ⟨e.symm, Or.inl ⟨Or.inl ⟨by omega, by omega⟩, hself⟩⟩
        · rw [es, hlts, ite_eq_left e, hts]
        · rintro τ' ⟨hm | ⟨c, htr⟩, -⟩
          · rw [e] at hm; exact absurd hm (hmemL τ')
          · by_cases hck : c = k
            · subst hck
              unfold transit moving poppedT at htr; rw [hk2, hk1] at htr
              obtain ⟨-, htr⟩ := htr
              rcases htr with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
              · exact h'.symm.trans hself
              · omega
              · omega
            · rw [hcpu c hck] at htr
              exact absurd (htr.1.trans e) (hcnot c (inCrit_of_transit htr) hck)
      · have hl' : s.g "lts" l ≠ 0 := by rw [hlts, ite_eq_right e] at hl; exact hl
        obtain ⟨τ, h1, h2⟩ := hL.carry l hl' (fun c hc => hsw c ((rSwap c l).2 hc))
        exact ⟨τ, (rCarrier l τ e).2 h1, fun τ' h' => h2 τ' ((rCarrier l τ' e).1 h')⟩
    carry0 := fun c l hl hc τ hcar => by
      have hc' := (rSwap c l).1 hc
      have e : l ≠ (s.cpu k).l "l" := by
        intro e
        have hck : c = k := hsame c (inCrit_of_swapWin hc') (hc'.1.trans e)
        subst hck; unfold swapWin at hc'; omega
      rw [hlts, ite_eq_right e] at hl
      exact hL.carry0 c l hl hc' τ ((rCarrier l τ e).1 hcar)
    sobjOK := fun l hl hw => by
      by_cases e : l = (s.cpu k).l "l"
      · exfalso; refine hw k ?_
        unfold sobjWin; rw [hk2, hk1, hlts, ite_eq_left e]; exact ⟨rfl, Or.inl rfl⟩
      · rw [hlts, ite_eq_right e] at hl hw ⊢
        rw [eso]; exact hL.sobjOK l hl (fun c hc => hw c (rSobj c _ hc))
    inactive := fun u hu hw => by
      have hu0 : u ≠ 0 := by
        intro e; refine hu 0 ?_
        rw [hlts, ite_eq_right (by omega), hL.ltsDead 0 (Or.inl rfl), e]
      have hu' : ∀ l, s.g "lts" l ≠ u := by
        intro l
        by_cases e : l = (s.cpu k).l "l"
        · rw [e, hl0]; exact Ne.symm hu0
        · have := hu l; rw [hlts, ite_eq_right e] at this; exact this
      have hi := hL.inactive u hu' (fun c hc => hw c (rSobj c u hc))
      simp only [et, ec, eso]; exact hi
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [rPop' c (Or.inr (Or.inr (Or.inr hc.1)))]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      by_cases e : l = (s.cpu k).l "l"
      · rw [hlts, ite_eq_left e]; exact (rLive _).2 hTlive
      · rw [hlts, ite_eq_right e] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [hlts, hlts] at e12; rw [hlts] at hl
      by_cases h1 : l1 = (s.cpu k).l "l" <;> by_cases h2 : l2 = (s.cpu k).l "l"
      · exact h1.trans h2.symm
      · rw [ite_eq_left h1, ite_eq_right h2] at e12; exact absurd e12.symm (hfree l2)
      · rw [ite_eq_right h1, ite_eq_left h2] at e12; exact absurd e12 (hfree l1)
      · rw [ite_eq_right h1, ite_eq_right h2] at e12; rw [ite_eq_right h1] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by
      rw [hlts, ite_eq_right (by omega)]; exact hL.ltsDead l hl
    zero := hL.zero }

end donation

/-! ## The donation (pc 23) -/

set_option maxHeartbeats 4000000 in
/-- The store of `lts`: the lock names the blocker's turnstile, which
no lock named and which holds nobody. -/
theorem step_23 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hlive : live s (k.val + 1) := ⟨k, rfl, by omega⟩
  have hT0 : (s.cpu k).l "ts" ≠ 0 := by
    obtain ⟨hts, -⟩ := (hC k).tsOwn hp
    rw [hid] at hts
    obtain ⟨c, ec, -⟩ := hL.ownLiveT _ hlive; rw [hts] at ec; omega
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  step_simp hp prog_eq
  refine Inv.frameL h k _ _ _ ?_ ?_ rfl ?_ ?_
    (ListsOK.donate h hL hC k hp _ (fun _ _ => rfl)
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp) (by simp)) ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · b_own hp
  · intro c hck
    refine (hC c).sameD (fun w i hw => by simp [Store.set_def, hw]) (fun hc => ?_)
    have hne : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => hck (h.sameLock hC c k hc hkin e)
    simp [Store.set_def, hne]

/-! No `sorry` beneath the step. -/

/-- info: 'Concurrency.Turnstile2.step_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_23

end Concurrency.Turnstile2
