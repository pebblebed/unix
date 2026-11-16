-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_sleep

/-!
# concurrency/lendlock_quiet.lean

The queue of a quiet lock, in the words of concurrency/lendlock.lean's
listing (PLAN.md, "G8c"): the simulator's `S:` (lendlock_sim.py), of
every state the listing reaches on at most MAX_CPUS CPUs (`n ≤
MAX_CPUS`), under SC, of a lock whose chain no CPU holds.

The shape is turnstile2_export.lean's `best_is_min`: there the
hypothesis is that no CPU on the lock is at a pc where `on` or `tpri`
lags the lists (`lagging`); here it is that no CPU holds the lock's
chain (`Holds`), and the one gives the other: an agent of
turnstile2.lean's program inside a chain section is a CPU of this
listing that holds that chain (`agent_holds`: the thread's agent by
`apc`, in the lock's own two sections; the second agent by `mpc`, in
a hop, its lock the hop's `l2`, or `x` read through the chain the
agent names, `mx`). With no agent in the lock's section, every
excuse of turnstile2_inv.lean's `ListsOK` that could speak of the
lock is gone, and each clause is read back across the relation.

`quiet_queue` (`QuietQueue`):

* `least`, `best`: `best_is_min`, the best level of the lock's
  turnstile the least level a thread that names the lock says, had
  by the head of that level;
* `named`: a thread that names the lock is queued on its turnstile
  at the level it says, and BLOCKED (`onMem`, `mem`);
* `queued`: a thread queued there names the lock and says its level
  (`memOn`, `memPri`);
* `nonempty`: the lock names a turnstile only while a thread names
  the lock (`actNE`); with `named`, exactly then;
* `count`, `tail`, `prev`: the count is the lists' total, the tail
  of a level its last thread, `tprev` the chain's mirror (`cntOK`,
  `tail`, `mirror`);
* `sobj`: the turnstile is marked with the lock (`sobjOK`; at the
  one pc where a release has handed the turnstile back and not yet
  unmarked it, the turnstile is carried by the thread it pops, which
  is no carrier of this lock: `carry`, `ownInj`, `popU`, `onClr`).

What `S:` checks and this does not say in its words: that the
enrolled threads are as many as the count (here: the count is the
lists' total, and the lists hold exactly the threads that name the
lock, `named` and `queued`, without repeats, `queue_lists`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model
open Concurrency.Turnstile2 (popping poppedT sleeping appended unlinked enrolling moving member
  carrier transit swapWin live inCrit iP iQ emptyWin cntLow cntHigh tailStale prevStale sobjWin)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## An agent in a chain section is a holder -/

theorem phiA_crit : ∀ p, p < 351 →
    ((14 ≤ phiA p ∧ phiA p ≤ 40) ∨ (48 ≤ phiA p ∧ phiA p ≤ 123)) → outerP p ∨ relP p := by
  decide +kernel

theorem phiM0_crit : ∀ p, p < 351 →
    ((14 ≤ phiM0 p ∧ phiM0 p ≤ 40) ∨ (48 ≤ phiM0 p ∧ phiM0 p ≤ 123)) → hopNewP p ∨ p = 182 := by
  decide +kernel

/-- **An agent inside a chain section is a CPU that holds the chain.**
The chain is named by the agent's lock. -/
theorem agent_holds (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (i : Fin (n + n)) (hc : Concurrency.Turnstile2.inCrit (s2.cpu i)) :
    ∃ j : Fin n, Holds (s.cpu j) ((s2.cpu i).l "l") := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  unfold Concurrency.Turnstile2.inCrit at hc
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hC := hR.cpu j
    have hN : (s.cpu j).pc < 351 := by
      refine Classical.byContradiction fun hN => ?_
      rw [hC.apc, phiA_out hN] at hc; omega
    have hr := phiA_crit _ hN (by rw [← hC.apc]; exact hc)
    refine ⟨j, Or.inl ⟨hr, l_of hR j ?_⟩⟩
    simp only [outerP, relP] at hr
    simp [lA, rg]; omega
  · have hC := hR.cpu j
    have hmpc := hC.mpc
    by_cases hx : hopOldP (s.cpu j).pc ∧ (s.cpu j).l "x" ≠ (s.cpu j).l "l"
    · refine ⟨j, Or.inr (Or.inr ⟨hx.1, hx.2, ?_⟩)⟩
      have hp : 122 ≤ (s2.cpu (mI j)).pc ∧ (s2.cpu (mI j)).pc ≤ 123 := by
        rw [hmpc]; unfold phiM; simp only [eq_true hx, ↓reduceIte]; split <;> omega
      have hb := (hC2 (mI j)).bChain (by omega)
      have hlr := (hC2 (mI j)).lRange (by omega)
      rw [hC.mx hx.1 hx.2] at hb
      have hxB := (h.cpu j).xB (by simp only [hopOldP] at hx; omega)
      exact chain_inj hxB.2 _ hlr.1 hlr.2 hb.symm
    · rw [hmpc] at hc
      unfold phiM at hc
      simp only [eq_false hx, ↓reduceIte] at hc
      have hN : (s.cpu j).pc < 351 := by
        refine Classical.byContradiction fun hN => ?_
        rw [phiM0_big (by omega)] at hc; omega
      rcases phiM0_crit _ hN hc with hr | hr
      · refine ⟨j, Or.inr (Or.inl ⟨hr, ?_⟩)⟩
        have := hC.lm "l2" (by simp only [hopNewP] at hr; simp [tracked, trM, bM, rg]; omega)
        simpa [ρm] using this
      · exact ((h.cpu j).dead (Or.inr hr)).elim

/-- With no holder of the lock's chain, no agent on the lock is in a
chain section. -/
theorem quiet_no_crit (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {l : Nat}
    (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) l) (i : Fin (n + n)) (e : (s2.cpu i).l "l" = l) :
    ¬ Concurrency.Turnstile2.inCrit (s2.cpu i) := fun hc => by
  obtain ⟨j, hj⟩ := agent_holds h hT hR i hc
  rw [e] at hj
  exact hq j hj

/-! ## The words the clauses read, the same in both -/

theorem scanFrom_congr {g g' : Store} (e : g' "head" = g "head") (u : Nat) :
    ∀ f q, Concurrency.Turnstile2.scanFrom g' u q f = Concurrency.Turnstile2.scanFrom g u q f := by
  intro f
  induction f with
  | zero => intro q; rfl
  | succ f ih => intro q; simp only [Concurrency.Turnstile2.scanFrom, e, ih]

theorem nxt_eq (hR : Rel s s2) : Concurrency.Turnstile2.Nxt s2.g = Concurrency.Turnstile2.Nxt s.g := by
  funext a b; simp only [Concurrency.Turnstile2.Nxt, hR.mem.lw "tnext" (by decide)]

theorem chain_back (hR : Rel s s2) {i : Nat} {L : List Nat}
    (h : Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" i) L) :
    Chain (Concurrency.Turnstile2.Nxt s2.g) (s2.g "head" i) L := by
  rw [nxt_eq hR, hR.mem.lw "head" (by decide)]; exact h

theorem total_zero {W : Nat → List Nat} {u : Nat}
    (h : ∀ p, p < Concurrency.Turnstile2.NPRIO → W (u * Concurrency.Turnstile2.NPRIO + p) = []) :
    Concurrency.Turnstile2.total W u = 0 := by
  rw [← Concurrency.Turnstile2.total_congr (W' := fun _ => []) (fun p hp => (h p hp).symm)]
  simp [Concurrency.Turnstile2.total, Concurrency.Turnstile2.NPRIO, List.range_succ]

/-! ## The queue of a quiet lock -/

/-- The simulator's `S:`, in the listing's words. -/
structure QuietQueue (s : Sys n) (l : Nat) : Prop where
  /-- `best_is_min`: the best level of the lock's turnstile is no
  worse than any level a thread that names the lock says; -/
  least : ∀ τ, s.g "on" τ = l →
    Concurrency.Turnstile2.bestLevel s.g (s.g "lts" l) ≤ s.g "tpri" τ
  /-- and below NPRIO it is had by that level's head, which names the
  lock and says the level. -/
  best : Concurrency.Turnstile2.bestLevel s.g (s.g "lts" l) < NPRIO →
    s.g "lts" l ≠ 0 ∧
    s.g "on" (s.g "head" (s.g "lts" l * NPRIO +
      Concurrency.Turnstile2.bestLevel s.g (s.g "lts" l))) = l ∧
    s.g "tpri" (s.g "head" (s.g "lts" l * NPRIO +
      Concurrency.Turnstile2.bestLevel s.g (s.g "lts" l))) =
      Concurrency.Turnstile2.bestLevel s.g (s.g "lts" l)
  /-- A thread that names the lock is queued on the lock's turnstile
  at the level it says, and BLOCKED. -/
  named : ∀ τ, s.g "on" τ = l → s.g "lts" l ≠ 0 ∧ s.g "tpri" τ < NPRIO ∧
    Concurrency.Turnstile2.onList s (s.g "lts" l * NPRIO + s.g "tpri" τ) τ ∧
    s.g "state" τ = BLOCKED
  /-- A thread queued there names the lock and says its level. -/
  queued : s.g "lts" l ≠ 0 → ∀ p τ, p < NPRIO →
    Concurrency.Turnstile2.onList s (s.g "lts" l * NPRIO + p) τ →
    s.g "on" τ = l ∧ s.g "tpri" τ = p
  /-- The lock names a turnstile only while a thread names the lock. -/
  nonempty : s.g "lts" l ≠ 0 → ∃ τ, s.g "on" τ = l
  /-- The count is the lists' total. -/
  count : s.g "lts" l ≠ 0 → ∀ W : Nat → List Nat, (∀ p, p < NPRIO →
      Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" (s.g "lts" l * NPRIO + p))
        (W (s.g "lts" l * NPRIO + p))) →
    s.g "cnt" (s.g "lts" l) = Concurrency.Turnstile2.total W (s.g "lts" l)
  /-- The tail of a level is its last thread. -/
  tail : s.g "lts" l ≠ 0 → ∀ p L, p < NPRIO →
    Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" (s.g "lts" l * NPRIO + p)) L →
    s.g "tail" (s.g "lts" l * NPRIO + p) = L.getLast?.getD 0
  /-- `tprev` is the chain's mirror. -/
  prev : s.g "lts" l ≠ 0 → ∀ p L l1 b l2, p < NPRIO →
    Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" (s.g "lts" l * NPRIO + p)) L →
    L = l1 ++ b :: l2 → s.g "tprev" b = l1.getLast?.getD 0
  /-- The turnstile is marked with the lock. -/
  sobj : s.g "lts" l ≠ 0 → s.g "sobj" (s.g "lts" l) = l

/-! ## The hand-back -/

/-- A carrier of a lock is a live thread. -/
theorem carrier_live {m : Nat} {t : Sys m} (hi : Concurrency.Turnstile2.Inv t)
    {W : Nat → List Nat} (hL : Concurrency.Turnstile2.ListsOK t W)
    (hC : ∀ c, Concurrency.Turnstile2.CpuOK t.g W (t.cpu c)) {l τ : Nat}
    (hl0 : t.g "lts" l ≠ 0) (h : carrier t W l τ) : live t τ := by
  rcases h.1 with hm | ⟨c, hc, hr⟩
  · obtain ⟨c', e, -, hr, -⟩ := hL.mem l τ hl0 hm
    exact ⟨c', e, by unfold appended sleeping at hr; omega⟩
  · rcases hr with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
    · have e : (t.cpu c).id + 1 = τ := by rw [← hs, (hC c).self (by omega)]
      rw [hi.ids c] at e
      exact ⟨c, e, by omega⟩
    · obtain ⟨c', e, hs'⟩ := hL.popSpin c (by unfold popping; omega)
      rw [hs] at e
      exact ⟨c', e, by unfold sleeping at hs'; omega⟩
    · obtain ⟨-, c', e, hs', -⟩ := hL.movSpin c hp
      rw [hs] at e
      exact ⟨c', e, by unfold sleeping at hs'; omega⟩

/-- At the hand-back (turnstile2.lean's 75: the lock no longer names
the turnstile, which is not yet unmarked), the turnstile is no other
lock's: the thread the release pops carries it, and that thread is no
carrier of another lock. -/
theorem t2_handback {m : Nat} {t : Sys m} (hi : Concurrency.Turnstile2.Inv t) (c : Fin m)
    (hp : (t.cpu c).pc = 75) (l : Nat) (hl : t.g "lts" l = (t.cpu c).l "ts")
    (hl0 : t.g "lts" l ≠ 0) (hsw : ∀ c', ¬ swapWin (t.cpu c') l) : (t.cpu c).l "l" = l := by
  obtain ⟨W, hL, hC⟩ := hi.lists
  refine Classical.byContradiction fun hne => ?_
  have hkeep := (hC c).lastKeeps (by omega)
  have hpop : popping (t.cpu c) := by unfold popping; omega
  have hpt : poppedT (t.cpu c) = (t.cpu c).l "t" := by
    unfold poppedT; rw [ite_eq_right (by omega)]
  obtain ⟨c1, e1, hs1⟩ := hL.popSpin c hpop
  rw [hpt] at e1
  have liveT : live t ((t.cpu c).l "t") := ⟨c1, e1, by unfold sleeping at hs1; omega⟩
  obtain ⟨τ, hcar, -⟩ := hL.carry l hl0 hsw
  have hτ : τ = (t.cpu c).l "t" := by
    refine Classical.byContradiction fun hne' => ?_
    refine hL.ownInj τ _ (carrier_live hi hL hC hl0 hcar) liveT hne' (fun c3 ⟨h88, hw⟩ => ?_)
      (by rw [hcar.2, hkeep, hl])
    rcases hw with ⟨-, h3⟩ | ⟨h3, -⟩
    · obtain ⟨-, j, -, hj⟩ := (hC c3).partner (by omega)
      rw [h3] at hj
      exact hL.popNot c hpop _ (by rw [hpt]; exact hj)
    · have hpop3 : popping (t.cpu c3) := by unfold popping; omega
      have := hL.popU c3 c hpop3 hpop (by
        rw [hpt]; unfold poppedT; rw [ite_eq_left ⟨by omega, by omega⟩]; exact h3)
      subst this; omega
  subst hτ
  rcases hcar.1 with ⟨p, -, hm⟩ | ⟨c'', hc, hr⟩
  · exact hL.popNot c hpop _ (by rw [hpt]; exact hm)
  · rcases hr with ⟨hp', hs⟩ | ⟨hp', hs⟩ | ⟨hp', hs⟩
    · have e : (t.cpu c'').id + 1 = (t.cpu c).l "t" := by rw [← hs, (hC c'').self (by omega)]
      rw [hi.ids c''] at e
      have : c'' = c1 := Fin.ext (by omega)
      subst this
      unfold sleeping at hs1; omega
    · have := hL.popU c'' c (by unfold popping; omega) hpop (by rw [hpt]; exact hs)
      subst this
      exact hne hc
    · have h1 := ((hC c'').onT (by unfold moving at hp'; omega)).1
      have h2 := (hC c).onClr (by omega)
      rw [hs] at h1
      rw [hpt, h1] at h2
      have := (hC c'').lRange (by unfold moving at hp'; omega)
      omega

/-- **The queue of a quiet lock** (the simulator's `S:`). Of a lock
whose chain no CPU holds. -/
theorem quiet_queue (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    {l : Nat} (hl0 : l ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) l) : QuietQueue s l := by
  obtain ⟨hI, -, s2, hr, hR⟩ := vinv_reach hn h
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC⟩ := hT.lists
  have noC := quiet_no_crit hI hT hR hq
  have noLag : ∀ c, (s2.cpu c).l "l" = l → ¬ Concurrency.Turnstile2.lagging (s2.cpu c) :=
    fun c e hlag => noC c e (Concurrency.Turnstile2.inCrit_of_lagging hlag)
  have mw : ∀ w, wL w = true → ∀ i, s2.g w i = s.g w i := hR.mem.lw
  have hon : ∀ τ, s2.g "on" τ = s.g "on" τ := mw "on" (by decide)
  have hlts : ∀ x, s2.g "lts" x = s.g "lts" x := mw "lts" (by decide)
  have htpri : ∀ x, s2.g "tpri" x = s.g "tpri" x := mw "tpri" (by decide)
  have hhead : ∀ x, s2.g "head" x = s.g "head" x := mw "head" (by decide)
  have hbest : ∀ u, Concurrency.Turnstile2.bestLevel s2.g u =
      Concurrency.Turnstile2.bestLevel s.g u :=
    fun u => scanFrom_congr (funext hhead) u _ _
  have noex : ∀ τ, s2.g "on" τ = l → ∀ c,
      ¬ (unlinked (s2.cpu c) τ ∨ enrolling (s2.cpu c) τ ∨
        Concurrency.Turnstile2.priStale (s2.cpu c) τ) :=
    fun τ hon' c hx => by
      obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on (agents_le hn) hr hon' hx
      exact noLag c e hlag
  have sameL : ∀ c, s2.g "lts" ((s2.cpu c).l "l") = (s2.cpu c).l "ts" →
      (s2.cpu c).l "ts" = s.g "lts" l → s.g "lts" l ≠ 0 → (s2.cpu c).l "l" = l :=
    fun c h1 h2 h3 => hL.ltsInj _ _ (by rw [h1, h2]; exact h3) (by rw [h1, h2, hlts])
  have hbm := Concurrency.Turnstile2.best_is_min (agents_le hn) hr hl0 noLag
  refine ⟨fun τ hτ => ?_, fun hb => ?_, fun τ hτ => ?_, fun hl' p τ hp hon' => ?_,
    fun hl' => ?_, fun hl' W' hW' => ?_, fun hl' p L hp hc => ?_,
    fun hl' p L l1 b l2 hp hc eL0 => ?_, fun hl' => ?_⟩
  · have := hbm.1 τ (by rw [hon]; exact hτ)
    rwa [hbest, hlts, htpri] at this
  · obtain ⟨a, b, c⟩ := hbm.2 (by rw [hbest, hlts]; exact hb)
    rw [hbest, hlts, hhead, hon] at b
    rw [hbest, hlts, hhead, htpri] at c
    exact ⟨by rw [← hlts]; exact a, b, c⟩
  · have hτ2 : s2.g "on" τ = l := by rw [hon]; exact hτ
    have hne : s2.g "on" τ ≠ 0 := by rw [hτ2]; exact hl0
    obtain ⟨h1, h2, h3⟩ := hL.onMem τ hne (fun c hc => noex τ hτ2 c (Or.inl hc))
      (fun c hc => noex τ hτ2 c (Or.inr (Or.inl hc)))
    obtain ⟨hlt, hm⟩ := h3 (fun c hc => noex τ hτ2 c (Or.inr (Or.inr hc)))
    rw [hτ2] at h1 h2 hm
    obtain ⟨c, e, hcl, hr', hb⟩ := hL.mem l τ h1 h2
    have hb' := hb (by
      rcases hr' with hr' | hr'
      · by_cases h40 : (s2.cpu c).pc = 40
        · exact Or.inl h40
        · exact absurd (by unfold inCrit; unfold appended at hr'; omega) (noC c hcl)
      · exact Or.inr hr')
    obtain ⟨j, rfl⟩ := real_agent hR (i := c) (by unfold appended sleeping at hr'; omega)
    rw [← e, aI_val, hR.mem.st _ (by omega)] at hb'
    have hch := hL.chain (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + s2.g "tpri" τ)
    rw [nxt_eq hR, hhead, hlts, htpri] at hch
    rw [hlts, htpri] at hm
    refine ⟨by rw [← hlts]; exact h1, by rw [← htpri]; exact hlt, ⟨_, hch, hm⟩, ?_⟩
    rw [← e, aI_val]; exact mask_eq_zero.1 hb'
  · obtain ⟨L, hc, hm⟩ := hon'
    have hl2 : s2.g "lts" l ≠ 0 := by rw [hlts]; exact hl'
    have hc2 := chain_back hR hc
    rw [← hlts] at hc2
    rw [hL.chain_eq hc2] at hm
    have h1 := hL.memOn l τ hl2 ⟨p, hp, hm⟩
    have h2 := hL.memPri l p τ hp hl2 hm (fun c hc => noex τ h1 c (Or.inr (Or.inr hc)))
    exact ⟨by rw [← hon]; exact h1, by rw [← htpri]; exact h2⟩
  · have hl2 : s2.g "lts" l ≠ 0 := by rw [hlts]; exact hl'
    have hpos := hL.actNE l hl2 (fun c hc => noC c hc.1 (by
      unfold emptyWin at hc; unfold inCrit; unfold moving at hc; omega))
    obtain ⟨p, hp, hne⟩ : ∃ p, p < Concurrency.Turnstile2.NPRIO ∧
        W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + p) ≠ [] :=
      Classical.byContradiction fun hno => by
        have := total_zero (W := W) (u := s2.g "lts" l)
          (fun p hp => Classical.byContradiction fun hne => hno ⟨p, hp, hne⟩)
        omega
    obtain ⟨τ, L', e⟩ : ∃ τ L', W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + p) = τ :: L' := by
      cases hW : W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + p) with
      | nil => exact absurd hW hne
      | cons a L' => exact ⟨a, L', rfl⟩
    have hm : τ ∈ W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + p) := by rw [e]; simp
    exact ⟨τ, by rw [← hon]; exact hL.memOn l τ hl2 ⟨p, hp, hm⟩⟩
  · have hl2 : s2.g "lts" l ≠ 0 := by rw [hlts]; exact hl'
    have hcnt := hL.cntOK l hl2 (fun c hc => noC c hc.1 (by unfold cntLow at hc; unfold inCrit; omega))
      (fun c hc => noC c hc.1 (by unfold cntHigh moving at hc; unfold inCrit; omega))
    rw [mw "cnt" (by decide), hlts] at hcnt
    rw [hcnt]
    exact (Concurrency.Turnstile2.total_congr fun p hp => hL.chain_eq (chain_back hR (hW' p hp))).symm
  · have eL := hL.chain_eq (chain_back hR hc)
    rw [eL, ← mw "tail" (by decide)]
    refine hL.tail _ fun c hst => ?_
    rcases hst with ⟨e, hpc⟩ | ⟨e, -, hpc⟩
    · obtain ⟨h1, -⟩ := (hC c).tsActive (by omega)
      have hp' := (hC c).pRange (by omega)
      unfold iP at e
      have : (s2.cpu c).l "ts" = s.g "lts" l := by
        unfold Concurrency.Turnstile2.NPRIO at e hp'; unfold NPRIO Concurrency.Lend.NPRIO at hp e
        omega
      exact noC c (sameL c h1 this hl') (by unfold inCrit; omega)
    · obtain ⟨h1, -⟩ := (hC c).tsActive (by omega)
      have hq' : (s2.cpu c).l "q" < Concurrency.Turnstile2.NPRIO := by
        rcases hpc with hpc | hpc | hpc | hpc | hpc | hpc
        all_goals first
          | exact (hC c).qLtW (by omega)
          | exact (hC c).qLt (by omega)
      unfold iQ at e
      have : (s2.cpu c).l "ts" = s.g "lts" l := by
        unfold Concurrency.Turnstile2.NPRIO at e hq'; unfold NPRIO Concurrency.Lend.NPRIO at hp e
        omega
      exact noC c (sameL c h1 this hl') (by unfold inCrit; omega)
  · have eL := hL.chain_eq (chain_back hR hc)
    rw [← mw "tprev" (by decide)]
    refine hL.mirror _ l1 b l2 (by rw [← eL]; exact eL0) fun c hps => ?_
    obtain ⟨hb0, hn', hpc⟩ := hps
    have hbW : b ∈ W (s.g "lts" l * NPRIO + p) := by rw [← eL, eL0]; simp
    have hbq : b ∈ W (iQ (s2.cpu c)) ∧ (s2.cpu c).l "q" < Concurrency.Turnstile2.NPRIO := by
      by_cases h1 : (s2.cpu c).pc = 64 ∨ (s2.cpu c).pc = 66 ∨ (s2.cpu c).pc = 69
      · obtain ⟨g1, -, g3⟩ := (hC c).gapW (by omega)
        refine ⟨?_, g3⟩
        rw [← hn', ← g1]
        exact (hL.chain _).head_mem (by rw [g1, hn']; exact hb0)
      · obtain ⟨l1', l2', e1, -, e3⟩ := (hC c).gap (by omega)
        refine ⟨?_, (hC c).qLt (by omega)⟩
        rw [e1]
        cases l2' with
        | nil => simp at e3; exact absurd (hn'.symm.trans e3) hb0
        | cons x xs =>
          simp at e3
          rw [← hn', e3]; simp
    have hi := hL.disj _ _ b hbq.1 hbW
    unfold iQ at hi
    obtain ⟨h1, -⟩ := (hC c).tsActive (by omega)
    have hq' := hbq.2
    have : (s2.cpu c).l "ts" = s.g "lts" l := by
      unfold Concurrency.Turnstile2.NPRIO at hi hq'; unfold NPRIO Concurrency.Lend.NPRIO at hp hi
      omega
    exact noC c (sameL c h1 this hl') (by unfold inCrit; omega)
  · have hl2 : s2.g "lts" l ≠ 0 := by rw [hlts]; exact hl'
    rw [← mw "sobj" (by decide), ← hlts]
    refine hL.sobjOK l hl2 fun c ⟨hts, hpc⟩ => ?_
    rcases hpc with hpc | hpc
    · obtain ⟨h1, -⟩ := (hC c).tsActive (by omega)
      exact noC c (sameL c h1 (by rw [hts, hlts]) hl') (by unfold inCrit; omega)
    · have := t2_handback hT c hpc l (by rw [hts]) hl2
        (fun c' hsw => noC c' hsw.1 (by unfold inCrit; unfold swapWin at hsw; omega))
      exact noC c this (by unfold inCrit; omega)

/-- info: 'Concurrency.LendLock.quiet_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_queue

end Concurrency.LendLock
