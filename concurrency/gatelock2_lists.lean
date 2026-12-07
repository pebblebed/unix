-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_scan
import concurrency.turnstile2_named

/-!
# concurrency/gatelock2_lists.lean

What the joint view and joining-line invariant
(concurrency/gatelock2_view_step.lean) give of
concurrency/gatelock2.lean's listing, in the listing's own words,
for every state reached on at most `MAX_CPUS = 8` CPUs under SC.
This is concurrency/gatelock_lists.lean at this listing's pcs
(gatelock2_renum.py), on gatelock2_scan.lean's `vinv_reach`. What
differs is the second walk, of the release that has lost the gate's
retake (318 to 459): `JoiningLine` and `DeadUntouched` say of its
re-check, mover and hops (428 to 431, 434 to 458, 319) what they
say of the enroller's, and a mover's window in turnstile2's program
is either walk's. The statements' ranges are in the definitions
below.

* `view_reach`, `claim_reach`, `view_inv`: the state is seen as a
  reachable state of turnstile2.lean's program and satisfies the
  joining-line invariant.
* `on_real`: every nonzero `on[τ]` is of a real thread.
* `wake_finds_blocked`: the wake's compare-and-swap of the state
  finds its thread `BLOCKED`.
* `queue_lists`: every level of every turnstile is a list by
  `tnext` from its head, without repeats, and no thread is on two.
* `joining_line`: past a pass of the hop's re-check, in either
  walk, `on[o] = l2`, `ch = cls[l2] + 1`, and `l2` is alive.
* `retire_clean_queue`: every dead lock has no owner, no turnstile,
  no thread enrolled and no CPU holding a reference.
* `dead_untouched`: every lock in active use is alive.
* `recycle_clean_rest`: a thread recycling its record is off `on`,
  not `BLOCKED`, off every queue list, not being popped or moved,
  holds no chain and no lock reference.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-- **The view, of every reachable state.** -/
theorem view_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    View s :=
  (vinv_reach hn h).view

/-- **The joining-line invariant (`K:`), of every reachable state.** -/
theorem claim_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Claim s :=
  (vinv_reach hn h).claim

/-- The view with `turnstile2.lean`'s invariant of the state seen. -/
theorem view_inv (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    ∃ s2 : Sys (n + n), Rel s s2 ∧ Concurrency.Turnstile2.Inv s2 ∧
      Reach Concurrency.Turnstile2.prog (init (n + n)) s2 := by
  obtain ⟨s2, hr, hR⟩ := view_reach hn h
  exact ⟨s2, hR, Concurrency.Turnstile2.inv_reach (agents_le hn) hr, hr⟩

/-- Mover agents (`mI k`) are never asleep in `turnstile2`, so `on[n + k + 1] = 0`. -/
theorem mover_on_zero (hn : n ≤ MAX_CPUS) {s2 : Sys (n + n)}
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (k : Fin n) : s2.g "on" ((mI k).val + 1) = 0 := by
  have hpc : (s2.cpu (mI k)).pc ≤ 17 ∨ 46 ≤ (s2.cpu (mI k)).pc := by
    rw [(hR.cpu k).mpc]
    have := phiM_range (s.cpu k).pc
    omega
  exact Concurrency.Turnstile2.awake_off (agents_le hn) hr (mI k) hpc

/-- Any thread `τ` with `on[τ] ≠ 0` is a real CPU's thread (`1 ≤ τ ≤ n`). -/
theorem on_real (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) {τ : Nat}
    (hon : s.g "on" τ ≠ 0) : ∃ j : Fin n, j.val + 1 = τ := by
  obtain ⟨s2, hR, hT, hr⟩ := view_inv hn h
  obtain ⟨W, hL, -⟩ := hT.lists
  have hon2 : s2.g "on" τ ≠ 0 := by rw [hR.mem.lw "on" (by decide)]; exact hon
  have hlive : Concurrency.Turnstile2.live s2 τ :=
    Classical.byContradiction fun hnl => hon2 (hL.ownDead τ hnl).2
  obtain ⟨i, hi, -⟩ := hlive
  by_cases hlt : i.val < n
  · exact ⟨⟨i.val, hlt⟩, hi⟩
  · have hlt2 : i.val - n < n := by omega
    let k : Fin n := ⟨i.val - n, hlt2⟩
    have e : i = mI k := Fin.ext (by simp [mI, k]; omega)
    have hz := mover_on_zero hn hr hR k
    rw [← e, hi] at hz
    exact absurd hz hon2

/-- A wake's compare-and-swap (pc 547) finds its thread `BLOCKED`. -/
def WakeFindsBlocked (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 547 → s.g "state" ((s.cpu c).l "t") = BLOCKED

/-- **A wake finds its thread `BLOCKED`.** The thread a release popped
(`461..547`) is asleep and stays `BLOCKED` until the popper's CAS at pc `547`. -/
theorem wake_finds_blocked (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) : WakeFindsBlocked s := by
  intro c hp
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu c
  have hp2 : (s2.cpu (aI c)).pc = 92 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI c)).l "t" = (s.cpu c).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI c)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hle : (s.cpu c).l "t" ≤ n := by
    have := popped_real hR hL (aI c) hpop
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  have hb := (hC2 (aI c)).blockedT hpop
  simp only [Concurrency.Turnstile2.poppedT, hp2, ht] at hb
  have hb' : s2.g "state" ((s.cpu c).l "t") = 0 := hb
  rw [hR.mem.st _ hle] at hb'
  exact mask_eq_zero.1 hb'

/-- The queue's lists: a witness of every level of every turnstile. -/
def QueueLists (s : Sys n) : Prop :=
  ∃ W : Nat → List Nat,
    (∀ i, Chain (Concurrency.Turnstile2.Nxt s.g) (s.g "head" i) (W i)) ∧
    (∀ i, (W i).Nodup) ∧ ∀ i i' τ, τ ∈ W i → τ ∈ W i' → i = i'

/-- **The queue's lists.** -/
theorem queue_lists (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) : QueueLists s := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, hL, -⟩ := hT.lists
  have e : Concurrency.Turnstile2.Nxt s2.g = Concurrency.Turnstile2.Nxt s.g := by
    funext a b; simp only [Concurrency.Turnstile2.Nxt, hR.mem.lw "tnext" (by decide)]
  refine ⟨W, fun i => ?_, hL.nodup, hL.disj⟩
  have := hL.chain i
  rw [e, hR.mem.lw "head" (by decide)] at this
  exact this

/-! ## Joining line (`A:`) -/

/-- **`A:`** — past a pass of the hop's re-check (`209..212` or
`215..239`, and in the losing release's walk `428..431` or
`434..458`), `o` is enrolled on `l2`, `ch` is `l2`'s chain, and `l2`
is alive. -/
def JoiningLine (s : Sys n) : Prop :=
  ∀ c : Fin n,
    ((209 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 212) ∨ (215 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 239) ∨
      (428 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 431) ∨ (434 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 458)) →
    s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" ∧
    (s.cpu c).l "ch" = s.g "cls" ((s.cpu c).l "l2") + 1 ∧
    s.g "gets" ((s.cpu c).l "l2") % 2 = 0

/-- **The joining line (`A:`).** -/
theorem joining_line (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    JoiningLine s :=
  fun c hpc => ((claim_reach hn h).cpu c).passK hpc

/-! ## Retire cleanliness (`X:`, queue half) & dead-lock isolation (`D:`) -/

/-- A CPU with `inUse` holds a reference on its lock `l`, so `l` is alive (`gets[l] % 2 = 0`). -/
theorem inUse_alive (hI : Inv s) {c : Fin n} (hu : inUse (s.cpu c)) :
    s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
  Classical.byContradiction fun hodd => by
    have h1 : s.g "gets" ((s.cpu c).l "l") % 2 = 1 := by omega
    have hzero := (hI.life.dead _ h1).1
    have hge := cpuSum_ge s.cpu (fun c' => (useL c').count ((s.cpu c).l "l")) c
    have hpos : 1 ≤ (useL (s.cpu c)).count ((s.cpu c).l "l") := by simp [useL, hu]
    omega

/-- An owned lock (`owner[y] ≠ 0`) is alive (`gets[y] % 2 = 0`). -/
theorem owned_alive (hI : Inv s) {y : Nat} (ho : s.g "owner" y ≠ 0) :
    s.g "gets" y % 2 = 0 :=
  Classical.byContradiction fun hodd => by
    have h1 : s.g "gets" y % 2 = 1 := by omega
    exact ho (hI.life.dead y h1).2.1

set_option maxRecDepth 100000 in
/-- `gets[0]` is never modified (every lock touched is in `1..NLOCKS`). -/
theorem gets_zero (h : Reach prog (init n) s) : s.g "gets" 0 = 0 := by
  induction h with
  | refl => rfl
  | @next s' k v hr ih =>
    have hI' := inv_reach hr
    cases hx : ((s'.cpu k).pc == 10 || (s'.cpu k).pc == 587 || (s'.cpu k).pc == 595) with
    | false => rw [step_keeps_w getsWTbl k v hx]; exact ih
    | true =>
      have hx' : (s'.cpu k).pc = 10 ∨ (s'.cpu k).pc = 587 ∨ (s'.cpu k).pc = 595 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp
      · have hl := (hI'.cpu k).lRange (by omega)
        have hne : (0 : Nat) ≠ (s'.cpu k).l "l" := by omega
        rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
        simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne, ih]
      · have hrl := (hI'.cpu k).rlRange (by omega)
        have hne : (0 : Nat) ≠ (s'.cpu k).l "rl" := by omega
        rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
        simp only [execInstr, Ref.eval, Ref.at, Expr.eval]
        by_cases hcas : s'.g "gets" ((s'.cpu k).l "rl") = (s'.cpu k).l "rp" <;>
          simp [hcas, Store.set_def, hne, ih]
      · have hrl := (hI'.cpu k).rlRange (by omega)
        have hne : (0 : Nat) ≠ (s'.cpu k).l "rl" := by omega
        rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
        simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne, ih]

set_option maxRecDepth 100000 in
/-- Helper: if `phiA p` is in `emptyWin`'s pcs, then `inUse` holds and `lA p = true`. -/
private theorem phiA_emptyWin_inUse {p : Nat}
    (he : (24 ≤ phiA p ∧ phiA p ≤ 30) ∨ phiA p = 32 ∨ phiA p = 64 ∨
      (66 ≤ phiA p ∧ phiA p ≤ 74) ∨ (107 ≤ phiA p ∧ phiA p ≤ 121)) :
    ((54 ≤ p ∧ p ≤ 254) ∨ (272 ≤ p ∧ p ≤ 557)) ∧ lA p = true := by
  have hdec : ∀ q, q < 598 →
      (((24 ≤ phiA q ∧ phiA q ≤ 30) ∨ phiA q = 32 ∨ phiA q = 64 ∨
        (66 ≤ phiA q ∧ phiA q ≤ 74) ∨ (107 ≤ phiA q ∧ phiA q ≤ 121)) →
      ((54 ≤ q ∧ q ≤ 254) ∨ (272 ≤ q ∧ q ≤ 557)) ∧ lA q = true) := by
    decide +kernel
  by_cases hlt : p < 598
  · exact hdec p hlt he
  · have h3 : phiA p = 3 := by
      simp only [phiA]
      repeat (first | rfl | (rw [ite_eq_right (fun h => by omega)]))
    omega

set_option maxRecDepth 100000 in
/-- Helper: if `phiM p` is in `emptyWin`, then `p` is in a mover's
window (`215..238` or `434..457`), where `bM p = true`. -/
private theorem phiM_emptyWin_pass {p : Nat}
    (he : (24 ≤ phiM p ∧ phiM p ≤ 30) ∨ phiM p = 32 ∨ phiM p = 64 ∨
      (66 ≤ phiM p ∧ phiM p ≤ 74) ∨ (107 ≤ phiM p ∧ phiM p ≤ 121)) :
    ((215 ≤ p ∧ p ≤ 238) ∨ (434 ≤ p ∧ p ≤ 457)) ∧ bM p = true := by
  have hdec : ∀ q, q < 598 →
      (((24 ≤ phiM q ∧ phiM q ≤ 30) ∨ phiM q = 32 ∨ phiM q = 64 ∨
        (66 ≤ phiM q ∧ phiM q ≤ 74) ∨ (107 ≤ phiM q ∧ phiM q ≤ 121)) →
      ((215 ≤ q ∧ q ≤ 238) ∨ (434 ≤ q ∧ q ≤ 457)) ∧ bM q = true) := by
    decide +kernel
  by_cases hlt : p < 598
  · exact hdec p hlt he
  · have h3 : phiM p = 3 := by
      simp only [phiM]
      repeat (first | rfl | (rw [ite_eq_right (fun h => by omega)]))
    omega

/-- Helper: `0 < total W ts` yields a level `p < Turnstile2.NPRIO` with a member. -/
private theorem total_pos_mem {W : Nat → List Nat} {ts : Nat}
    (hpos : 0 < Concurrency.Turnstile2.total W ts) :
    ∃ p τ, p < Concurrency.Turnstile2.NPRIO ∧ τ ∈ W (ts * Concurrency.Turnstile2.NPRIO + p) := by
  unfold Concurrency.Turnstile2.total at hpos
  simp only [Concurrency.Turnstile2.NPRIO, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at hpos ⊢
  by_cases h0 : (W (ts * 4)).length > 0
  · obtain ⟨τ, _, hmem⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0)
    exact ⟨0, τ, by omega, by simp [hmem]⟩
  · by_cases h1 : (W (ts * 4 + 1)).length > 0
    · obtain ⟨τ, _, hmem⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h1)
      exact ⟨1, τ, by omega, by simp [hmem]⟩
    · by_cases h2 : (W (ts * 4 + 2)).length > 0
      · obtain ⟨τ, _, hmem⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h2)
        exact ⟨2, τ, by omega, by simp [hmem]⟩
      · have h3 : (W (ts * 4 + 3)).length > 0 := by omega
        obtain ⟨τ, _, hmem⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h3)
        exact ⟨3, τ, by omega, by simp [hmem]⟩

/-- **`X:` (queue half)** — every dead lock (`gets[y] % 2 = 1`) has no owner,
no turnstile (`lts[y] = 0`), no thread enrolled (`on[τ] ≠ y`), and no CPU
holding a reference on it (`inUse`). -/
def RetireCleanQueue (s : Sys n) : Prop :=
  ∀ y, s.g "gets" y % 2 = 1 →
    s.g "owner" y = 0 ∧ s.g "lts" y = 0 ∧
    (∀ τ, s.g "on" τ ≠ y) ∧
    (∀ c : Fin n, ¬ (inUse (s.cpu c) ∧ (s.cpu c).l "l" = y))

/-- **Retire queue cleanliness (`X:`, queue half).** -/
theorem retire_clean_queue (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    RetireCleanQueue s := by
  intro y hdead
  have hI := inv_reach h
  have hK := claim_reach hn h
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, hL, -⟩ := hT.lists
  have hown : s.g "owner" y = 0 := (hI.life.dead y hdead).2.1
  have hnoUse : ∀ c : Fin n, ¬ (inUse (s.cpu c) ∧ (s.cpu c).l "l" = y) := by
    intro c ⟨hu, el⟩
    have hal := inUse_alive hI hu
    rw [el] at hal; omega
  have hnoOn : ∀ τ, s.g "on" τ ≠ y := by
    intro τ heq
    by_cases hy0 : y = 0
    · subst hy0
      have h0 := gets_zero h
      omega
    · obtain ⟨j, hj⟩ := on_real hn h (by rw [heq]; exact hy0)
      have h1 : s.g "on" ((s.cpu j).id + 1) = y := by rw [hI.ids j, hj]; exact heq
      obtain ⟨hp1, hp2, hl⟩ := (hK.cpu j).asleep (by rw [h1]; exact hy0)
      exact hnoUse j ⟨Or.inr (Or.inl ⟨by omega, by omega⟩),
        hl.symm.trans h1⟩
  have hnoLts : s.g "lts" y = 0 := Classical.byContradiction fun hlts => by
    have hlts2 : s2.g "lts" y ≠ 0 := by rw [hR.mem.lw "lts" (by decide)]; exact hlts
    have hnoEW : ∀ i : Fin (n + n), ¬ Concurrency.Turnstile2.emptyWin (s2.cpu i) y := by
      intro i hew
      obtain ⟨el, hpc⟩ := hew
      unfold Concurrency.Turnstile2.moving at hpc
      by_cases hlt : i.val < n
      · let c : Fin n := ⟨i.val, hlt⟩
        have ei : i = aI c := Fin.ext rfl
        rw [ei] at el hpc
        have hC := hR.cpu c
        rw [hC.apc] at hpc
        obtain ⟨hin, hla⟩ := phiA_emptyWin_inUse (p := (s.cpu c).pc) (by omega)
        have hll : (s2.cpu (aI c)).l "l" = (s.cpu c).l "l" := by
          simpa [ρa] using hC.la "l" (by simp [tracked, trA, hla])
        rw [hll] at el
        rcases hin with hin | hin
        · exact hnoUse c ⟨Or.inr (Or.inl ⟨by omega, hin.2⟩), el⟩
        · exact hnoUse c ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hin))))), el⟩
      · have hlt2 : i.val - n < n := by omega
        let c : Fin n := ⟨i.val - n, hlt2⟩
        have ei : i = mI c := Fin.ext (by simp [mI, c]; omega)
        rw [ei] at el hpc
        have hC := hR.cpu c
        rw [hC.mpc] at hpc
        obtain ⟨hpass, hbm⟩ := phiM_emptyWin_pass (p := (s.cpu c).pc) (by omega)
        have hll : (s2.cpu (mI c)).l "l" = (s.cpu c).l "l2" := by
          simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, hbm])
        rw [hll] at el
        have hal := ((hK.cpu c).passK (by omega)).2.2
        rw [el] at hal; omega
    have hpos := hL.actNE y hlts2 hnoEW
    obtain ⟨p, τ, hp, hmem⟩ := total_pos_mem hpos
    have hon2 := hL.memOn y τ hlts2 ⟨p, hp, hmem⟩
    rw [hR.mem.lw "on" (by decide)] at hon2
    exact hnoOn τ hon2
  exact ⟨hown, hnoLts, hnoOn, hnoUse⟩

/-- **`D:` (dead-lock isolation)** — every lock actively held, waited on, walked at
(`pc = 100 ∨ pc = 319 ∨ hopOldP`), or targeted by a passing hop is alive (`gets % 2 = 0`). -/
def DeadUntouched (s : Sys n) : Prop :=
  (∀ c : Fin n, inUse (s.cpu c) → s.g "gets" ((s.cpu c).l "l") % 2 = 0) ∧
  (∀ c : Fin n, ((s.cpu c).pc = 100 ∨ (s.cpu c).pc = 319 ∨ hopOldP (s.cpu c).pc) →
    s.g "gets" ((s.cpu c).l "x") % 2 = 0) ∧
  (∀ c : Fin n, ((209 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 212) ∨ (215 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 239) ∨
      (428 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 431) ∨ (434 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 458)) →
    s.g "gets" ((s.cpu c).l "l2") % 2 = 0) ∧
  (∀ c : Fin n, ((s.cpu c).pc ≤ 271 ∨ 564 ≤ (s.cpu c).pc) → (s.cpu c).l "top" ≠ 0 →
    s.g "gets" ((s.cpu c).l "top") % 2 = 0) ∧
  (∀ c : Fin n, (271 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 563) → (s.cpu c).l "nb" ≠ 0 →
    s.g "gets" ((s.cpu c).l "nb") % 2 = 0)

/-- **Dead locks are untouched outside `retire` (`D:`).** -/
theorem dead_untouched (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    DeadUntouched s := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  refine ⟨fun c hu => inUse_alive hI hu, fun c hpc => ?_,
    fun c hpc => ((hK.cpu c).passK hpc).2.2, fun c hpc htop => ?_, fun c hpc hnb => ?_⟩
  · have huse : ((s.cpu c).pc = 100 ∨ (s.cpu c).pc = 319 ∨
        (101 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨
        (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398)) → inUse (s.cpu c) := by
      intro hw; unfold inUse; omega
    rcases hpc with h100 | h319 | hhop
    · rw [(hK.cpu c).xInit (Or.inl h100)]
      exact inUse_alive hI (huse (by omega))
    · rw [(hK.cpu c).xInit (Or.inr h319)]
      exact inUse_alive hI (huse (by omega))
    · by_cases hch : (s.cpu c).l "ch" = 0
      · by_cases hend : (s.cpu c).pc = 240 ∨ (s.cpu c).pc = 459
        · exact absurd hch ((hI.cpu c).chPos (by omega))
        · rw [(hK.cpu c).xOwn (by unfold hopOldP at hhop; omega) hch]
          exact inUse_alive hI (huse (by unfold hopOldP at hhop; omega))
      · exact ((hK.cpu c).standK hhop hch).2.1
  · exact owned_alive hI (by rw [(hI.cpu c).topOwned hpc htop]; omega)
  · by_cases h557 : (s.cpu c).pc ≤ 557
    · exact owned_alive hI (by rw [((hI.cpu c).nbOK (by omega)).2.1 hnb |>.1]; omega)
    · exact owned_alive hI (by rw [((hI.cpu c).nbOwn (by omega)).2.1 hnb]; omega)

/-! ## Recycle cleanliness (`R:`, queue/rest half) -/

/-- **`R:` (queue/rest half)** — a thread recycling its record (`572..581`) is off
`on`, not `BLOCKED`, off every queue list, not being popped or moved, holds no chain,
and holds no lock reference. -/
def RecycleCleanRest (s : Sys n) : Prop :=
  ∀ c : Fin n, 572 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 581 →
    s.g "on" (c.val + 1) = 0 ∧
    s.g "state" (c.val + 1) ≠ BLOCKED ∧
    (∀ b, ¬ Holds (s.cpu c) b) ∧
    ¬ inUse (s.cpu c) ∧
    ∃ s2 : Sys (n + n), Rel s s2 ∧
      ∃ W, Concurrency.Turnstile2.ListsOK s2 W ∧
        (∀ i, c.val + 1 ∉ W i) ∧
        (∀ d : Fin (n + n), Concurrency.Turnstile2.popping (s2.cpu d) →
          Concurrency.Turnstile2.poppedT (s2.cpu d) ≠ c.val + 1) ∧
        (∀ d : Fin (n + n), Concurrency.Turnstile2.moving (s2.cpu d) →
          (s2.cpu d).l "t" ≠ c.val + 1)

/-- **Recycle queue/rest cleanliness (`R:`, rest half).** -/
theorem recycle_clean_rest (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    RecycleCleanRest s := by
  intro c hpc
  have hI := inv_reach h
  obtain ⟨s2, hR, hT, hr⟩ := view_inv hn h
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu c
  have hp2 : (s2.cpu (aI c)).pc = 3 := by
    rw [hC.apc]; simp only [phiA]
    repeat (first | rfl | (rw [ite_eq_right (fun h => by omega)]))
  have hon : s.g "on" (c.val + 1) = 0 := by
    have := asleep_of_view hn hI ⟨s2, hr, hR⟩ c (by omega)
    simpa [hI.ids c] using this
  have hst : s.g "state" (c.val + 1) ≠ BLOCKED := by
    have hrun := (hC2 (aI c)).running (Or.inl (by omega))
    rw [hT.ids (aI c)] at hrun
    simp only [aI, Concurrency.Turnstile2.RUNNING] at hrun
    intro hb
    have hm := hR.mem.st (c.val + 1) (by omega)
    rw [hb, hrun] at hm
    simp [BLOCKED, RUNNABLE, RUNNING, mask] at hm
  have hnoH : ∀ b, ¬ Holds (s.cpu c) b := by
    intro b hh
    unfold Holds outerP relP hopNewP hopOldP at hh; omega
  have hnoU : ¬ inUse (s.cpu c) := by
    intro hu; unfold inUse at hu; omega
  refine ⟨hon, hst, hnoH, hnoU, s2, hR, W, hL, ?_, ?_, ?_⟩
  · intro i hmem
    have hp : i % 4 < Concurrency.Turnstile2.NPRIO := by
      simp only [Concurrency.Turnstile2.NPRIO]; omega
    have ei : i = (i / 4) * Concurrency.Turnstile2.NPRIO + i % 4 := by
      simp only [Concurrency.Turnstile2.NPRIO]; omega
    by_cases hact : ∃ l, s2.g "lts" l = i / 4 ∧ s2.g "lts" l ≠ 0
    · obtain ⟨l, hl, hl0⟩ := hact
      have hmem' : Concurrency.Turnstile2.member s2 W l (c.val + 1) :=
        ⟨i % 4, hp, by rw [hl, ← ei]; exact hmem⟩
      have hon2 := hL.memOn l (c.val + 1) hl0 hmem'
      rw [hR.mem.lw "on" (by decide), hon] at hon2
      have hdead := hL.ltsDead 0 (Or.inl rfl)
      rw [← hon2] at hl0; exact hl0 hdead
    · by_cases hu0 : i / 4 = 0
      · rw [ei, hu0] at hmem
        have := hL.zero (i % 4) hp
        simp [this] at hmem
      · have hnoL : ∀ l, s2.g "lts" l ≠ i / 4 := fun l e => hact ⟨l, e, by omega⟩
        by_cases hsob : ∃ d, Concurrency.Turnstile2.sobjWin (s2.cpu d) (i / 4)
        · obtain ⟨d, hd, hdp⟩ := hsob
          rcases hdp with h29 | h84
          · have ha := (hC2 d).tsActive (Or.inl (by omega))
            exact hnoL _ (ha.1.trans hd)
          · have hemp := ((hC2 d).lastOne (by omega)).2 (i % 4) hp
            rw [hd] at hemp; rw [ei, hemp] at hmem; simp at hmem
        · have hin := hL.inactive (i / 4) hnoL (fun d hd => hsob ⟨d, hd⟩)
          have hemp := (hin.1 (i % 4) hp).1
          rw [ei, hemp] at hmem; simp at hmem
  · intro d hpop heq
    obtain ⟨c', hc', hsl⟩ := hL.popSpin d hpop
    rw [heq] at hc'
    have e : c' = aI c := Fin.ext (by simp [aI]; omega)
    rw [e] at hsl
    unfold Concurrency.Turnstile2.sleeping at hsl; omega
  · intro d hmov heq
    obtain ⟨-, c', hc', hsl, -⟩ := hL.movSpin d hmov
    rw [heq] at hc'
    have e : c' = aI c := Fin.ext (by simp [aI]; omega)
    rw [e] at hsl
    unfold Concurrency.Turnstile2.sleeping at hsl; omega

/-- info: 'Concurrency.GateLock2.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked

/-- info: 'Concurrency.GateLock2.queue_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queue_lists

/-- info: 'Concurrency.GateLock2.joining_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joining_line

/-- info: 'Concurrency.GateLock2.retire_clean_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retire_clean_queue

/-- info: 'Concurrency.GateLock2.dead_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dead_untouched

/-- info: 'Concurrency.GateLock2.recycle_clean_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_clean_rest

end Concurrency.GateLock2
