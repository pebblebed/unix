-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_flag
import concurrency.turnstile2_export

/-!
# concurrency/lendlock_sleep.lean

The sleeper's side of concurrency/lendlock.lean's listing (PLAN.md,
"G8c"): lend_walk2_inv.lean's clauses of a thread's `on` word and
state, and its `Popped`, at this listing's pcs. Of every state the
listing reaches on at most four CPUs (`n + n ≤ 8`), under SC, each
on `vinv_reach` (concurrency/lendlock_view_step.lean).

Read from the view (turnstile2_inv.lean's clauses of the state
seen, read back by the relation, lendlock_lists.lean's pattern):

* `woke`: from the wake's store of RUNNING (224) to the next block's
  exchange on `on` (38), the thread's `on` word is 0
  (turnstile2_named.lean's `awake_off`). The same fact is the first
  half of `asleepAbove`: `on` names a lock only in 39 to 223.
* `sleep_st`: in the sleep (218 to 223) a thread whose `on` names a
  lock is BLOCKED (`blocked39`, and `mem`'s last conjunct past the
  excuses, as `awake_off` takes them).
* `st_on`: a state read in the sleep's test (220, 223) as not
  BLOCKED is not BLOCKED, and `on` is 0 (`st2`).
* `asleep_above_view`: `on` names the thread's own lock, but while a
  release has it unlinked and not yet cleared (273 to 279):
  `onSelf`; `onMem` then `mem`; `movSpin`.

A layer of one clause (`PopL`, lendlock_flag.lean's pattern): the
lock of a release that has popped a thread, from the unlink (272) to
the wake (335), is the lock of that thread's CPU. turnstile2_inv.lean
says the popped thread sleeps (`popSpin`) but not on which lock; at
the unlink the thread is the head of a level of the lock's turnstile,
where `mem` gives its CPU's lock, and after it neither CPU assigns
`l` (the sleeper is in 219 to 223 by `popSpin`, of the state seen).
The carry is a Bool of an instruction (`pOK`, `tblP`: 347 of 351);
four cases by name. With it:

* `popped`: lend_walk2_inv.lean's `Popped`: the popped thread's CPU
  is in its sleep loop (219 to 223) on the popper's lock, BLOCKED
  (`blockedT`), its `on` word 0 from the clear on (`onClr`).
* `asleep_above`: the whole clause: `on` names a lock only in 39 to
  223, and then the thread's own.

And the simulator's `S:` in the listing's words (`quiet_queue`): of
a lock whose chain no CPU holds, turnstile2_export.lean's
`best_is_min` and the lists' clauses with every excuse gone. An
agent inside a chain section of turnstile2.lean's program is a CPU
that holds the chain here (`agent_holds`, by `apc`, `mpc` and the
lock's chain), so with no holder no agent lags on the lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## Where the thread's agent is -/

theorem phiA_awake : ∀ p, p < 351 → ¬ (39 ≤ p ∧ p ≤ 223) → phiA p ≤ 17 ∨ 46 ≤ phiA p := by
  decide +kernel

theorem phiA_blk : ∀ p, p < 351 → 217 ≤ p → p ≤ 224 → phiA p = p - 178 := by
  decide +kernel

theorem phiA_sleep : ∀ p, p < 351 → 41 ≤ phiA p → phiA p ≤ 46 → 219 ≤ p ∧ p ≤ 224 := by
  decide +kernel

theorem phiA_linked : ∀ p, p < 351 → 31 ≤ phiA p → phiA p ≤ 46 → 74 ≤ p ∧ p ≤ 224 := by
  decide +kernel

theorem phiA_unl : ∀ p, p < 351 → (phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 70)) →
    273 ≤ p ∧ p ≤ 279 := by
  decide +kernel

theorem phiA_pop1 : ∀ p, p < 351 → 273 ≤ p → p ≤ 335 → p ≠ 274 →
    phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 92) := by
  decide +kernel

theorem phiA_pop2 : ∀ p, p < 351 → 273 ≤ p → p ≤ 335 →
    (81 ≤ phiA p ∧ phiA p ≤ 89) → 290 ≤ p ∧ p ≤ 298 := by
  decide +kernel

theorem phiA_pop3 : ∀ p, p < 351 → 290 ≤ p → p ≤ 298 → 81 ≤ phiA p ∧ phiA p ≤ 89 := by
  decide +kernel

theorem phiA_pop4 : ∀ p, p < 351 → 280 ≤ p → p ≤ 335 → 71 ≤ phiA p := by
  decide +kernel

/-- The agent's pc of a listing pc outside the listing. -/
theorem phiA_out {p : Nat} (h : ¬ p < 351) : phiA p = 3 := phiA_big (by omega)

theorem aI_val (k : Fin n) : (aI k).val = k.val := rfl

/-- The agent whose thread is `k`'s is `aI k`. -/
theorem aI_of {i : Fin (n + n)} {k : Fin n} (h : i.val + 1 = k.val + 1) : i = aI k :=
  Fin.ext (by simp only [aI]; omega)

/-- An agent that is linked or asleep is a thread's agent. -/
theorem real_agent (hR : Rel s s2) {i : Fin (n + n)}
    (h : 31 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 46) : ∃ j : Fin n, i = aI j :=
  ⟨⟨i.val, agent_real hR h⟩, Fin.ext rfl⟩

theorem l_of (hR : Rel s s2) (k : Fin n) (hp : lA (s.cpu k).pc = true) :
    (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
  simpa [ρa] using (hR.cpu k).la "l" (by simp [tracked, trA, hp])

/-! ## A thread named by an `on` word, in turnstile2.lean's program -/

/-- A thread of turnstile2.lean's program at its block's serve (40)
or asleep, whose `on` word names a lock, is BLOCKED: the way round
of turnstile2_named.lean's `awake_off`. -/
theorem sleep_on_blocked {m : Nat} {t : Sys m} (hi : Concurrency.Turnstile2.Inv t) (c : Fin m)
    (hc : (t.cpu c).pc = 40 ∨ Concurrency.Turnstile2.sleeping (t.cpu c))
    (hon : t.g "on" (c.val + 1) ≠ 0) :
    t.g "state" (c.val + 1) = Concurrency.Turnstile2.BLOCKED := by
  obtain ⟨W, hL, hC⟩ := hi.lists
  have same : ∀ c' : Fin m, c'.val + 1 = c.val + 1 → c' = c := fun c' e => Fin.ext (by omega)
  by_cases hu : ∃ c'', Concurrency.Turnstile2.unlinked (t.cpu c'') (c.val + 1)
  · obtain ⟨c'', ht, hp⟩ := hu
    rcases hp with hp | hp | hp
    all_goals first
      | (have hpop : Concurrency.Turnstile2.popping (t.cpu c'') := by
           unfold Concurrency.Turnstile2.popping; omega
         have hpt : Concurrency.Turnstile2.poppedT (t.cpu c'') = c.val + 1 := by
           unfold Concurrency.Turnstile2.poppedT; rw [ite_eq_right (by omega)]; exact ht
         have hb := (hC c'').blockedT hpop
         rwa [hpt] at hb)
      | (obtain ⟨hb, -⟩ := hL.movSpin c'' hp
         rwa [ht] at hb)
  · by_cases he : ∃ c'', Concurrency.Turnstile2.enrolling (t.cpu c'') (c.val + 1)
    · obtain ⟨c'', hself, hp⟩ := he
      have e : (t.cpu c'').id + 1 = c.val + 1 := by rw [← hself, (hC c'').self (by omega)]
      rw [hi.ids c''] at e
      have := same c'' e
      subst this
      unfold Concurrency.Turnstile2.sleeping at hc; omega
    · have hm := hL.onMem (c.val + 1) hon (fun c'' h => hu ⟨c'', h⟩) (fun c'' h => he ⟨c'', h⟩)
      obtain ⟨c', e, -, -, hb⟩ := hL.mem _ _ hm.1 hm.2.1
      have := same c' e
      subst this
      exact hb hc

/-! ## Read from the view -/

/-- `woke`: from the wake's store of RUNNING to the next block's
exchange on `on`, the thread sleeps on no lock. -/
def Woke (s : Sys n) : Prop :=
  ∀ k : Fin n, ((s.cpu k).pc ≤ 38 ∨ 224 ≤ (s.cpu k).pc) → s.g "on" (k.val + 1) = 0

/-- **woke** (turnstile2_named.lean's `awake_off`, of the thread's
agent). -/
theorem woke (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    Woke s := by
  intro k hk
  obtain ⟨s2, hR, -, hr⟩ := view_inv hn h
  have ha := Concurrency.Turnstile2.awake_off hn hr (aI k) (by
    rw [(hR.cpu k).apc]
    by_cases hN : (s.cpu k).pc < 351
    · exact phiA_awake _ hN (by omega)
    · rw [phiA_out hN]; omega)
  rw [← hR.mem.lw "on" (by decide)]
  exact ha

/-- The first half of `asleepAbove`: `on` names a lock only from the
block's exchange (38) to the end of the sleep loop. -/
theorem asleep_pc (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (k : Fin n) (hon : s.g "on" (k.val + 1) ≠ 0) :
    39 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223 := by
  by_cases h1 : 39 ≤ (s.cpu k).pc
  · by_cases h2 : (s.cpu k).pc ≤ 223
    · exact ⟨h1, h2⟩
    · exact absurd (woke hn h k (Or.inr (by omega))) hon
  · exact absurd (woke hn h k (Or.inl (by omega))) hon

/-- `sleepSt`: in the sleep a thread that sleeps on a lock is
BLOCKED: only its popper changes that, after clearing `on`. -/
def SleepSt (s : Sys n) : Prop :=
  ∀ k : Fin n, (218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) → s.g "on" (k.val + 1) ≠ 0 →
    s.g "state" (k.val + 1) = BLOCKED

/-- **sleepSt** (`blocked39`, `spin`, and `mem`'s last conjunct). -/
theorem sleep_st (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    SleepSt s := by
  intro k hp hon
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  have hp2 : (s2.cpu (aI k)).pc = (s.cpu k).pc - 178 := by
    rw [(hR.cpu k).apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
  have hb := sleep_on_blocked hT (aI k)
    (by unfold Concurrency.Turnstile2.sleeping; omega)
    (by rw [aI_val, hR.mem.lw "on" (by decide)]; exact hon)
  rw [aI_val, hR.mem.st _ (by omega)] at hb
  exact mask_eq_zero.1 hb

/-- `stOn`: a state read in the sleep's test as not BLOCKED is not
BLOCKED, and the thread has been popped. -/
def StOn (s : Sys n) : Prop :=
  ∀ k : Fin n, ((s.cpu k).pc = 220 ∨ (s.cpu k).pc = 223) → (s.cpu k).l "st2" ≠ BLOCKED →
    s.g "on" (k.val + 1) = 0 ∧ s.g "state" (k.val + 1) ≠ BLOCKED

/-- **stOn** (`st2`, the relation's `st2`, and `sleep_on_blocked`). -/
theorem st_on (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    StOn s := by
  intro k hp hst
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = (s.cpu k).pc - 178 := by
    rw [hC.apc]; exact phiA_blk _ (by omega) (by omega) (by omega)
  have hst2 : (s2.cpu (aI k)).l "st2" ≠ Concurrency.Turnstile2.BLOCKED := by
    rw [hC.st2 (by omega)]; intro e; exact hst (mask_eq_zero.1 e)
  have hw := (hC2 (aI k)).st2 (by omega) hst2
  rw [hT.ids (aI k), aI_val] at hw
  have hsn : s.g "state" (k.val + 1) ≠ BLOCKED := by
    intro e; rw [hR.mem.st _ (by omega), e] at hw; exact absurd hw (by decide)
  refine ⟨Classical.byContradiction fun hon => ?_, hsn⟩
  have hb := sleep_on_blocked hT (aI k) (Or.inr (by unfold Concurrency.Turnstile2.sleeping; omega))
    (by rw [aI_val, hR.mem.lw "on" (by decide)]; exact hon)
  rw [aI_val, hw] at hb
  exact absurd hb (by decide)

/-- Where a thread's `on` word points, of the state seen: its own
agent's lock, or the lock of a release that has it unlinked and has
not yet cleared it (273 to 279). -/
theorem on_lock (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n)
    (hon : s.g "on" (k.val + 1) ≠ 0) (hpc : 39 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) :
    s.g "on" (k.val + 1) = (s.cpu k).l "l" ∨
    ∃ j : Fin n, (273 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 279) ∧ (s.cpu j).l "t" = k.val + 1 ∧
      s.g "on" (k.val + 1) = (s.cpu j).l "l" := by
  obtain ⟨W, hL, hC⟩ := hT.lists
  have hon2 : s2.g "on" (k.val + 1) = s.g "on" (k.val + 1) := hR.mem.lw "on" (by decide) _
  have hlk := l_of hR k (by simp [lA, rg]; omega)
  have hne : s2.g "on" (k.val + 1) ≠ 0 := by rw [hon2]; exact hon
  rw [← hon2]
  by_cases hu : ∃ c, Concurrency.Turnstile2.unlinked (s2.cpu c) (k.val + 1)
  · obtain ⟨c, ht, hp⟩ := hu
    have hpop : ((s2.cpu c).pc = 64 ∨ (66 ≤ (s2.cpu c).pc ∧ (s2.cpu c).pc ≤ 70)) →
        ∃ j : Fin n, (273 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 279) ∧ (s.cpu j).l "t" = k.val + 1 ∧
          s2.g "on" (k.val + 1) = (s.cpu j).l "l" := by
      intro hp'
      have hop : s2.g "on" (k.val + 1) = (s2.cpu c).l "l" := by
        rw [← ht]; exact (hC c).onPop hp'
      rcases agent_cases c with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hC' := hR.cpu j
        have hN : (s.cpu j).pc < 351 := by
          refine Classical.byContradiction fun hN => ?_
          rw [hC'.apc, phiA_out hN] at hp'; omega
        have hpj := phiA_unl _ hN (by rw [← hC'.apc]; exact hp')
        refine ⟨j, hpj, ?_, ?_⟩
        · rw [← ht]
          simpa [ρa] using (hC'.la "t" (by simp [tracked, trA, rg]; omega)).symm
        · rw [hop, l_of hR j (by simp [lA, rg]; omega)]
      · have := phiM_range (s.cpu j)
        rw [(hR.cpu j).mpc] at hp'; omega
    rcases hp with hp | hp | hp
    · exact Or.inr (hpop (Or.inl hp))
    · exact Or.inr (hpop (Or.inr hp))
    · obtain ⟨-, c', e, -, hl⟩ := hL.movSpin c hp
      rw [ht] at e
      have := aI_of e
      subst this
      left
      have h1 := ((hC c).onT (by unfold Concurrency.Turnstile2.moving at hp; omega)).1
      rw [ht] at h1
      rw [h1, ← hl, hlk]
  · by_cases he : ∃ c, Concurrency.Turnstile2.enrolling (s2.cpu c) (k.val + 1)
    · obtain ⟨c, hself, hp⟩ := he
      have e : (s2.cpu c).id + 1 = k.val + 1 := by rw [← hself, (hC c).self (by omega)]
      rw [hT.ids c] at e
      have := aI_of e
      subst this
      left
      have h1 := (hC (aI k)).onSelf (by omega)
      rw [hT.ids, aI_val] at h1
      rw [h1, hlk]
    · have hm := hL.onMem (k.val + 1) hne (fun c h => hu ⟨c, h⟩) (fun c h => he ⟨c, h⟩)
      obtain ⟨c', e, hl, -, -⟩ := hL.mem _ _ hm.1 hm.2.1
      have := aI_of e
      subst this
      left
      rw [← hl, hlk]

/-- **asleepAbove outside 273 to 279**, of the view alone: a thread
whose `on` names a lock is in 39 to 223 and sleeps on its own lock,
unless a release has it unlinked and not yet cleared. -/
theorem asleep_above_view (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (k : Fin n) (hon : s.g "on" (k.val + 1) ≠ 0)
    (hno : ∀ j : Fin n, (273 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 279) → (s.cpu j).l "t" ≠ k.val + 1) :
    (39 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) ∧ s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
  have hpc := asleep_pc hn h k hon
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  refine ⟨hpc, ?_⟩
  rcases on_lock hT hR k hon hpc with e | ⟨j, hj, ht, -⟩
  · exact e
  · exact absurd ht (hno j hj)

/-! ## The layer: the popper's lock is its thread's CPU's -/

/-- The thread a release has popped: `t`, but in the swap (290 to
298), which reads the partner into `t` and keeps the thread in `wk`
(turnstile2_inv.lean's `poppedT`). -/
def pT (c : Cpu) : Nat := if 290 ≤ c.pc ∧ c.pc ≤ 298 then c.l "wk" else c.l "t"

/-- From the unlink to the wake's compare-and-swap. -/
abbrev popP (p : Nat) : Prop := 273 ≤ p ∧ p ≤ 335

/-- **The layer.** The lock of a release that has popped a thread is
the lock of that thread's CPU. -/
def PopL (s : Sys n) : Prop :=
  ∀ k j : Fin n, popP (s.cpu k).pc → j.val + 1 = pT (s.cpu k) →
    (s.cpu j).l "l" = (s.cpu k).l "l"

/-- The popped thread, of the state seen: a thread's, in its sleep
loop, BLOCKED, its `on` word 0 from the clear (279) on. -/
theorem popped_at (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n)
    (hp : popP (s.cpu k).pc) :
    ∃ j : Fin n, j.val + 1 = pT (s.cpu k) ∧ (219 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 223) ∧
      s.g "state" (pT (s.cpu k)) = BLOCKED ∧
      (280 ≤ (s.cpu k).pc → s.g "on" (pT (s.cpu k)) = 0) := by
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hN : (s.cpu k).pc < 351 := by omega
  have h274 : (s.cpu k).pc ≠ 274 := fun e =>
    (hC2 (aI k)).dead.2.1 (by rw [hC.apc, e]; decide)
  have q1 := phiA_pop1 _ hN hp.1 hp.2 h274
  have q2 : (81 ≤ phiA (s.cpu k).pc ∧ phiA (s.cpu k).pc ≤ 89) ↔
      (290 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) :=
    ⟨phiA_pop2 _ hN hp.1 hp.2, fun h => phiA_pop3 _ hN h.1 h.2⟩
  have q3 : 280 ≤ (s.cpu k).pc → 71 ≤ phiA (s.cpu k).pc := fun h => phiA_pop4 _ hN h hp.2
  rw [← hC.apc] at q1 q2 q3
  have hpop : Concurrency.Turnstile2.popping (s2.cpu (aI k)) := by
    unfold Concurrency.Turnstile2.popping; omega
  have hpt : Concurrency.Turnstile2.poppedT (s2.cpu (aI k)) = pT (s.cpu k) := by
    unfold Concurrency.Turnstile2.poppedT pT
    by_cases hw : 290 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298
    · simp only [eq_true hw, eq_true (q2.2 hw), ↓reduceIte]
      simpa [ρa] using hC.la "wk" (by simp [tracked, trA, rg]; omega)
    · simp only [eq_false hw, eq_false (mt q2.1 hw), ↓reduceIte]
      simpa [ρa] using hC.la "t" (by simp [tracked, trA, rg]; omega)
  obtain ⟨c', e, hs⟩ := hL.popSpin (aI k) hpop
  obtain ⟨j, rfl⟩ := real_agent hR (i := c')
    (by unfold Concurrency.Turnstile2.sleeping at hs; omega)
  rw [hpt, aI_val] at e
  have hjN : (s.cpu j).pc < 351 := by
    refine Classical.byContradiction fun hN => ?_
    unfold Concurrency.Turnstile2.sleeping at hs
    rw [(hR.cpu j).apc, phiA_out hN] at hs; omega
  have hsj := phiA_sleep _ hjN (by rw [← (hR.cpu j).apc]; exact hs.1)
    (by rw [← (hR.cpu j).apc]; exact hs.2)
  have hb := (hC2 (aI k)).blockedT hpop
  rw [hpt, hR.mem.st _ (by omega)] at hb
  have hst : s.g "state" (pT (s.cpu k)) = BLOCKED := mask_eq_zero.1 hb
  refine ⟨j, e, ⟨hsj.1, ?_⟩, hst, fun h80 => ?_⟩
  · refine Classical.byContradiction fun h24 => ?_
    have hp46 : (s2.cpu (aI j)).pc = 46 := by
      rw [(hR.cpu j).apc, phiA_blk _ hjN (by omega) (by omega)]; omega
    have hw := (hC2 (aI j)).woken hp46
    rw [hT.ids, aI_val, e, hR.mem.st _ (by omega), hst] at hw
    exact absurd hw (by decide)
  · have h0 := (hC2 (aI k)).onClr (by have := q3 h80; omega)
    rw [hpt, hR.mem.lw "on" (by decide)] at h0
    exact h0

/-- The layer after a step of CPU `m`, from two facts: `m`'s lock is
kept if `m`'s thread is popped, and `m`'s clause at its new pc. -/
theorem PopL.mk (hP : PopL s) (m : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : (∃ k, k ≠ m ∧ popP (s.cpu k).pc ∧ m.val + 1 = pT (s.cpu k)) →
      c'.l "l" = (s.cpu m).l "l")
    (h2 : popP c'.pc → ∀ j : Fin n, j ≠ m → j.val + 1 = pT c' → (s.cpu j).l "l" = c'.l "l") :
    PopL { g := g', cpu := upd s.cpu m c', ctx := ctx } := by
  intro k j hk hj
  dsimp only at hk hj ⊢
  by_cases ek : k = m
  · subst ek
    rw [upd_same] at hk hj ⊢
    by_cases ej : j = k
    · subst ej; rw [upd_same]
    · rw [upd_ne _ _ _ _ ej]; exact h2 hk j ej hj
  · rw [upd_ne _ _ _ _ ek] at hk hj ⊢
    by_cases ej : j = m
    · subst ej; rw [upd_same, h1 ⟨k, ek, hk, hj⟩]; exact hP k j hk hj
    · rw [upd_ne _ _ _ _ ej]; exact hP k j hk hj

/-- In the swap. -/
def inW (p : Nat) : Bool := rg 290 298 p

/-- A step from `p` to `q` enters no pc of the clause and assigns
neither the lock nor the local that names the popped thread. -/
def popKeep (p q : Nat) (d : Option String) : Bool :=
  !rg 273 335 q || (rg 273 335 p && (inW p == inW q) && d != some "l" &&
    d != some (if inW q then "wk" else "t"))

/-- The check of an instruction: plain; in the sleep loop it does
not assign `l`; each step it makes keeps the clause. -/
def pOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (!rg 219 224 p || ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => popKeep p q ins.def?

def pPcs : List Nat := [271, 272, 289, 298]

set_option maxRecDepth 100000 in
theorem tblP : allPcs progL.1 351 (fun p => pPcs.contains p) pOK = true := by
  decide +kernel

theorem popKeep_sound {c c' : Cpu} {d : Option String}
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hk : popKeep c.pc c'.pc d = true)
    (hq : popP c'.pc) : popP c.pc ∧ pT c' = pT c ∧ c'.l "l" = c.l "l" := by
  have hq' : rg 273 335 c'.pc = true := by simp [rg]; omega
  simp only [popKeep, hq', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  refine ⟨by simpa [rg] using h1, ?_, hl _ h3⟩
  unfold pT
  by_cases hw : 290 ≤ c'.pc ∧ c'.pc ≤ 298
  · have hw' : inW c'.pc = true := by simp [inW, rg]; omega
    have hwp : 290 ≤ c.pc ∧ c.pc ≤ 298 := by
      have : inW c.pc = true := by rw [h2, hw']
      simpa [inW, rg] using this
    rw [hw'] at h4
    simp only [eq_true hw, eq_true hwp, ↓reduceIte]
    exact hl _ (by simpa using h4)
  · have hw' : inW c'.pc = false := by simp [inW, rg]; omega
    have hwp : ¬ (290 ≤ c.pc ∧ c.pc ≤ 298) := by
      have : inW c.pc = false := by rw [h2, hw']
      simpa [inW, rg] using this
    rw [hw'] at h4
    simp only [eq_false hw, eq_false hwp, ↓reduceIte]
    exact hl _ (by simpa using h4)

/-- A CPU that is some release's popped thread is in its sleep loop,
where nothing assigns its lock. -/
theorem popped_keeps (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {m : Fin n}
    (hx : ∃ k, k ≠ m ∧ popP (s.cpu k).pc ∧ m.val + 1 = pT (s.cpu k)) :
    219 ≤ (s.cpu m).pc ∧ (s.cpu m).pc ≤ 223 := by
  obtain ⟨k, -, hk, hj⟩ := hx
  obtain ⟨j, e, hjp, -⟩ := popped_at hT hR k hk
  have : j = m := Fin.ext (by omega)
  subst this
  exact hjp

theorem neutral_p (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s)
    {m : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(s.cpu m).pc]? = some ins) (hx : pOK (s.cpu m).pc ins = true) :
    PopL (step prog s m v) := by
  simp only [pOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨hpl, hd⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hl := exec_frame s.g (s.cpu m) v ins
  refine hP.mk m (fun hx => ?_) (fun hq' j hj e => ?_)
  · have hpm := popped_keeps hT hR hx
    have hr : rg 219 224 (s.cpu m).pc = true := by simp [rg]; omega
    simp only [hr, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hd
    exact hl _ hd
  · obtain ⟨a, b, c⟩ := popKeep_sound hl (hq _ (Wait.exec_pc_mem s.g (s.cpu m) v ins)) hq'
    rw [c]
    exact hP m j a (by rw [← b]; exact e)

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The unlink's branch: `pv` is 0 (the thread is a head), so the
step goes to 272, outside the clause. -/
theorem p_271 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 271) : PopL (step prog s m v) := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 62 := by rw [hC.apc, hp]; rfl
  have hpv : (s.cpu m).l "pv" = 0 := by
    have h0 := ((hC2 (aI m)).pv0 (Or.inl hp2)).1
    have e : (s2.cpu (aI m)).l "pv" = (s.cpu m).l "pv" := by
      simpa [ρa] using hC.la "pv" (by rw [hp]; decide)
    rwa [e] at h0
  step_simp hp prog_eq
  simp only [hpv, beq_self_eq_true, ↓reduceIte]
  exact hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega))
    (fun hq => absurd hq (by simp [popP]))

/-- The unlink: the thread is the head of a level of the lock's
turnstile, so `mem` gives its CPU, on this lock. -/
theorem p_272 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 272) : PopL (step prog s m v) := by
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu m
  have hp2 : (s2.cpu (aI m)).pc = 63 := by rw [hC.apc, hp]; rfl
  obtain ⟨ht0, hq, hd⟩ := (hC2 (aI m)).found (by omega)
  obtain ⟨hts, hts0⟩ := (hC2 (aI m)).tsActive (by omega)
  have hmem : (s2.cpu (aI m)).l "t" ∈ W (Concurrency.Turnstile2.iQ (s2.cpu (aI m))) := by
    rw [← hd]; exact (hL.chain _).head_mem (by rw [hd]; exact ht0)
  have hlts : s2.g "lts" ((s2.cpu (aI m)).l "l") ≠ 0 := by rw [hts]; exact hts0
  have hmb : Concurrency.Turnstile2.member s2 W ((s2.cpu (aI m)).l "l")
      ((s2.cpu (aI m)).l "t") := ⟨_, hq, by rw [hts]; exact hmem⟩
  obtain ⟨c', e, hl, hr, -⟩ := hL.mem _ _ hlts hmb
  obtain ⟨j, rfl⟩ := real_agent hR (i := c')
    (by unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hr; omega)
  have hjN : (s.cpu j).pc < 351 := by
    refine Classical.byContradiction fun hN => ?_
    unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hr
    rw [(hR.cpu j).apc, phiA_out hN] at hr; omega
  have hjl := phiA_linked _ hjN
    (by rw [← (hR.cpu j).apc]; unfold Concurrency.Turnstile2.appended
          Concurrency.Turnstile2.sleeping at hr; omega)
    (by rw [← (hR.cpu j).apc]; unfold Concurrency.Turnstile2.appended
          Concurrency.Turnstile2.sleeping at hr; omega)
  have hlj := l_of hR j (by simp [lA, rg]; omega)
  have hlm := l_of hR m (by rw [hp]; decide)
  have htm : (s2.cpu (aI m)).l "t" = (s.cpu m).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have key : (s.cpu j).l "l" = (s.cpu m).l "l" := by rw [← hlj, hl, hlm]
  rw [aI_val, htm] at e
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j' _ e' => ?_)
  have : j' = j := Fin.ext (by simp [pT] at e'; omega)
  subst this
  simpa using key

/-- The swap keeps the thread in `wk`. -/
theorem p_289 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 289) : PopL (step prog s m v) := by
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j _ e => ?_)
  simp [pT, upd_apply] at e ⊢
  exact hP m j (by rw [hp]; decide) (by simp [pT, hp]; exact e)

/-- And gives it back to `t`. -/
theorem p_298 (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s) (m : Fin n)
    (v : Nat) (hp : (s.cpu m).pc = 298) : PopL (step prog s m v) := by
  step_simp hp prog_eq
  refine hP.mk m (fun hx => absurd (popped_keeps hT hR hx) (by omega)) (fun _ j _ e => ?_)
  simp [pT, upd_apply] at e ⊢
  exact hP m j (by rw [hp]; decide) (by simp [pT, hp]; exact e)

/-! ## Every step, every reachable state -/

theorem popl_step (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (hP : PopL s)
    (m : Fin n) (v : Nat) : PopL (step prog s m v) := by
  by_cases hN' : 351 ≤ (s.cpu m).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hP
  have hN : (s.cpu m).pc < 351 := by omega
  cases hx : pPcs.contains (s.cpu m).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblP hN hx
    rw [← progL.2] at hi
    exact neutral_p hT hR hP hi ho
  | true =>
    simp only [pPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp
    · exact p_271 hT hR hP m v hp
    · exact p_272 hT hR hP m v hp
    · exact p_289 hT hR hP m v hp
    · exact p_298 hT hR hP m v hp

theorem popl_init : PopL (init n) := fun k _ hk => absurd hk (by simp [init, popP])

/-- **The layer, of every reachable state.** -/
theorem popl_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    PopL s := by
  induction h with
  | refl => exact popl_init
  | next i v hr ih =>
    obtain ⟨-, -, s2, hr2, hR⟩ := vinv_reach hn hr
    exact popl_step (Concurrency.Turnstile2.inv_reach hn hr2) hR ih i v

/-! ## Popped, and asleepAbove whole -/

/-- lend_walk2_inv.lean's `Popped`, at this listing's pcs: a thread
a release has popped, from the unlink to the wake, is in its sleep
loop on the popper's lock, BLOCKED, its `on` word clear from the
clear (279) on. -/
def Popped (s : Sys n) : Prop :=
  ∀ k : Fin n, popP (s.cpu k).pc → ∃ j : Fin n, j.val + 1 = pT (s.cpu k) ∧
    (219 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 223) ∧ (s.cpu j).l "l" = (s.cpu k).l "l" ∧
    (280 ≤ (s.cpu k).pc → s.g "on" (pT (s.cpu k)) = 0) ∧ s.g "state" (pT (s.cpu k)) = BLOCKED

/-- **Popped** (`popSpin`, `blockedT`, `onClr`; the lock by `PopL`). -/
theorem popped (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    Popped s := by
  intro k hk
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  obtain ⟨j, e, hj, hst, hon⟩ := popped_at hT hR k hk
  exact ⟨j, e, hj, popl_reach hn h k j hk e, hon, hst⟩

/-- lend_walk2_inv.lean's `asleepAbove`, at this listing's pcs: a
thread whose `on` names a lock is in its block (39 to 223) and sleeps
on its own lock. -/
def AsleepAbove (s : Sys n) : Prop :=
  ∀ k : Fin n, s.g "on" (k.val + 1) ≠ 0 →
    (39 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) ∧ s.g "on" (k.val + 1) = (s.cpu k).l "l"

/-- **asleepAbove** (the view, and `PopL` from the unlink to the
clear). -/
theorem asleep_above (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    AsleepAbove s := by
  intro k hon
  have hpc := asleep_pc hn h k hon
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn h
  refine ⟨hpc, ?_⟩
  rcases on_lock hT hR k hon hpc with e | ⟨j, hj, ht, e⟩
  · exact e
  · have hpt : k.val + 1 = pT (s.cpu j) := by
      simp only [pT, eq_false (show ¬ (290 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 298) by omega),
        ↓reduceIte]
      exact ht.symm
    rw [e]
    exact (popl_reach hn h j k ⟨by omega, by omega⟩ hpt).symm

/-- info: 'Concurrency.LendLock.woke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woke

/-- info: 'Concurrency.LendLock.sleep_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sleep_st

/-- info: 'Concurrency.LendLock.st_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms st_on

/-- info: 'Concurrency.LendLock.asleep_above_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asleep_above_view

/-- info: 'Concurrency.LendLock.popl_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popl_reach

/-- info: 'Concurrency.LendLock.popped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popped

/-- info: 'Concurrency.LendLock.asleep_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asleep_above

end Concurrency.LendLock
