-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_passed

/-!
# concurrency/gatelock2_bounded.lean

W5 of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `waiter_bounded : WaiterBounded n AAw (ACQ_OWED_MAX n)`. While a
  waiter that has lost waits on the queue, or handed the gate,
  `GoodOp` and `NoNest` holding, those awaited take at most
  `WAITER_MAX (ACQ_OWED_MAX n S D) R A` steps between them, which
  is `(R + A + 2) * (ACQ_OWED_MAX n S D + 1)`: `R` the threads
  ahead as the queue stands, `A` the budget of arrivals ahead
  left. The statement of gatelock2_ws.lean word for word, at the
  awaited set of gatelock2_progress.lean (`AAw`) and the bound of
  its no-empty-exit ranking (`acquire_noempty_bounded`'s, not
  `ACQ_MAX n`: through the wait no release leaves at an empty
  turnstile, so a taking costs the smaller figure).

A new proof: W5 was proved of neither lock before.

## The argument

`bounded_ranked`: a ranking under the budget (model/Pace.lean) by

    (T - 1) * (ACQ_OWED_MAX n S D + 1) + r1,

`T` W4's measure (gatelock2_passed.lean, `PMeas`: the takings by
others still possible, and one), `r1` the rank of the taking in
progress (`Ph`): progress's measure of the lock while it is wanted
(`AMeas true`, at most `ACQ_OWED_MAX n S D`, `ameas_init`), and
`ACQ_OWED_MAX n S D + 1` while a taker stands past its
compare-and-swap (255).

* Wanted, and wanted after: progress's ranking steps (`ranked_acquire`
  at the premise `NoEmptyFree`, which the wait gives at both states,
  `waits_no_empty`); `T` does not rise (`passed_ranked`).
* Wanted, and a taker at 255 after: the step is the
  compare-and-swap at 254 (`acq_enter`), by another than the waiter,
  a taking W4 counts, so `T` falls by one and the whole by at least
  `r1`, which is positive.
* A taker at 255, and one after: no awaited CPU took the step. Those
  awaited are then the owner alone (`acq_owner`), whose step leaves
  255 and leaves the lock with no CPU there.
* A taker at 255, wanted after: a fresh measure of the lock, at most
  `ACQ_OWED_MAX n S D`, less than the `+ 1` it replaces.

The start is `T = R + A + 2` and `r1` at most
`ACQ_OWED_MAX n S D + 1`.

## What is not said

Steps of CPUs that are not awaited are not counted: the bound is of
the awaited, as everywhere in this family, and what makes an awaited
CPU step is the scheduler's. `GoodOp` and `NoNest` are hypotheses of
the statement, through the whole wait. The bound is in symbolic
constants and is far from tight: every taking by another is charged
a whole `ACQ_OWED_MAX`, and the `+ 2` is W4's. `LostBounded` (W5')
and the counts of loans are NOT PROVED here.

## What was run

No new invariant is used: `acq_owner` is the gate invariant's and
`acq_enter` a table over the listing, both checked by the kernel and
neither run on the simulator. The bound itself is not run (no run
reaches such a count); W4's measure and the cover it rests on were
(gatelock2_sim.py: `w4pot`, `cover`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n}

/-! ## The wait, and the lock wanted through it -/

/-- Through the whole wait no release of the lock stands at the free
of the gate on its empty-turnstile exit (465): while the waiter is
enrolled the lock owes a wake (`NoOwe`); once it is popped the gate
is the popping release's or its own (W1), and a release at 465 holds
the gate. -/
theorem waits_no_empty (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hP : WaitsLost s l w) : NoEmptyFree s l := by
  have hI := inv_reach hr
  have hn8 : n ≤ WS_MAX_CPUS := by unfold WS_MAX_CPUS; unfold MAX_CPUS at hn; exact hn
  have hl := waits_lock hn hr hP
  by_cases hon : s.g "on" (w.val + 1) = l
  · exact owes_no_empty_free hn hr hl (Or.inl ⟨w.val + 1, hon⟩)
  · intro c hcl hp
    have hG := (ginv_reach hr).cpu c
    have hcG : s.g "gate" l = c.val + 1 := by
      have := (hG.gateS (by omega) (hG.hgK (by omega))).1
      rw [hcl, hI.ids c] at this; exact this
    have hHand : Handed s l w ∨ ∃ r : Fin n, inHand (s.cpu r) (w.val + 1) l ∧
        s.g "gate" l = r.val + 1 ∧ s.g "owner" l = 0 := by
      rcases hP with h | h
      · have hon0 : s.g "on" (w.val + 1) = 0 := Classical.byContradiction fun e => by
          have := (asleep_above hn hr w e).2; rw [h.1] at this; exact hon this
        exact waiter_handed n hn8 s hr w l h hon0
      · exact Or.inl h
    rcases hHand with h | ⟨r, hr1, hr2, -⟩
    · have e : c = w := Fin.ext (by have := h.2.1; rw [hcG] at this; omega)
      subst e; have := h.2.2; omega
    · have e : r = c := Fin.ext (by rw [hcG] at hr2; omega)
      subst e; have := hr1.1; omega

/-- The waiter wants the lock. -/
theorem waits_wants (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hP : WaitsLost s l w) : wants (s.cpu w) l ∧ l ≤ NLOCKS := by
  have hI := inv_reach hr
  rcases hP with h | h
  · exact ⟨⟨h.1, by have := h.2.1; omega, by have := h.2.2.1; omega⟩, by
      rw [← h.1]; exact ((hI.cpu w).lRange (by have := h.2.1; have := h.2.2.1; omega)).2⟩
  · rcases gate_back hn hr w l h.2.1 with ho | ⟨hwl, hh⟩
    · have := h.1; omega
    · have hp := h.2.2
      exact ⟨⟨hwl, by unfold holdP at hh; omega, hp⟩, by
        rw [← hwl]; exact ((hI.cpu w).lRange (by unfold holdP at hh; omega)).2⟩

/-- While the wait is pending and nobody stands past the owner word's
compare-and-swap of the lock, the lock is wanted. -/
theorem waits_want (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hP : WaitsLost s l w ∧ GoodOp s ∧ NoNest s l) (hna : ¬ acq s l) : Want s l :=
  ⟨⟨waits_lock hn hr hP.1, (waits_wants hn hr hP.1).2⟩, hP.2.1, hP.2.2,
    ⟨w, (waits_wants hn hr hP.1).1⟩, hna⟩

/-- A wanted lock's measure starts within the bound. -/
theorem ameas_init (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (o : Bool) (S D : Nat)
    {l : Nat} (hW : Want s l) : ∃ r, AMeas o S D l s r ∧ r ≤ ACQ_B o n S D := by
  by_cases h0 : s.g "owner" l = 0
  · have hu := Nat.mul_le_mul_right (RET o n) (unres_le s l)
    by_cases hg0 : s.g "gate" l = 0
    · obtain ⟨c0, hc0⟩ := phaseB_exists hn hr hW hg0
      have hbd := (brk_bd hn hr hc0).2
      exact ⟨_, Or.inr (Or.inr ⟨h0, hg0, c0, hc0, Nat.le_refl _⟩),
        by unfold ACQ_B PHASE_B_MAX GREL; omega⟩
    · obtain ⟨g, hg⟩ := gate_real hn hr hg0
      have hh : holdP (s.cpu g).pc := by
        rcases gate_back hn hr g l hg with ho | h
        · omega
        · exact h.2
      have hbd := (gRk_bd (o := o) hn hr g hh).2
      exact ⟨_, Or.inr (Or.inl ⟨h0, g, hg, Nat.le_refl _⟩), by unfold ACQ_B PHASE_B_MAX; omega⟩
  · obtain ⟨h, hh⟩ := owner_real hr l h0
    exact ⟨_, Or.inl ⟨h, hh, Nat.le_refl _⟩, (holdRk_bd hn hr S D hh hW.nest).2⟩

/-! ## The step past the compare-and-swap -/

/-- The CPU that stands past the owner word's compare-and-swap of a
lock owns it. -/
theorem acq_owner (hr : Reach prog (init n) s) {m : Fin n} (hp : (s.cpu m).pc = 255) :
    s.g "owner" ((s.cpu m).l "l") = m.val + 1 := by
  have hI := inv_reach hr
  rw [← hI.ids m]
  exact (hI.cpu m).wonB hp (((ginv_reach hr).cpu m).oldZ hp)

set_option maxRecDepth 100000 in
private theorem tbl255 : allPcs progL.1 598 (fun p => p == 5)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q =>
      q != 255 || (p == 254 && ins.def? != some "l")) = true := by
  decide +kernel

/-- A CPU comes to stand there by the compare-and-swap (254) only. -/
theorem acq_enter (hr : Reach prog (init n) s) {l : Nat} (k : Fin n) (v : Nat)
    (hna : ¬ acq s l) (ha : acq (step prog s k v) l) :
    (s.cpu k).pc = 254 ∧ (s.cpu k).l "l" = l := by
  obtain ⟨c, hcl, hcp⟩ := ha
  by_cases hck : c = k
  · subst hck
    have hN := pc_lt_598 hr c
    by_cases h5 : (s.cpu c).pc = 5
    · exfalso; revert hcp; step_simp h5 prog_eq; simp
    obtain ⟨ins, hi, ho⟩ := allPcs_get tbl255 hN (by simp [h5])
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at ho
    have hcpu : (step prog s c v).cpu c = (execInstr s.g (s.cpu c) v ins).2 := by
      rw [step_execOK hi ho.1]; simp only [upd_same]
    rw [hcpu] at hcl hcp
    have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
    simp only [hcp, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq] at hq
    exact ⟨hq.1, by rw [← exec_frame _ _ _ _ "l" hq.2]; exact hcl⟩
  · exfalso
    rw [step_other k c v hck] at hcl hcp
    exact hna ⟨c, hcl, hcp⟩

/-! ## The ranking -/

/-- The rank of the taking in progress: the lock wanted, progress's
measure of it under the no-empty-exit premise, within its bound; or a
taker standing past its compare-and-swap, one step from the next
taking's start. -/
def Ph (S D l : Nat) (s : Sys n) (r1 : Nat) : Prop :=
  (Want s l ∧ AMeas true S D l s r1 ∧ r1 ≤ ACQ_OWED_MAX n S D) ∨
  (acq s l ∧ r1 = ACQ_OWED_MAX n S D + 1)

/-- The measure W5 descends by: W4's count of the takings by others
still possible, less one, each worth a whole taking and the step
past it; and the rank of the taking in progress. -/
def BMeas (S D l : Nat) (w : Fin n) (A : Nat) (s : Sys n) (r : Nat) : Prop :=
  ∃ T r1, PMeas l w A s T ∧ Ph S D l s r1 ∧ (T - 1) * (ACQ_OWED_MAX n S D + 1) + r1 ≤ r

private theorem ranked_noempty (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D)
    (l : Nat) :
    Ranked prog (init n) (fun s => Want s l ∧ NoEmptyFree s l) (AAw S D l)
      (AMeas true S D l) :=
  ranked_acquire hn true NoEmptyFree (fun _ _ _ _ _ h => h) hS hD l

theorem bounded_ranked (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D) (l : Nat)
    (w : Fin n) (A0 : Nat) :
    PRanked prog (lockPrio l w) A0 (init n)
      (fun s => WaitsLost s l w ∧ GoodOp s ∧ NoNest s l) (WAw (AAw S D l) l)
      (BMeas S D l w) where
  pos := by
    rintro A s r hpr hP ⟨T, r1, -, hph, hle⟩
    have hr := hpr.reach
    rcases hph with ⟨hW, hAM, -⟩ | ⟨-, e⟩
    · have := (ranked_noempty hn hS hD l).pos hr ⟨hW, waits_no_empty hn hr hP.1⟩ hAM
      omega
    · omega
  step := by
    rintro A A' s r k v hpr hP ⟨T, r1, hT, hph, hle⟩ hok hnext hP'
    have hr := hpr.reach
    have hr' := hr.next k v
    obtain ⟨T', hT', hTle, hTlt⟩ := (passed_ranked hn l w A0).step k v hpr hP.1 hT hok hnext hP'.1
    have hT'pos := (passed_ranked hn l w A0).pos (hpr.next k v hok hnext) hP'.1 hT'
    have hmul : (T' - 1) * (ACQ_OWED_MAX n S D + 1) ≤ (T - 1) * (ACQ_OWED_MAX n S D + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rcases hph with ⟨hW, hAM, hB⟩ | ⟨hacq, e⟩
    · have hpos := (ranked_noempty hn hS hD l).pos hr ⟨hW, waits_no_empty hn hr hP.1⟩ hAM
      by_cases hacq' : acq (step prog s k v) l
      · -- a taking, and not the waiter's
        obtain ⟨h254, hkl⟩ := acq_enter hr k v hW.fresh hacq'
        have ho0 : s.g "owner" l = 0 := by
          rw [← hkl]; exact ((owner_cas_wins hr k).1 h254)
        have ho' : (step prog s k v).g "owner" l = k.val + 1 := by
          rw [← hkl]; exact owner_254 hr k v h254 (by rw [hkl]; exact ho0)
        have hkw : k ≠ w := fun e => by
          subst e
          rcases hP'.1 with h | h
          · have hp' : ((step prog s k v).cpu k).pc = 255 := by step_simp h254 prog_eq; simp
            have := h.2.2.1; omega
          · have := h.1; omega
        have htk : takesOf l w s k := ⟨hkw, by omega, by
          rw [← owner_step_any_choice hr k v l]; exact ho'⟩
        have hlt := hTlt htk
        have hmul' : (T' - 1 + 1) * (ACQ_OWED_MAX n S D + 1) ≤
            (T - 1) * (ACQ_OWED_MAX n S D + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul'
        exact ⟨(T' - 1) * (ACQ_OWED_MAX n S D + 1) + (ACQ_OWED_MAX n S D + 1),
          ⟨T', _, hT', Or.inr ⟨hacq', rfl⟩, Nat.le_refl _⟩, by omega, fun _ => by omega⟩
      · have hW' := waits_want hn hr' hP' hacq'
        obtain ⟨r1', hAM', hle1, hlt1⟩ := (ranked_noempty hn hS hD l).step k v hr
          ⟨hW, waits_no_empty hn hr hP.1⟩ hAM ⟨hW', waits_no_empty hn hr' hP'.1⟩
        refine ⟨(T' - 1) * (ACQ_OWED_MAX n S D + 1) + r1',
          ⟨T', r1', hT', Or.inl ⟨hW', hAM', by omega⟩, Nat.le_refl _⟩, by omega, fun haw => ?_⟩
        rcases haw with haw | ⟨hp, hkl⟩
        · have := hlt1 haw; omega
        · exact absurd ⟨k, hkl, hp⟩ hW.fresh
    · obtain ⟨m, hml, hmp⟩ := hacq
      have hown : s.g "owner" l = m.val + 1 := by rw [← hml]; exact acq_owner hr hmp
      by_cases hacq' : acq (step prog s k v) l
      · refine ⟨(T' - 1) * (ACQ_OWED_MAX n S D + 1) + (ACQ_OWED_MAX n S D + 1),
          ⟨T', _, hT', Or.inr ⟨hacq', rfl⟩, Nat.le_refl _⟩, by omega, fun haw => ?_⟩
        exfalso
        have hkm : k = m := by
          rcases haw with haw | ⟨hp, hkl⟩
          · rcases haw with ⟨h, hh, hha⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
            · have eh : h = m := Fin.ext (by omega)
              subst eh
              unfold holdAw at hha
              simpa [show ¬ (272 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 555) by omega] using hha
            · omega
            · omega
          · have := acq_owner hr hp; rw [hkl, hown] at this
            exact Fin.ext (by omega)
        subst hkm
        obtain ⟨m', hml', hmp'⟩ := hacq'
        by_cases e : m' = k
        · subst e
          have hold := ((ginv_reach hr).cpu m').oldZ hmp
          revert hmp'; step_simp hmp prog_eq; simp [hold]
        · rw [step_other k m' v e] at hml' hmp'
          have := acq_owner hr hmp'; rw [hml', hown] at this
          exact e (Fin.ext (by omega))
      · have hW' := waits_want hn hr' hP' hacq'
        obtain ⟨r1', hAM', hB'⟩ := ameas_init hn hr' true S D hW'
        exact ⟨(T' - 1) * (ACQ_OWED_MAX n S D + 1) + r1',
          ⟨T', r1', hT', Or.inl ⟨hW', hAM', hB'⟩, Nat.le_refl _⟩,
          by unfold ACQ_OWED_MAX at *; omega, fun _ => by unfold ACQ_OWED_MAX at *; omega⟩

/-- **W5. The waiter's bound, from the queue**, at its instance:
`WaiterBounded n AAw (ACQ_OWED_MAX n)` of concurrency/gatelock2_ws.lean.
While `w` waits on `l` having lost, `GoodOp` and `NoNest` holding,
those awaited (whom the taking of `l` awaits, and a taker for its one
step past its compare-and-swap) take at most
`WAITER_MAX (ACQ_OWED_MAX n S D) R A` steps between them. -/
theorem waiter_bounded (n : Nat) : WaiterBounded n AAw (ACQ_OWED_MAX n) := by
  intro hn8 S D hS hD l w A0 A R s hpr hAL σ c hpaced haw
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  have hr := hpr.reach
  by_cases hP : WaitsLost s l w ∧ GoodOp s ∧ NoNest s l
  · have hA : Ahead s l w R := by
      refine ⟨hAL.1, fun m hm => ?_⟩
      obtain ⟨-, hon⟩ := move_holds hn hr m (by have := hm.1; omega)
      rw [hm.2.1, hm.2.2] at hon
      have h1 := hAL.2 hon (fun q p => moving_not_placed hn hr hm l q p)
      have h2 := upto_le_waiters s l (p_lt_move hn hr m (by have := hm.1; omega))
      omega
    have hTm : PMeas l w A s (R + A + 2) := ⟨R, 1, hA, Or.inr rfl, by omega⟩
    have hph : ∃ r1, Ph S D l s r1 ∧ r1 ≤ ACQ_OWED_MAX n S D + 1 := by
      by_cases hacq : acq s l
      · exact ⟨_, Or.inr ⟨hacq, rfl⟩, Nat.le_refl _⟩
      · obtain ⟨r1, h1, h2⟩ := ameas_init hn hr true S D (waits_want hn hr hP hacq)
        exact ⟨r1, Or.inl ⟨waits_want hn hr hP hacq, h1, h2⟩, by unfold ACQ_OWED_MAX; omega⟩
    obtain ⟨r1, hph1, hr1⟩ := hph
    have hb := (bounded_ranked hn hS hD l w A0).bound hpr
      (r := (R + A + 2 - 1) * (ACQ_OWED_MAX n S D + 1) + r1)
      ⟨R + A + 2, r1, hTm, hph1, Nat.le_refl _⟩ hpaced haw
    have e : (R + A + 1 + 1) * (ACQ_OWED_MAX n S D + 1) =
        (R + A + 1) * (ACQ_OWED_MAX n S D + 1) + (ACQ_OWED_MAX n S D + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    unfold WAITER_MAX
    have e2 : R + A + 2 - 1 = R + A + 1 := by omega
    rw [e2] at hb
    have e3 : R + A + 2 = R + A + 1 + 1 := by omega
    rw [e3, e]; omega
  · have := haw.zero_of_done hP; omega

/-- info: 'Concurrency.GateLock2.waiter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiter_bounded

end Concurrency.GateLock2
