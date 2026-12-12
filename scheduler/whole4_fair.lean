-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_live

/-!
# scheduler/whole4_fair.lean

The rest of scheduler/whole3_live.lean's statements for the program
the kernel runs (PLAN.md, G8p, Part 2, L3): scheduler/whole4_live.lean
has the pass's bound and one enqueue's; this module has what else
that module proved of whole3's program, at this program's pcs.

* `pc_lt`, `local_reach`: no CPU runs off the listing, and the pass's
  locals are within what the ranking reads, in every reachable state.
* `ranked`: the pass's ranking as model/Progress.lean's `Ranked`
  (positive in `schedule`, raised by no step, lowered by every step
  of the CPU waited on), for the modules that compose it with a
  clock (the tick's, the reschedule interrupt's).
* `drain_bounded`: the drain is over within `DRAIN_MAX n = DRAIN_BATCH
  * TB + 11` steps of the CPUs waited on, whatever is on the list.
* `tenure_bounded`: a ticket's tenure, from its fetch-and-add to its
  release, within `n * CORE`.
* `waits_of`: someone is always waited on, and stays waited on until
  it moves; so `schedule_fair`: under a scheduler that moves every
  CPU in every `F` steps the pass is over within `F * SCHED_MAX n`
  steps of all CPUs.

All in the model's own steps (the costs `PLAIN`, nothing charged), as
whole3_live's are.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n}

/-! ## Where a step leads -/

private def staysOut (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (q ≤ 83))

private theorem out_tbl : allPcs prog 299
    (fun p => decide (83 ≤ p) || p == 6 || p == 28) staysOut = true := by decide +kernel

private def staysIn (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (83 ≤ q) && decide (q ≤ 298))

private theorem in_tbl : allPcs prog 299
    (fun p => !(decide (83 ≤ p) && decide (p ≤ 297)) || p == 231) staysIn = true := by
  decide +kernel

/-- Before the drain a step stays before it or reaches its exchange;
in `schedule` a step stays in it, but for the return. -/
theorem flow (hL : LinkFacts s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 299) :
    ((s.cpu k).pc ≤ 82 → ((step prog s k v).cpu k).pc ≤ 83) ∧
    (83 ≤ (s.cpu k).pc → inSched ((step prog s k v).cpu k).pc ∨
      ((s.cpu k).pc = 298 ∧ ((step prog s k v).cpu k).pc = 6)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h6 : (s.cpu k).pc = 6
    · have : ((step prog s k v).cpu k).pc = 7 := by
        step_simp h6 prog_eq with [progL]; simp [upd_apply, h6]
      omega
    · by_cases h28 : (s.cpu k).pc = 28
      · have : ((step prog s k v).cpu k).pc = 29 := by
          step_simp h28 prog_eq with [progL]; simp [upd_apply, h28]
        omega
      · obtain ⟨i, hi, chk⟩ := allPcs_get out_tbl hlt (by simp [h6, h28]; omega)
        simp only [staysOut, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
        exact chk.2 _ (step_pc_succs (v := v) hi chk.1)
  · by_cases h298 : (s.cpu k).pc = 298
    · right
      refine ⟨h298, ?_⟩
      step_simp h298 prog_eq with [progL]; simp [upd_apply, h298]
    · left
      by_cases h231 : (s.cpu k).pc = 231
      · rw [inSched, hL.land k v h231]; omega
      · obtain ⟨i, hi, chk⟩ := allPcs_get in_tbl hlt (by simp [h231]; omega)
        simp only [staysIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
        exact chk.2 _ (step_pc_succs (v := v) hi chk.1)

/-- No CPU runs off the end of the program. -/
theorem pc_lt (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).pc < 299 := by
  induction h with
  | refl => simp [init]
  | @next s j v hr ih =>
    by_cases hjk : k = j
    · subst hjk
      have hf := flow (link_reach hn hr) k v ih
      by_cases h82 : (s.cpu k).pc ≤ 82
      · have := hf.1 h82; omega
      · rcases hf.2 (by omega) with h1 | h1
        · unfold inSched at h1; omega
        · omega
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-- The pass's locals, of every reachable state. -/
theorem local_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n) :
    LocalInv (s.cpu d) := by
  induction h with
  | refl =>
    exact ⟨fun h => by simp [init] at h, fun h => by simp [init] at h, fun h => by simp [init] at h,
      fun h => by simp [init] at h⟩
  | @next s j v hr ih =>
    by_cases hjd : d = j
    · subst hjd
      have hL := link_reach hn hr
      have hf := flow hL d v (pc_lt hn hr d)
      by_cases h82 : (s.cpu d).pc ≤ 82
      · have := hf.1 h82
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · rcases hf.2 (by omega) with h1 | h1
        · exact (mu_own plain_ok hr hL d v ih (by unfold inSched; have := pc_lt hn hr d; omega)
            h1).1
        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · rw [step_cpu_other prog s j d v hjd]; exact ih

/-! ## The ranking as a `Ranked` -/

private theorem lt_ite {p : Prop} [Decidable p] {x a b : Nat} (h1 : p → x < a)
    (h2 : ¬ p → x < b) : x < if p then a else b := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

theorem rest_pos {K : Costs} {c : Cpu} (h : inSched c.pc) : 0 < rest K n c := by
  unfold inSched at h
  unfold rest B157 B207
  repeat' (refine lt_ite (fun _ => ?_) (fun _ => ?_))
  all_goals omega

/-- `m` is `d`'s ranking in `s`: whole4_live's `mu`, nothing charged. -/
def Meas (d : Fin n) (s : Sys n) (m : Nat) : Prop := m = mu PLAIN s d

/-- The ranking is one: positive in `schedule`, raised by no step,
lowered by every step of the CPU waited on. -/
theorem ranked (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Ranked prog (init n) (InSched d) (Aw d) (Meas d) where
  pos := by
    intro s m _ hP hm
    have := rest_pos (K := PLAIN) (n := n) (c := s.cpu d) hP
    rw [hm]; unfold mu; omega
  step := by
    intro s m k v hr hP hm hP'
    have hL := link_reach hn hr
    refine ⟨_, rfl, ?_⟩
    rw [hm]
    by_cases hk : k = d
    · subst hk
      obtain ⟨-, h1, h2⟩ := mu_own plain_ok hr hL k v (local_reach hn hr k) hP hP'
      exact ⟨h1, fun ha => by have := h2 ha; omega⟩
    · obtain ⟨h1, h2⟩ := mu_other plain_ok hr hL d k hk v
      exact ⟨h1, fun ha => by have := h2 ha; omega⟩

theorem meas_entry (d : Fin n) (hp : (s.cpu d).pc = 83) : Meas d s (SCHED_MAX n) :=
  (mu_entry (K := PLAIN) d hp).symm

/-! ## The drain -/

/-- In the drain. -/
def InDrain (d : Fin n) (s : Sys n) : Prop := 83 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 141

/-- The drain's bound: `DRAIN_BATCH` threads, each a link, a lock, an
insert and a count; the two exchanges and the tests around them; the
remainder's store and the call for another pass. -/
def DRAIN_MAX (n : Nat) : Nat := DB * TB PLAIN n + 11

theorem rest_floor {K : Costs} {c : Cpu} (h : 83 ≤ c.pc ∧ c.pc ≤ 141) :
    B142 K n < rest K n c := by
  unfold rest
  repeat' (refine lt_ite (fun _ => ?_) (fun _ => ?_))
  all_goals omega

/-- **The drain is bounded by its batch.** From the pass's entry, the
CPUs `d` waits on take at most `DRAIN_MAX n` steps before the drain
is over, whatever is on the list. -/
theorem drain_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InDrain d) (Aw d) s σ c) : c ≤ DRAIN_MAX n := by
  have := (ranked hn d).bound_above (P' := InDrain d) (lo := B142 PLAIN n)
    (fun s h => (show inSched (s.cpu d).pc from ⟨h.1, Nat.le_trans h.2 (by decide)⟩))
    (fun {s m} _ hP hm => by
      have := rest_floor (K := PLAIN) (n := n) (c := s.cpu d) hP
      rw [hm]; unfold mu; omega)
    hr ⟨by omega, by omega⟩ (meas_entry d hp) ha
  unfold SCHED_MAX SCHED_MAX_OF at this
  unfold DRAIN_MAX
  omega

/-! ## A ticket's tenure -/

/-- `d` holds a ticket: from the first load of the owner word after
its fetch-and-add to its release, at any of the three enqueues or the
pick. -/
def Holding (d : Fin n) (s : Sys n) : Prop := inTenure (s.cpu d).pc

/-- In a tenure the pass's awaited CPU is the enqueue's. -/
theorem aw_tenure (d k : Fin n) (ht : inTenure (s.cpu d).pc) : Aw d s k ↔ AwW d s k := by
  unfold Aw AwW
  by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
  · rw [ite_eq_left c1, ite_eq_left c1]
  · have c2 : ¬ ((90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧
        s.g "wnext" ((s.cpu d).l "wc") = PENDING) := by
      unfold inTenure at ht; omega
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c1]

theorem lockPart_pos (hr : Reach prog (init n) s) (d : Fin n) (ht : inTenure (s.cpu d).pc) :
    0 < lockPart PLAIN s (s.cpu d) := by
  unfold lockPart
  rw [ite_eq_left ht]
  split
  · rename_i hs
    have hsv : HoldsTicket (s.cpu d) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
      rw [hs]; exact holds_self ht
    have := (owner_work 0 hr hsv).1
    unfold ownerCost; omega
  · omega

theorem ranked_tenure (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Ranked prog (init n) (Holding d) (Aw d) (fun s m => m = lockPart PLAIN s (s.cpu d)) where
  pos := by
    intro s m hr hP hm
    rw [hm]; exact lockPart_pos hr d hP
  step := by
    intro s m k v hr hP hm hP'
    have hP0 : inTenure (s.cpu d).pc := hP
    have hP1 : inTenure ((step prog s k v).cpu d).pc := hP'
    refine ⟨_, rfl, ?_⟩
    rw [hm]
    by_cases hk : k = d
    · subst hk
      have hlt := pc_lt hn hr k
      have hL := link_reach hn hr
      by_cases h82 : (s.cpu k).pc ≤ 82
      · -- the arrival's enqueue
        have hw : inWork (s.cpu k).pc := by unfold inWork; unfold inTenure at hP0; omega
        have hw' : inWork ((step prog s k v).cpu k).pc := by
          have := (flow hL k v hlt).1 h82
          unfold inWork; unfold inTenure at hP1; omega
        obtain ⟨h1, h2⟩ := (muW_own plain_ok hr k v hw).1 hw'
        have e0 : restW PLAIN n (s.cpu k) = 1 := by
          unfold restW; unfold inTenure at hP0
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have e1 : restW PLAIN n ((step prog s k v).cpu k) = 1 := by
          unfold restW; unfold inTenure at hP1; unfold inWork at hw'
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        unfold muW at h1 h2
        rw [e0, e1] at h1 h2
        exact ⟨by omega, fun ha => by have := h2 ((aw_tenure k k hP0).1 ha); omega⟩
      · -- a tenure of the pass
        have hin : inSched (s.cpu k).pc := by unfold inSched; omega
        have hin' : inSched ((step prog s k v).cpu k).pc := by
          rcases (flow hL k v hlt).2 (by omega) with h | h
          · exact h
          · unfold inTenure at hP1; omega
        have hloc := local_reach hn hr k
        obtain ⟨hrs, hp0, hp1, -⟩ := rest_same (K := PLAIN) k v hloc hin hP0
        obtain ⟨-, h1, h2⟩ := mu_own plain_ok hr hL k v hloc hin hin'
        unfold mu at h1 h2
        rw [hrs, hp0, hp1] at h1 h2
        exact ⟨by omega, fun ha => by have := h2 ha; omega⟩
    · have hc : (step prog s k v).cpu d = s.cpu d := step_cpu_other prog s k d v (Ne.symm hk)
      rw [hc]
      obtain ⟨h1, h2⟩ := lockPart_other plain_ok hr d k hk v
      refine ⟨h1, fun ha => ?_⟩
      unfold Aw at ha
      by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
      · rw [ite_eq_left c1] at ha
        have := h2 c1.1 c1.2 ha
        omega
      · have c2 : ¬ ((90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧
            s.g "wnext" ((s.cpu d).l "wc") = PENDING) := by
          unfold inTenure at hP0; omega
        rw [ite_eq_right c1, ite_eq_right c2] at ha
        exact absurd ha hk

/-- A tenure and the waits before it: a section for each CPU that can
be ahead, and its own. -/
theorem lockPart_bound (hr : Reach prog (init n) s) (d : Fin n) :
    lockPart PLAIN s (s.cpu d) ≤ n * Whole3.CORE := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
  have hC : Whole3.CORE = 53 := rfl
  have hmul : n * Whole3.CORE = (n - 1) * Whole3.CORE + Whole3.CORE := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.succ_mul]
  unfold lockPart
  split
  · rename_i ht
    split
    · rename_i hs
      have hsv : HoldsTicket (s.cpu d) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
        rw [hs]; exact holds_self ht
      have := (owner_work 0 hr hsv).2.1
      have hk : PLAIN.record = 0 ∧ PLAIN.drop = 0 := ⟨rfl, rfl⟩
      unfold ownerCost
      split <;> omega
    · have hw := wait_le plain_ok hr d
      have hW : WAIT PLAIN n = (n - 1) * Whole3.CORE := by
        unfold WAIT Costs.tenure PLAIN; simp
      have hS : SECM (s.cpu d) ≤ 47 := by
        unfold SECM; split
        · exact Nat.le_refl _
        · decide
      have hk : PLAIN.record = 0 ∧ PLAIN.drop = 0 := ⟨rfl, rfl⟩
      omega
  · exact Nat.zero_le _

/-- **A ticket's tenure is bounded.** From the first load of the owner
word after the fetch-and-add that takes a ticket to the one that
releases it, at any of the three enqueues or the pick, the CPUs
waited on (the holders of the tickets ahead, one after another, then
the CPU itself) take at most `n * CORE` steps: a section for each of
the n - 1 CPUs that can be ahead, and its own. -/
theorem tenure_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (Holding d) (Aw d) s σ c) : c ≤ n * Whole3.CORE :=
  Nat.le_trans ((ranked_tenure hn d).bound hr rfl ha) (lockPart_bound hr d)

/-! ## Under a scheduler

Someone is always waited on, and stays so until it moves: so under a
scheduler that gives every CPU a step in every `F`, the awaited steps
are a bound on all steps. -/

/-- A link has one pusher: whole3's wake-list invariant (whole3_w.lean,
`lnk1`), read across the refinement as `LinkFacts` is. -/
theorem linker_unique {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) c)
    (j k : Fin n) (τ : Nat) (hj : linking (c.cpu j) τ) (hk : linking (c.cpu k) τ) : j = k := by
  obtain ⟨a, ha, he⟩ := refines hr
  obtain ⟨Q, L, hG⟩ := Whole3.good_reach hn ha
  have ht : ∀ d, (a.cpu d).l "t" = (c.cpu d).l "t" := fun d => local_eq he d "t" (by decide)
  have hp : ∀ d, (c.cpu d).pc = 79 → (a.cpu d).pc = 66 := fun d h => by
    rw [pc_eq he d, h]; decide
  exact hG.jw.lnk1 j k τ ⟨(ht j).trans hj.1, hp j hj.2⟩ ⟨(ht k).trans hk.1, hp k hk.2⟩

theorem Aw_lock (d k : Fin n)
    (c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)) :
    Aw d s k ↔ HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
  unfold Aw; rw [ite_eq_left c1]

theorem Aw_pend (d k : Fin n)
    (c1 : ¬ (inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)))
    (c2 : (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    Aw d s k ↔ linking (s.cpu k) ((s.cpu d).l "wc") := by
  unfold Aw; rw [ite_eq_right c1, ite_eq_left c2]

theorem Aw_self (d k : Fin n)
    (c1 : ¬ (inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)))
    (c2 : ¬ ((90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING)) :
    Aw d s k ↔ k = d := by
  unfold Aw; rw [ite_eq_right c1, ite_eq_right c2]

/-- A drainer going round a link that still reads PENDING stays there. -/
theorem pend_step (hL : LinkFacts s) (d : Fin n) (v : Nat)
    (hp : 90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93)
    (hm : s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    (90 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 93) ∧
    ((step prog s d v).cpu d).l "wc" = (s.cpu d).l "wc" ∧
    (step prog s d v).g "wnext" ((s.cpu d).l "wc") = s.g "wnext" ((s.cpu d).l "wc") := by
  have hg : (step prog s d v).g "wnext" ((s.cpu d).l "wc") = s.g "wnext" ((s.cpu d).l "wc") := by
    rw [wnext_step d v, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
  have hP : PENDING = 65 := rfl
  refine ⟨?_, ?_, hg⟩
  · rcases (show (s.cpu d).pc = 90 ∨ (s.cpu d).pc = 91 ∨ (s.cpu d).pc = 92 ∨
        (s.cpu d).pc = 93 by omega) with h | h | h | h
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]
    · have hw : (s.cpu d).l "wn" = 65 := by
        rcases hL.wn d (Or.inl h) with e | e <;> omega
      step_simp h prog_eq with [progL]; simp [upd_apply, h, hw]
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]
  · rcases (show (s.cpu d).pc = 90 ∨ (s.cpu d).pc = 91 ∨ (s.cpu d).pc = 92 ∨
        (s.cpu d).pc = 93 by omega) with h | h | h | h
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]
    · have hw : (s.cpu d).l "wn" = 65 := by
        rcases hL.wn d (Or.inl h) with e | e <;> omega
      step_simp h prog_eq with [progL]; simp [upd_apply, h, hw]
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]
    · step_simp h prog_eq with [progL]; simp [upd_apply, h]

/-- A CPU whose ticket is being served keeps its lock's owner word
against every other CPU's step. -/
theorem turn_other (hr : Reach prog (init n) s) (d j : Fin n) (hjd : j ≠ d) (v : Nat)
    (ht : inTenure (s.cpu d).pc) (hs : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)) :
    (step prog s j v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
  have held : HoldsTicket (s.cpu d) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
    rw [hs]; exact holds_self ht
  rw [served_owner_stable v hjd hr held, hs]

/-- **Someone is waited on, and stays waited on until it moves**, for
every goal whose awaited CPU is `Aw d`'s (scheduler/loop_irq4.lean's
is "`d` is at its drain"). -/
theorem waits_of (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (P : Sys n → Prop) :
    Waits prog (init n) P (Aw d) where
  some := fun hr _ => awaited_exists hn hr d
  stable := by
    intro s k j v hr _ hA hjk _
    have hL := link_reach hn hr
    have hck : (step prog s j v).cpu k = s.cpu k := step_cpu_other prog s j k v (Ne.symm hjk)
    by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
    · -- `d` spins behind `k`
      rw [Aw_lock d k c1] at hA
      have hown : (step prog s j v).g "lk_owner" (lq (s.cpu d)) = s.g "lk_owner" (lq (s.cpu d)) :=
        served_owner_stable v hjk hr hA
      have hgoal : inTenure ((step prog s j v).cpu d).pc ∧
          lq ((step prog s j v).cpu d) = lq (s.cpu d) ∧
          ltk ((step prog s j v).cpu d) = ltk (s.cpu d) := by
        by_cases hjd : j = d
        · subst hjd
          have hd := holds_self c1.1
          have hb := held_bounds hr hd
          have hd' := keep_issued j j v _ _ (tickets_safe hr) hd (by rw [hown]; exact hb.1)
          exact holds_tenure.1 hd'
        · rw [step_cpu_other prog s j d v (Ne.symm hjd)]
          exact ⟨c1.1, rfl, rfl⟩
      obtain ⟨g1, g2, g3⟩ := hgoal
      rw [Aw_lock d k ⟨g1, by rw [g2, g3, hown]; exact c1.2⟩, hck, g2, hown]
      exact hA
    · by_cases c2 : (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧
          s.g "wnext" ((s.cpu d).l "wc") = PENDING
      · -- `d` waits on the link `k` is about to write
        rw [Aw_pend d k c1 c2] at hA
        have hgoal : (90 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 93) ∧
            ((step prog s j v).cpu d).l "wc" = (s.cpu d).l "wc" ∧
            (step prog s j v).g "wnext" ((s.cpu d).l "wc") = PENDING := by
          by_cases hjd : j = d
          · subst hjd
            obtain ⟨p1, p2, p3⟩ := pend_step hL j v c2.1 c2.2
            exact ⟨p1, p2, by rw [p3]; exact c2.2⟩
          · rw [step_cpu_other prog s j d v (Ne.symm hjd)]
            refine ⟨c2.1, rfl, ?_⟩
            rw [wnext_step j v]
            have h79 : ¬ ((s.cpu j).pc = 79 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t") := fun h =>
              hjk (linker_unique hn hr j k _ ⟨h.2.symm, h.1⟩ hA)
            rw [ite_eq_right h79]
            split
            · rfl
            · exact c2.2
        obtain ⟨g1, g2, g3⟩ := hgoal
        have n1 : ¬ (inTenure ((step prog s j v).cpu d).pc ∧
            (step prog s j v).g "lk_owner" (lq ((step prog s j v).cpu d)) ≠
              ltk ((step prog s j v).cpu d)) := fun h => by
          have := h.1; unfold inTenure at this; omega
        rw [Aw_pend d k n1 ⟨g1, by rw [g2]; exact g3⟩, hck, g2]
        exact hA
      · -- `d` is not waiting
        rw [Aw_self d k c1 c2] at hA
        have hjd : j ≠ d := fun e => hjk (e.trans hA.symm)
        have hcd : (step prog s j v).cpu d = s.cpu d := step_cpu_other prog s j d v (Ne.symm hjd)
        have n1 : ¬ (inTenure ((step prog s j v).cpu d).pc ∧
            (step prog s j v).g "lk_owner" (lq ((step prog s j v).cpu d)) ≠
              ltk ((step prog s j v).cpu d)) := by
          rw [hcd]
          intro h
          have ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
            apply Classical.byContradiction
            intro hne; exact c1 ⟨h.1, hne⟩
          exact h.2 (turn_other hr d j hjd v h.1 ht)
        have n2 : ¬ ((90 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 93) ∧
            (step prog s j v).g "wnext" (((step prog s j v).cpu d).l "wc") = PENDING) := by
          rw [hcd]
          intro h
          have hv := h.2
          rw [wnext_step j v] at hv
          by_cases h77 : (s.cpu j).pc = 77 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t"
          · exact hL.fresh d j h.1.1 h.1.2 h77.1 h77.2
          · by_cases h79 : (s.cpu j).pc = 79 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t"
            · rw [ite_eq_right h77, ite_eq_left h79] at hv
              exact hL.wp j h79.1 hv
            · rw [ite_eq_right h77, ite_eq_right h79] at hv
              exact c2 ⟨h.1, hv⟩
        rw [Aw_self d k n1 n2]
        exact hA

theorem waits (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Waits prog (init n) (InSched d) (Aw d) := waits_of hn d _

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps, `d` has returned from `schedule` within `F * SCHED_MAX n` steps
of the drain's exchange. -/
theorem schedule_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {F : Nat}
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} (hF : Fair F σ)
    (hlen : F * SCHED_MAX n ≤ σ.length) :
    ∃ τ r, σ = τ ++ r ∧ ¬ InSched d (runTrace prog s τ) :=
  (ranked hn d).fair_exit (waits hn d) _ s σ hr (by unfold InSched inSched; omega)
    (meas_entry d hp) hF hlen

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair

/-- info: 'Scheduler.Whole4.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded

/-- info: 'Scheduler.Whole4.drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_bounded

end Scheduler.Whole4
