-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jq
import scheduler.whole4_jg

/-!
# scheduler/whole4_jl.lean

THE PASS'S BOUND AND AN ENQUEUE'S, WITH LENDERS BESIDE THE LOOP
(Linear PEB-1165, piece D4): scheduler/whole4_jq.lean's J1 and J2.

    joint_pass_bounded   J1: K.OK, LENDER_TENURE_MAX ≤ K.core,
                         n ≤ NCPU = 4 CPUs, any number m of lenders
                         (NWORK = 8, NPRIO = 4): from a pass's
                         entry in a reachable state of the joined
                         system, the awaited steps of CPUs and
                         lenders with their charges come to at most
                         SCHED_MAX_OF K (n + m)
    joint_work_bounded   J2: the same of one enqueue outside a pass,
                         at most WORK_OF K (n + m)

## How

The measure is scheduler/whole4_jq.lean's `jmu`: the loop's `mu`
with the lenders ahead in the wait and every constant at n + m
parties. A step lowers it, or does not raise it, by who takes it:

    the CPU itself       `jmu_own`: scheduler/whole4_live.lean's
                         `mu_own`, its own-step lemmas applied to
                         the stand-in system of n + m parties
                         (scheduler/whole4_lt.lean's `emb`), so
                         that `rest` and the wait's ceiling come at
                         n + m; the lock's part by
                         scheduler/whole4_jg.lean
    another CPU          `jmu_cpu`: whole4_jg's `lockPart_other_gen`
                         with the lenders' term not growing
                         (`lsum_cpu`: a lender whose ticket a CPU's
                         release makes the served one costs its own
                         tenure, at most a whole one, by
                         scheduler/whole4_jf.lean's `lender_work`)
    a lender             `jmu_lender`: `jlock_lender`, the lender's
                         three releases and its other steps; a
                         served lender's cost falls by the step and
                         its charge (`lcost_step`); a lender's
                         fetch-add takes a ticket behind every
                         waiting CPU's (`lender_enter`); no lender
                         writes a wake link (`lwnextChecked`,
                         decided)
    a lender's call      changes nothing (`jmu_lcall`)

The facts read are scheduler/whole4_jf.lean's, as `pfacts` gives
them to whole4_jg's lemmas; `JCharged.bound` is
scheduler/whole4_live.lean's `Charged.bound` with lenders among the
actors.

## The over-count

SCHED_MAX_OF K (n + m) counts every lender as one more party at
every lock. The kernel's CPU is in its pass or lending and never
both, so read at m = n the bound counts each CPU twice, and is
about twice what a system with one party a CPU would give. That
system is a different joined system and is not built.

## What this does not say

Not J3, a lender's own call: that is scheduler/whole4_jw.lean.
Nothing of more than NCPU = 4 CPUs
(Linear PEB-1177), of x86-TSO (PEB-1182), of the tick's schedules
(PEB-1180), or of a pass's fairness with lenders (not stated yet).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat} {K : Costs}

/-! ## The facts, of the loop's CPUs in the joined system -/

/-- The lock's invariant of the CPUs alone: the joined system's,
with the lenders left out. -/
theorem tsafe_cpus {x : Joint n m} (h : JSafe x) : TicketsSafe x.p := by
  rw [ticketsSafe_iff]
  obtain ⟨h1, h2, h3⟩ := h.1
  refine ⟨h1, fun k => ?_, fun k k' hne hk hk' hq => ?_⟩
  · have := h2 (Fin.castAdd m k)
    simpa [jv, mapCpu] using this
  · have ne : Fin.castAdd m k ≠ Fin.castAdd m k' := fun e =>
      hne (Fin.ext (by have := congrArg Fin.val e; simpa using this))
    have := h3 (Fin.castAdd m k) (Fin.castAdd m k') ne
    simp only [jv, Fin.addCases_left] at this
    exact this hk hk' hq

/-- **What the ranking's lock lemmas read, of the loop's CPUs in
every state the joined system reaches.** -/
theorem pfacts {x : Joint n m} (hr : JReach x) : PassFacts x.p where
  safe := tsafe_cpus (jsafe_reach hr)
  prio := jpriority hr
  fresh := fun k v q t hkt held lo hi => by
    have js' : JSafe { x with p := step prog x.p k v } := (jsafe_reach hr).pstep k v
    rcases jcovered hr q t lo hi with ⟨k', hk'⟩ | ⟨j, hj⟩
    · have ne : k' ≠ k := fun e => hkt (by rw [← e]; exact (holds_tenure.1 hk').1)
      have hk'' : HoldsTicket ((step prog x.p k v).cpu k') q t := by
        rw [step_cpu_other prog x.p k k' v ne]; exact hk'
      exact ne (holders_distinct_of (tsafe_cpus js') hk'' held)
    · have a : HoldsTicket ((emb { x with p := step prog x.p k v }).cpu (Fin.castAdd m k)) q t := by
        simpa [emb] using held
      have b : HoldsTicket ((emb { x with p := step prog x.p k v }).cpu (Fin.natAdd n j)) q t := by
        simpa [emb] using (holds_fake _ q t).2 hj
      have := holders_distinct_of (tsafe_emb js') a b
      have := congrArg Fin.val this
      simp at this; omega

/-! ## The measure, by its parts -/

/-- The lenders' tenures ahead of `c` at its lock. -/
def lsum (K : Costs) (x : Joint n m) (c : Cpu) : Nat :=
  cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" (lq c)) (lq c) (ltk c))

theorem jlockPart_eq (x : Joint n m) (c : Cpu) :
    jlockPart K x c = lockPartE K x.p (lsum K x c) c := by
  simp [jlockPart, lockPartE, jwait, lsum, Nat.add_assoc]

theorem lcost_le (hL : LENDER_TENURE_MAX ≤ K.core) {c : Cpu} (h : lrank c ≤ LENDER_TENURE_MAX) :
    lcost K c ≤ K.tenure := by
  unfold lcost Costs.tenure; split <;> omega

/-! ## A step of another CPU of the loop -/

section cpu
variable {x : Joint n m}

/-- A CPU's step does not raise what the lenders ahead cost: a
lender whose ticket comes to be served by the CPU's release costs
its own tenure, which is at most a whole one. -/
theorem lsum_cpu (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x)
    (k : Fin n) (v : Nat) (c : Cpu) :
    lsum K { x with p := step prog x.p k v } c ≤ lsum K x c := by
  have hr' : JReach ({ x with p := step prog x.p k v } : Joint n m) := hr.step (.prog k v)
  have F := pfacts hr
  unfold lsum
  show cpuSum x.ag (lcostAhead K ((step prog x.p k v).g "lk_owner" (lq c)) (lq c) (ltk c)) ≤ _
  by_cases hrel : (x.p.cpu k).pc = 73 ∨ (x.p.cpu k).pc = 133 ∨ (x.p.cpu k).pc = 197 ∨
      (x.p.cpu k).pc = 285
  · have hown := owner_release (s := x.p) k v (lq c) hrel
    by_cases hq : lq c = lq (x.p.cpu k)
    · rw [ite_eq_left hq] at hown
      rw [hown]
      have hsk : inSec (x.p.cpu k).pc := by unfold inSec; omega
      have htk : inTenure (x.p.cpu k).pc := by unfold inTenure; omega
      have hk := holds_self htk
      have hksv := section_served_of F.safe k hsk
      refine cpuSum_mono (fun j => ?_)
      unfold lcostAhead
      by_cases ha : lph (x.ag j).pc ≠ 0 ∧ (x.ag j).l "q" = lq c ∧ (x.ag j).l "tk" < ltk c
      · rw [ite_eq_left ha, ite_eq_left ha]
        have hno : (x.ag j).l "tk" ≠ x.p.g "lk_owner" (lq c) := fun e => by
          have a : HoldsTicket ((emb x).cpu (Fin.castAdd m k)) (lq c) (x.p.g "lk_owner" (lq c)) := by
            have : HoldsTicket (x.p.cpu k) (lq c) (x.p.g "lk_owner" (lq c)) := by
              rw [hq, ← hksv]; exact hk
            simpa [emb] using this
          have b : HoldsTicket ((emb x).cpu (Fin.natAdd n j)) (lq c) (x.p.g "lk_owner" (lq c)) := by
            simpa [emb] using (holds_fake _ _ _).2 ⟨ha.1, ha.2.1, e⟩
          have := congrArg Fin.val (holders_distinct_of (tsafe_emb (jsafe_reach hr)) a b)
          simp at this; omega
        rw [ite_eq_right hno]
        split
        · rename_i e
          have held : lholds (x.ag j) (lq c)
              ((step prog x.p k v).g "lk_owner" (lq c)) := ⟨ha.1, ha.2.1, by rw [hown]; exact e⟩
          exact lcost_le hL (lender_work hn hr' j 0 held).2.1
        · exact Nat.le_refl _
      · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
    · rw [ite_eq_right hq] at hown
      rw [hown]; exact Nat.le_refl _
  · have hnr : (x.p.cpu k).pc ≠ 73 ∧ (x.p.cpu k).pc ≠ 133 ∧ (x.p.cpu k).pc ≠ 197 ∧
        (x.p.cpu k).pc ≠ 285 := by omega
    rw [owner_keep (s := x.p) k v (lq c) hnr]; exact Nat.le_refl _

/-- Another CPU's step at the lock `d` holds a ticket of, lenders
among those ahead. -/
theorem jlock_cpu (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d k : Fin n) (hkd : k ≠ d) (v : Nat) :
    jlockPart K { x with p := step prog x.p k v } (x.p.cpu d) ≤ jlockPart K x (x.p.cpu d) ∧
    (inTenure (x.p.cpu d).pc → x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) →
      HoldsTicket (x.p.cpu k) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) →
      jlockPart K { x with p := step prog x.p k v } (x.p.cpu d) + 1 + charge K (x.p.cpu k) ≤
        jlockPart K x (x.p.cpu d)) := by
  have hr' : JReach ({ x with p := step prog x.p k v } : Joint n m) := hr.step (.prog k v)
  rw [jlockPart_eq, jlockPart_eq]
  exact lockPart_other_gen hK (pfacts hr) d k hkd v (pfacts hr') _ _ (lsum_cpu hL hn hr k v _)

/-- No step of another CPU raises `d`'s measure, and a step of the
CPU `d` is waiting on lowers it by the step and its charge. -/
theorem jmu_cpu (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d k : Fin n) (hkd : k ≠ d) (v : Nat) :
    jmu K { x with p := step prog x.p k v } d ≤ jmu K x d ∧
    (Aw d x.p k → jmu K { x with p := step prog x.p k v } d + 1 + charge K (x.p.cpu k) ≤
      jmu K x d) := by
  have hc : (step prog x.p k v).cpu d = x.p.cpu d := step_cpu_other prog x.p k d v (Ne.symm hkd)
  unfold jmu
  dsimp only
  rw [hc]
  have h1 := jlock_cpu hK hL hn hr d k hkd v
  have h2 := pn_other (jlink hn hr) d k v
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := h1.2 c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c1 c2
      have := h2.2 c2.1 c2.2 ha
      have hch : charge K (x.p.cpu k) = 0 := by
        have hp := ha.2
        unfold charge
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    · exact absurd ha hkd

end cpu

/-! ## A lender's step -/

section lender
variable {x : Joint n m}

/-- What the lock's invariant says of a lender. -/
theorem lender_lock (js : JSafe x) (j : Fin m) :
    (lph (x.ag j).pc ≠ 0 → x.p.g "lk_owner" ((x.ag j).l "q") ≤ (x.ag j).l "tk" ∧
      (x.ag j).l "tk" < x.p.g "lk_next" ((x.ag j).l "q")) ∧
    (lph (x.ag j).pc = 46 → (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q")) := by
  have prev := js.1.2.1 (Fin.natAdd n j)
  rw [jv_cpu_lender] at prev
  have eg : (jv x).g = x.p.g := rfl
  rw [eg] at prev
  rcases lph_values (x.ag j).pc with h | h | h | h <;>
    simp [lview, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit, Whole3.lq,
      Whole3.ltk, Whole3.lsv, h] at prev ⊢ <;> first | exact prev | omega | simp_all

/-- Off its three releases a lender's step keeps the owner word. -/
theorem lownerChecked :
    allPcs RunQueue3.prog 190 (fun p => p == 89 || p == 108 || p == 143 || !onPathB p)
      (fun _ i => i.keepsW "lk_owner") = true := by decide +kernel

theorem lender_owner_keep (j : Fin m) (v : Nat) (hl : LPath (x.ag j))
    (hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143) (q : Nat) :
    (lstep x j v).p.g "lk_owner" q = x.p.g "lk_owner" q := by
  have hb : (x.ag j).pc < 190 := by unfold LPath at hl; omega
  obtain ⟨i, hi, chk⟩ := allPcs_get lownerChecked hb
    (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne]
        exact ⟨⟨⟨hnr.1, hnr.2.1⟩, hnr.2.2⟩, onPathB_of hl⟩)
  exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
    (fun ins h => by
      have h' : RunQueue3.prog[(x.ag j).pc]? = some ins := h
      rw [hi] at h'; cases h'; exact chk) q

/-- A release moves its own queue's owner word by one, and the
lender is then outside every phase. -/
theorem lender_release (j : Fin m) (v : Nat)
    (hrel : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143) (q : Nat) :
    (lstep x j v).p.g "lk_owner" q =
      (if q = (x.ag j).l "q" then x.p.g "lk_owner" q + 1 else x.p.g "lk_owner" q) ∧
    lph ((lstep x j v).ag j).pc = 0 := by
  show (step RunQueue3.prog x.sa j v).g "lk_owner" q = _ ∧
    lph ((step RunQueue3.prog x.sa j v).cpu j).pc = 0
  rcases hrel with hp | hp | hp
  all_goals
    have hp' : (x.sa.cpu j).pc = _ := hp
    step_simp hp' RunQueue3.prog_eq
    simp [Store.set_def, Joint.sa, lph]
    split <;> simp_all

/-- A lender outside every phase comes to hold a ticket only by its
fetch-add, and the ticket is the next-ticket word's. -/
theorem lenterChecked :
    allPcs RunQueue3.prog 190 (fun p => lph p != 0 || p == 81 || !onPathB p)
      (fun p i => i.plain && (i.succs p).all (fun p' => lph p' == 0)) = true := by decide +kernel

theorem lender_enter (j : Fin m) (v : Nat) (hl : LPath (x.ag j)) (h0 : lph (x.ag j).pc = 0)
    (h1 : lph ((lstep x j v).ag j).pc ≠ 0) :
    ((lstep x j v).ag j).l "tk" = x.p.g "lk_next" (((lstep x j v).ag j).l "q") := by
  have hb : (x.ag j).pc < 190 := by unfold LPath at hl; omega
  by_cases hp : (x.ag j).pc = 81
  · show ((step RunQueue3.prog x.sa j v).cpu j).l "tk" =
      x.p.g "lk_next" (((step RunQueue3.prog x.sa j v).cpu j).l "q")
    have hp' : (x.sa.cpu j).pc = 81 := hp
    step_simp hp' RunQueue3.prog_eq
    simp [upd_apply, Joint.sa]
  · obtain ⟨i, hi, chk⟩ := allPcs_get lenterChecked hb
      (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq,
            beq_eq_false_iff_ne]
          exact ⟨⟨h0, hp⟩, onPathB_of hl⟩)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
    have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
    exact absurd (chk.2 _ (step_pc_succs (v := v) hi' chk.1)) h1

/-- Off its releases a lender that holds a ticket still holds it. -/
theorem lender_keeps (js : JSafe x) (j : Fin m) (v : Nat) (hl : LPath (x.ag j))
    (hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143)
    (h : lph (x.ag j).pc ≠ 0) :
    lph ((lstep x j v).ag j).pc ≠ 0 ∧ ((lstep x j v).ag j).l "q" = (x.ag j).l "q" ∧
      ((lstep x j v).ag j).l "tk" = (x.ag j).l "tk" := by
  have keep := (lender_tickets js.1 j v hl ((x.ag j).l "q")).2.2 ((x.ag j).l "tk") ⟨h, rfl, rfl⟩
    (by have := lender_owner_keep j v hl hnr ((x.ag j).l "q")
        have e : (step RunQueue3.prog x.sa j v).g "lk_owner" ((x.ag j).l "q") =
          x.p.g "lk_owner" ((x.ag j).l "q") := this
        rw [e]; exact ((lender_lock js j).1 h).1)
  exact keep

/-- **A step of a lender whose ticket is being served, short of its
release, lowers its cost by the step and its charge.** -/
theorem lcost_step (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (j : Fin m) (v : Nat)
    (hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143) {q : Nat}
    (held : lholds (x.ag j) q (x.p.g "lk_owner" q)) :
    lcost K ((lstep x j v).ag j) + 1 + lcharge K (x.ag j) ≤ lcost K (x.ag j) := by
  have hl := lpath_reach hr j
  have js := jsafe_reach hr
  obtain ⟨hph', _, _⟩ := lender_keeps js j v hl hnr held.1
  have hfall := (lender_work hn hr j v held).2.2 hph'
  by_cases hc : lph (x.ag j).pc = 46
  · obtain ⟨_, h87, h143⟩ := (lph_crit _).1 hc
    have hb : (x.ag j).pc < 190 := by omega
    obtain ⟨i, hi, hf⟩ := allPcs_get lcritChecked hb
      (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
          exact ⟨hc, onPathB_of hl⟩)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
    have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
    have hc' : lph ((lstep x j v).ag j).pc = 46 :=
      (hf.2 _ (step_pc_succs (v := v) hi' hf.1)).resolve_right hph'
    have hch : lcharge K (x.ag j) = 0 := by
      unfold lcharge
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [lcost, hc, hc', ite_true, hch]
    omega
  · have hpoll := lph_poll held.1 hc
    by_cases h83 : (x.ag j).pc = 83 ∧ (x.ag j).l "sv" = (x.ag j).l "tk"
    · have hc' : lph ((lstep x j v).ag j).pc = 46 := by
        show lph ((step RunQueue3.prog x.sa j v).cpu j).pc = 46
        have hp' : (x.sa.cpu j).pc = 83 := h83.1
        have he : (x.sa.cpu j).l "sv" = (x.sa.cpu j).l "tk" := h83.2
        step_simp hp' RunQueue3.prog_eq
        simp [lph, he]
      have hch : lcharge K (x.ag j) = K.record := by
        unfold lcharge
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h83]
      simp only [lcost, hc, hc', ite_true, ite_false, hch]
      omega
    · have hch : lcharge K (x.ag j) = 0 := by
        unfold lcharge
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h83]
      simp only [lcost, hc, ite_false, hch]
      split <;> omega

/-- A CPU of the loop and a lender do not hold one ticket. -/
theorem cpu_lender_distinct (js : JSafe x) (k : Fin n) (j : Fin m) {q t : Nat}
    (hk : HoldsTicket (x.p.cpu k) q t) (hj : lholds (x.ag j) q t) : False := by
  have a : HoldsTicket ((emb x).cpu (Fin.castAdd m k)) q t := by simpa [emb] using hk
  have b : HoldsTicket ((emb x).cpu (Fin.natAdd n j)) q t := by
    simpa [emb] using (holds_fake _ q t).2 hj
  have := congrArg Fin.val (holders_distinct_of (tsafe_emb js) a b)
  simp at this; omega

/-- Nor do two lenders. -/
theorem lenders_distinct (js : JSafe x) (j j' : Fin m) {q t : Nat}
    (hj : lholds (x.ag j) q t) (hj' : lholds (x.ag j') q t) : j = j' := by
  have a : HoldsTicket ((emb x).cpu (Fin.natAdd n j)) q t := by
    simpa [emb] using (holds_fake _ q t).2 hj
  have b : HoldsTicket ((emb x).cpu (Fin.natAdd n j')) q t := by
    simpa [emb] using (holds_fake _ q t).2 hj'
  have := congrArg Fin.val (holders_distinct_of (tsafe_emb js) a b)
  simp at this
  exact Fin.ext this

/-- **A lender's step at the lock `d` holds a ticket of**: `d`'s part
does not grow, and falls by the step and its charge if the lender
holds the ticket being served. -/
theorem jlock_lender (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core)
    (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d : Fin n) (j : Fin m) (v : Nat)
    (hne : (x.ag j).pc ≠ LRET) :
    jlockPart K (lstep x j v) (x.p.cpu d) ≤ jlockPart K x (x.p.cpu d) ∧
    (inTenure (x.p.cpu d).pc → x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) →
      lholds (x.ag j) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) →
      jlockPart K (lstep x j v) (x.p.cpu d) + 1 + lcharge K (x.ag j) ≤
        jlockPart K x (x.p.cpu d)) := by
  by_cases hnt : ¬ inTenure (x.p.cpu d).pc
  · refine ⟨?_, fun h => absurd h hnt⟩
    simp [jlockPart, hnt]
  have ht : inTenure (x.p.cpu d).pc := Decidable.not_not.1 hnt
  have hd := holds_self ht
  have js := jsafe_reach hr
  have hl := lpath_reach hr j
  have hr' : JReach (lstep x j v) := hr.step (.lender j v hne)
  have F := pfacts hr
  have F' := pfacts hr'
  have hb := held_bounds_of F.safe hd
  have hothers : ∀ j', j' ≠ j → (lstep x j v).ag j' = x.ag j' := fun j' h =>
    step_cpu_other RunQueue3.prog x.sa j j' v h
  by_cases hrel : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143
  · -- a release
    obtain ⟨hown, hph'⟩ := lender_release (x := x) j v hrel (lq (x.p.cpu d))
    have hc46 : lph (x.ag j).pc = 46 := by rcases hrel with h | h | h <;> simp [lph, h]
    have hjtk := (lender_lock js j).2 hc46
    have hch : lcharge K (x.ag j) = K.drop := by
      unfold lcharge
      rw [ite_eq_right (by omega), ite_eq_left hrel]
    by_cases hq : lq (x.p.cpu d) = (x.ag j).l "q"
    · rw [ite_eq_left hq] at hown
      have hjh : lholds (x.ag j) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) :=
        ⟨by rw [hc46]; decide, hq.symm, by rw [hq]; exact hjtk⟩
      have hs : x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) := fun e =>
        cpu_lender_distinct js d j (e ▸ hd) hjh
      have hjc : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
          (ltk (x.p.cpu d)) (x.ag j) = lcost K (x.ag j) := by
        unfold lcostAhead
        rw [ite_eq_left ⟨hjh.1, hjh.2.1, by have := hjh.2.2; have := hb.1; omega⟩,
          ite_eq_left hjh.2.2]
      have hpos := (lender_work hn hr j v hjh).1
      have hjcost : 1 + K.drop ≤ lcost K (x.ag j) := by
        unfold lcost; simp only [hc46, ite_true]; omega
      have hge := cpuSum_ge x.ag
        (lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) j
      rw [hjc] at hge
      by_cases ht' : x.p.g "lk_owner" (lq (x.p.cpu d)) + 1 = ltk (x.p.cpu d)
      · -- `d`'s turn
        have hnsd : ¬ inSec (x.p.cpu d).pc := fun h => hs (section_served_of F.safe d h).symm
        have hpl := ownerRank_poll_le ht hnsd
        have e : (lstep x j v).p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d) :=
          hown.trans ht'
        simp only [jlockPart, ht, hs, e, ite_true, ite_false, jwait]
        unfold ownerCost
        simp only [hnsd, ite_false]
        rw [hch]
        constructor <;> intros <;> omega
      · -- still behind
        have e : (lstep x j v).p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) := by
          rw [hown]; exact ht'
        have W : wait K (lstep x j v).p (x.p.cpu d) ≤ wait K x.p (x.p.cpu d) := by
          unfold wait
          rw [hown]
          refine cpuSum_mono (fun k => ?_)
          show costAhead K _ _ _ (x.p.cpu k) ≤ _
          unfold costAhead
          by_cases ha : inTenure (x.p.cpu k).pc ∧ lq (x.p.cpu k) = lq (x.p.cpu d) ∧
              ltk (x.p.cpu k) < ltk (x.p.cpu d)
          · have hko : ltk (x.p.cpu k) ≠ x.p.g "lk_owner" (lq (x.p.cpu d)) := fun e' =>
              cpu_lender_distinct js k j (holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩) hjh
            rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hko]
            split
            · rename_i e'
              have hk' : HoldsTicket ((lstep x j v).p.cpu k) (lq (x.p.cpu d))
                  ((lstep x j v).p.g "lk_owner" (lq (x.p.cpu d))) := by
                rw [hown]; exact holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩
              exact ownerCost_le_of hK F' hk'
            · exact Nat.le_refl _
          · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
        have L : lsum K (lstep x j v) (x.p.cpu d) + (1 + K.drop) ≤ lsum K x (x.p.cpu d) := by
          unfold lsum
          rw [hown]
          refine cpuSum_drop (fun j' => ?_) j (1 + K.drop) ?_
          · by_cases hj' : j' = j
            · subst hj'
              unfold lcostAhead
              rw [ite_eq_right (fun h => h.1 hph')]; exact Nat.zero_le _
            · rw [hothers j' hj']
              unfold lcostAhead
              by_cases ha : lph (x.ag j').pc ≠ 0 ∧ (x.ag j').l "q" = lq (x.p.cpu d) ∧
                  (x.ag j').l "tk" < ltk (x.p.cpu d)
              · have hno : (x.ag j').l "tk" ≠ x.p.g "lk_owner" (lq (x.p.cpu d)) := fun e' =>
                  hj' (lenders_distinct js j' j ⟨ha.1, ha.2.1, e'⟩ hjh)
                rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hno]
                split
                · rename_i e'
                  have held' : lholds ((lstep x j v).ag j') (lq (x.p.cpu d))
                      ((lstep x j v).p.g "lk_owner" (lq (x.p.cpu d))) := by
                    rw [hothers j' hj', hown]; exact ⟨ha.1, ha.2.1, e'⟩
                  have := lcost_le (K := K) hL (lender_work hn hr' j' 0 held').2.1
                  rwa [hothers j' hj'] at this
                · exact Nat.le_refl _
              · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
          · have z : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d)) + 1) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) ((lstep x j v).ag j) = 0 := by
              unfold lcostAhead
              exact ite_eq_right (fun h => h.1 hph')
            rw [z, hjc]; omega
        have L' : cpuSum (lstep x j v).ag (lcostAhead K
            ((lstep x j v).p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
            (ltk (x.p.cpu d))) + (1 + K.drop) ≤ cpuSum x.ag (lcostAhead K
            (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) := L
        simp only [jlockPart, ht, hs, e, ite_false, ite_true, jwait]
        rw [hch]
        constructor <;> intros <;> omega
    · -- at another lock
      rw [ite_eq_right hq] at hown
      have W : wait K (lstep x j v).p (x.p.cpu d) = wait K x.p (x.p.cpu d) := by
        unfold wait; rw [hown]; rfl
      have L : cpuSum (lstep x j v).ag (lcostAhead K
          (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
          (ltk (x.p.cpu d))) ≤ cpuSum x.ag (lcostAhead K
          (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) := by
        refine cpuSum_mono (fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'
          unfold lcostAhead
          rw [ite_eq_right (fun h => h.1 hph')]; exact Nat.zero_le _
        · rw [hothers j' hj']; exact Nat.le_refl _
      simp only [jlockPart, ht, ite_true, jwait, hown, W]
      split
      · exact ⟨Nat.le_refl _, fun _ h => absurd ‹_› h⟩
      · exact ⟨by omega, fun _ _ h => absurd h.2.1.symm hq⟩
  · -- no release: the owner word stands
    have hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143 := by omega
    have hown := lender_owner_keep (x := x) j v hl hnr (lq (x.p.cpu d))
    have W : wait K (lstep x j v).p (x.p.cpu d) = wait K x.p (x.p.cpu d) := by
      unfold wait; rw [hown]; rfl
    by_cases hs : x.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d)
    · simp only [jlockPart, ht, ite_true, hown, hs]
      exact ⟨Nat.le_refl _, fun _ h => absurd rfl h⟩
    · have hterm : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
            (ltk (x.p.cpu d)) ((lstep x j v).ag j) ≤
          lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
            (ltk (x.p.cpu d)) (x.ag j) ∧
          (lholds (x.ag j) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) →
            lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) ((lstep x j v).ag j) + (1 + lcharge K (x.ag j)) ≤
              lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) (x.ag j)) := by
        by_cases hh : lph (x.ag j).pc ≠ 0
        · obtain ⟨hph', hq', htk'⟩ := lender_keeps js j v hl hnr hh
          by_cases ha : (x.ag j).l "q" = lq (x.p.cpu d) ∧ (x.ag j).l "tk" < ltk (x.p.cpu d)
          · have e1 : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) (x.ag j) =
                (if (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d)) then lcost K (x.ag j)
                 else K.tenure) := by
              unfold lcostAhead; exact ite_eq_left ⟨hh, ha⟩
            have e2 : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) ((lstep x j v).ag j) =
                (if (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d)) then
                  lcost K ((lstep x j v).ag j) else K.tenure) := by
              unfold lcostAhead
              rw [ite_eq_left ⟨hph', by rw [hq']; exact ha.1, by rw [htk']; exact ha.2⟩, htk']
            rw [e1, e2]
            by_cases ho : (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))
            · rw [ite_eq_left ho, ite_eq_left ho]
              have := lcost_step (K := K) hn hr j v hnr (q := lq (x.p.cpu d)) ⟨hh, ha.1, ho⟩
              exact ⟨by omega, fun _ => by omega⟩
            · rw [ite_eq_right ho, ite_eq_right ho]
              exact ⟨Nat.le_refl _, fun h => absurd h.2.2 ho⟩
          · have e1 : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) (x.ag j) = 0 := by
              unfold lcostAhead; exact ite_eq_right (fun h => ha h.2)
            have e2 : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
                (ltk (x.p.cpu d)) ((lstep x j v).ag j) = 0 := by
              unfold lcostAhead
              exact ite_eq_right (fun h => ha ⟨by rw [← hq']; exact h.2.1, by
                rw [← htk']; exact h.2.2⟩)
            rw [e1, e2]
            exact ⟨Nat.le_refl _, fun h => absurd ⟨h.2.1, by
              have := h.2.2; have := hb.1; omega⟩ ha⟩
        · -- outside every phase: a ticket taken now is behind `d`'s
          have h0 : lph (x.ag j).pc = 0 := Decidable.not_not.1 hh
          refine ⟨?_, fun h => absurd h.1 hh⟩
          have hz : lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
              (ltk (x.p.cpu d)) ((lstep x j v).ag j) = 0 := by
            unfold lcostAhead
            refine ite_eq_right (fun h => ?_)
            have := lender_enter (x := x) j v hl h0 h.1
            rw [h.2.1] at this
            have := h.2.2; have := hb.2; omega
          rw [hz]; exact Nat.zero_le _
      have hle : ∀ j', lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
          (ltk (x.p.cpu d)) ((lstep x j v).ag j') ≤
          lcostAhead K (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
            (ltk (x.p.cpu d)) (x.ag j') := fun j' => by
        by_cases hj' : j' = j
        · subst hj'; exact hterm.1
        · rw [hothers j' hj']; exact Nat.le_refl _
      have L1 := cpuSum_mono hle
      have L2 := fun h => cpuSum_drop hle j _ (hterm.2 h)
      simp only [jlockPart, ht, ite_true, jwait, hown, W, hs, ite_false]
      exact ⟨by omega, fun _ _ h => by have := L2 h; omega⟩

/-- No instruction on the lender's path writes a wake link. -/
theorem lwnextChecked :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => i.keepsW "wnext") = true := by
  decide +kernel

theorem lstep_wnext (hr : JReach x) (j : Fin m) (v : Nat) (t : Nat) :
    (lstep x j v).p.g "wnext" t = x.p.g "wnext" t := by
  have hp := lpath_pc (lpath_reach hr j)
  obtain ⟨i, hi, chk⟩ := allPcs_get lwnextChecked hp.2 (by simp [hp.1])
  exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
    (fun ins h => by
      have h' : RunQueue3.prog[(x.ag j).pc]? = some ins := h
      rw [hi] at h'; cases h'; exact chk) t

/-- **No step of a lender raises a CPU's measure, and a step of the
lender holding the ticket being served at the lock the CPU waits at
lowers it by the step and its charge.** -/
theorem jmu_lender (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d : Fin n) (j : Fin m) (v : Nat) (hne : (x.ag j).pc ≠ LRET) :
    jmu K (lstep x j v) d ≤ jmu K x d ∧
    (JAw d x (.inr j) → jmu K (lstep x j v) d + 1 + lcharge K (x.ag j) ≤ jmu K x d) := by
  have hc : (lstep x j v).p.cpu d = x.p.cpu d := rfl
  have hpn : pn (lstep x j v).p.g (x.p.cpu d) = pn x.p.g (x.p.cpu d) := by
    unfold pn; rw [lstep_wnext hr j v]
  have h1 := jlock_lender hK hL hn hr d j v hne
  unfold jmu
  rw [hc, hpn]
  exact ⟨by omega, fun ha => by have := h1.2 ha.1 ha.2.1 ha.2.2; omega⟩

/-- A lender's next call changes no CPU's measure. -/
theorem jmu_lcall (d : Fin n) (j : Fin m) (hp : (x.ag j).pc = LRET) :
    jmu K (lcall x j) d = jmu K x d := by
  have hz : ∀ (c : Cpu) (q tk o : Nat), lph c.pc = 0 → lcostAhead K o q tk c = 0 := fun c q tk o h => by
    unfold lcostAhead; exact ite_eq_right (fun h' => h'.1 h)
  have e : ∀ c : Cpu, lsum K (lcall x j) c = lsum K x c := fun c => by
    unfold lsum
    refine cpuSum_congr (fun j' => ?_)
    by_cases hj : j' = j
    · subst hj
      show lcostAhead K _ _ _ (upd x.ag j' { x.ag j' with pc := 3 } j') = _
      rw [upd_same, hz _ _ _ _ (by show lph 3 = 0; decide),
        hz _ _ _ _ (by rw [hp]; show lph LRET = 0; decide)]
    · show lcostAhead K _ _ _ (upd x.ag j { x.ag j with pc := 3 } j') = _
      rw [upd_ne _ _ _ _ hj]
  unfold jmu
  rw [jlockPart_eq, jlockPart_eq, e]
  rfl

end lender

/-! ## The CPU's own step -/

section own
variable {x : Joint n m}

theorem sum_map_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ B) → (L.map f).sum ≤ L.length * B
  | [], _ => by simp
  | a :: L, h => by
    have h1 := sum_map_le f B L (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cpuSum_le_mul {N : Nat} {cpu : Fin N → Cpu} {h : Cpu → Nat} {B : Nat}
    (hb : ∀ c, h (cpu c) ≤ B) : cpuSum cpu h ≤ N * B := by
  have := sum_map_le (fun c => h (cpu c)) B (List.finRange N) (fun c _ => hb c)
  rw [List.length_finRange] at this
  unfold cpuSum; simpa using this

/-- **At most every other party is ahead**: the CPUs other than `d`
and the lenders, each at most a whole tenure. -/
theorem jwait_le (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d : Fin n) :
    jwait K x (x.p.cpu d) ≤ WAIT K (n + m) := by
  have h1 := wait_le_of hK (pfacts hr) d
  have h2 : lsum K x (x.p.cpu d) ≤ m * K.tenure := by
    unfold lsum
    refine cpuSum_le_mul (fun j => ?_)
    unfold lcostAhead
    split
    · rename_i ha
      split
      · rename_i e
        exact lcost_le hL (lender_work hn hr j 0 ⟨ha.1, ha.2.1, e⟩).2.1
      · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hd := d.isLt
  unfold jwait
  unfold WAIT at h1 ⊢
  unfold lsum at h2
  have e : (n + m - 1) * K.tenure = (n - 1) * K.tenure + m * K.tenure := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [e]; omega

theorem emb_cpu (k : Fin n) : (emb x).cpu (Fin.castAdd m k) = x.p.cpu k := by simp [emb]

theorem emb_step_cpu (k : Fin n) (v : Nat) :
    (step prog (emb x) (Fin.castAdd m k) v).cpu (Fin.castAdd m k) = (step prog x.p k v).cpu k := by
  rw [emb_step]; simp [emb]

theorem emb_step_g (k : Fin n) (v : Nat) :
    (step prog (emb x) (Fin.castAdd m k) v).g = (step prog x.p k v).g := by
  rw [emb_step]; rfl

theorem fake_pc (c : Cpu) : (fake c).pc = 47 ∨ (fake c).pc = 43 ∨ (fake c).pc = 42 ∨
    (fake c).pc = 0 := by
  unfold fake; (repeat' split) <;> simp

/-- The wake links of the stand-in system: its lenders stand at pcs
no wake fact speaks of. -/
theorem emb_link (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) : LinkFacts (emb x) := by
  have L := jlink hn hr
  have cpuL : ∀ i : Fin (n + m), (∃ k, i = Fin.castAdd m k) ∨
      (∃ j, i = Fin.natAdd n j ∧ ((emb x).cpu i).pc ≤ 47) := fun i => by
    refine Fin.addCases (fun k => Or.inl ⟨k, rfl⟩) (fun j => Or.inr ⟨j, rfl, ?_⟩) i
    simp only [emb, Fin.addCases_right]
    rcases fake_pc (x.ag j) with h | h | h | h <;> omega
  refine ⟨fun d k h1 h2 hk => ?_, fun k hk => ?_, fun d hd => ?_, fun d h1 h2 hm => ?_,
    fun k v hk => ?_⟩
  · rcases cpuL d with ⟨d', rfl⟩ | ⟨_, _, hle⟩
    · rcases cpuL k with ⟨k', rfl⟩ | ⟨_, _, hle⟩
      · simp only [emb_cpu] at h1 h2 hk ⊢; exact L.fresh d' k' h1 h2 hk
      · omega
    · omega
  · rcases cpuL k with ⟨k', rfl⟩ | ⟨_, _, hle⟩
    · simp only [emb_cpu] at hk ⊢; exact L.wp k' hk
    · omega
  · rcases cpuL d with ⟨d', rfl⟩ | ⟨_, _, hle⟩
    · simp only [emb_cpu] at hd ⊢; exact L.wn d' hd
    · omega
  · rcases cpuL d with ⟨d', rfl⟩ | ⟨_, _, hle⟩
    · simp only [emb_cpu] at h1 h2 hm ⊢
      obtain ⟨k, hk⟩ := L.linker d' h1 h2 hm
      exact ⟨Fin.castAdd m k, by rw [emb_cpu]; exact hk⟩
    · omega
  · rcases cpuL k with ⟨k', rfl⟩ | ⟨_, _, hle⟩
    · rw [emb_step_cpu]; rw [emb_cpu] at hk; exact L.land k' v hk
    · omega

private def tenureB (p : Nat) : Bool :=
  (decide (102 ≤ p) && decide (p ≤ 133)) || (decide (170 ≤ p) && decide (p ≤ 197)) ||
  (decide (254 ≤ p) && decide (p ≤ 285))

private def tenureKeeps (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (decide (102 ≤ p) && decide (p ≤ 133) && decide (102 ≤ q) && decide (q ≤ 134)) ||
    (decide (170 ≤ p) && decide (p ≤ 197) && decide (170 ≤ q) && decide (q ≤ 198)) ||
    (decide (254 ≤ p) && decide (p ≤ 285) && decide (254 ≤ q) && decide (q ≤ 286)))

private theorem tenure_tbl : allPcs prog 299 (fun p => !tenureB p) tenureKeeps = true := by
  decide +kernel

/-- **No step of `d` raises its measure, and every step it takes while
it waits on no other party lowers it by the step and its charge**:
scheduler/whole4_live.lean's `mu_own`, of the joined measure. -/
theorem jmu_own (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d : Fin n) (v : Nat)
    (hloc : LocalInv (x.p.cpu d)) (hP : inSched (x.p.cpu d).pc)
    (hP' : inSched ((step prog x.p d v).cpu d).pc) :
    LocalInv ((step prog x.p d v).cpu d) ∧
    jmu K { x with p := step prog x.p d v } d ≤ jmu K x d ∧
    (Aw d x.p d → jmu K { x with p := step prog x.p d v } d + 1 + charge K (x.p.cpu d) ≤
      jmu K x d) := by
  have hr' : JReach ({ x with p := step prog x.p d v } : Joint n m) := hr.step (.prog d v)
  have F := pfacts hr
  have F' := pfacts hr'
  have hPs := hP
  unfold inSched at hP
  have d' := Fin.castAdd m d
  have hc0 : ∀ y : Joint n m, jmu K y d =
      rest K (n + m) (y.p.cpu d) + pn y.p.g (y.p.cpu d) + jlockPart K y (y.p.cpu d) :=
    fun _ => rfl
  rw [hc0, hc0]
  show LocalInv ((step prog x.p d v).cpu d) ∧
    rest K (n + m) ((step prog x.p d v).cpu d) + pn (step prog x.p d v).g ((step prog x.p d v).cpu d) +
      jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤ _ ∧
    (Aw d x.p d → rest K (n + m) ((step prog x.p d v).cpu d) +
      pn (step prog x.p d v).g ((step prog x.p d v).cpu d) +
      jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) + 1 +
        charge K (x.p.cpu d) ≤ _)
  by_cases ht : inTenure (x.p.cpu d).pc
  · -- at a lock
    have hd := holds_self ht
    obtain ⟨hrs, hp0, hp1, hl'⟩ := rest_same (K := K) (s := emb x) (Fin.castAdd m d) v
      (by rw [emb_cpu]; exact hloc) (by rw [emb_cpu]; exact hPs) (by rw [emb_cpu]; exact ht)
    simp only [emb_step_cpu, emb_cpu] at hrs hl'
    simp only [emb_cpu] at hp0
    simp only [emb_step_cpu, emb_step_g] at hp1
    have hp0' : pn x.p.g (x.p.cpu d) = 0 := hp0
    have hother : ∀ j, j ≠ d → (step prog x.p d v).cpu j = x.p.cpu j :=
      fun j hj => step_cpu_other prog x.p d j v hj
    by_cases hs : x.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d)
    · -- served
      have hsv : HoldsTicket (x.p.cpu d) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) := by
        rw [hs]; exact hd
      by_cases hrel : (x.p.cpu d).pc = 73 ∨ (x.p.cpu d).pc = 133 ∨ (x.p.cpu d).pc = 197 ∨
          (x.p.cpu d).pc = 285
      · have ht' : ¬ inTenure ((step prog x.p d v).cpu d).pc := by
          rcases hrel with hp | hp | hp | hp
          all_goals
            step_simp hp prog_eq with [progL]
            simp [inTenure, upd_same]
        have hsk : inSec (x.p.cpu d).pc := by unfold inSec; omega
        have hpos := (F.work v hsv).1
        have hch : charge K (x.p.cpu d) = K.drop := by
          unfold charge
          rw [ite_eq_right (by omega), ite_eq_left hrel]
        have z : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) = 0 := by
          simp [jlockPart, ht']
        rw [hrs, hp0', hp1, z, hch]
        simp only [jlockPart, ht, hs, ite_true, ownerCost, hsk, ite_false]
        exact ⟨hl', by omega, fun _ => by omega⟩
      · have hnr : (x.p.cpu d).pc ≠ 73 ∧ (x.p.cpu d).pc ≠ 133 ∧ (x.p.cpu d).pc ≠ 197 ∧
            (x.p.cpu d).pc ≠ 285 := by omega
        obtain ⟨hsv', hdec⟩ := served_step_of (K := K) F d v hsv hnr
        obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hsv'
        have hlp' : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
            ownerCost K ((step prog x.p d v).cpu d) := by
          simp only [jlockPart, ht', ite_true, hq', htk']
        rw [hrs, hp0', hp1, hlp']
        simp only [jlockPart, ht, hs, ite_true]
        exact ⟨hl', by omega, fun _ => by omega⟩
    · -- behind others: its own steps go round the poll
      have hb := held_bounds_of F.safe hd
      have hnsd : ¬ inSec (x.p.cpu d).pc := fun h => hs (section_served_of F.safe d h).symm
      have hnr : (x.p.cpu d).pc ≠ 73 ∧ (x.p.cpu d).pc ≠ 133 ∧ (x.p.cpu d).pc ≠ 197 ∧
          (x.p.cpu d).pc ≠ 285 := by unfold inSec at hnsd; omega
      have hown := owner_keep (s := x.p) d v (lq (x.p.cpu d)) hnr
      have hd' := keep_issued d d v _ _ F.safe hd (by rw [hown]; exact hb.1)
      obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hd'
      have hns' : ¬ inSec ((step prog x.p d v).cpu d).pc := fun h => by
        have := section_served_of F'.safe d h
        rw [hq', htk', hown] at this
        exact hs this.symm
      have hsecm : SECM ((step prog x.p d v).cpu d) = SECM (x.p.cpu d) := by
        unfold SECM
        unfold inTenure at ht ht'
        unfold inSec at hnsd hns'
        have hlt : (x.p.cpu d).pc < 299 := by omega
        have hbt : tenureB (x.p.cpu d).pc = true := by simp [tenureB]; omega
        obtain ⟨i, hi, chk⟩ := allPcs_get tenure_tbl hlt (by simp [hbt])
        simp only [tenureKeeps, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at chk
        have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1)
        by_cases hpk : 170 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 197
        · rw [ite_eq_left hpk, ite_eq_left (by omega)]
        · rw [ite_eq_right hpk, ite_eq_right (by omega)]
      have hw : wait K (step prog x.p d v) ((step prog x.p d v).cpu d) = wait K x.p (x.p.cpu d) := by
        unfold wait
        rw [hq', htk', hown]
        refine cpuSum_congr (fun j => ?_)
        by_cases hj : j = d
        · subst hj
          unfold costAhead
          rw [ite_eq_right (fun h => by rw [htk'] at h; omega), ite_eq_right (fun h => by omega)]
        · rw [hother j hj]
      have hls : lsum K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
          lsum K x (x.p.cpu d) := by
        unfold lsum
        show cpuSum x.ag (lcostAhead K ((step prog x.p d v).g "lk_owner"
          (lq ((step prog x.p d v).cpu d))) (lq ((step prog x.p d v).cpu d))
          (ltk ((step prog x.p d v).cpu d))) = _
        rw [hq', htk', hown]
      have hlp : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
          jlockPart K x (x.p.cpu d) := by
        rw [jlockPart_eq, jlockPart_eq, hls]
        simp only [lockPartE, ht, ht', ite_true, hq', htk', hown, hs, ite_false, hsecm]
        show _ = SECM (x.p.cpu d) + 6 + K.record + K.drop + wait K x.p (x.p.cpu d) + _
        rw [← hw]
      rw [hrs, hp0', hp1, hlp]
      refine ⟨hl', by omega, fun ha => ?_⟩
      exfalso
      unfold Aw at ha
      rw [ite_eq_left ⟨ht, hs⟩] at ha
      exact hs ((holds_tenure.1 ha).2.2).symm
  · -- outside a tenure
    have z : jlockPart K x (x.p.cpu d) = 0 := by simp [jlockPart, ht]
    by_cases htake : (x.p.cpu d).pc = 101 ∨ (x.p.cpu d).pc = 169 ∨ (x.p.cpu d).pc = 253
    · obtain ⟨hl', ht', hns', hp0, hp1, hch, hlt⟩ := own_take (K := K) (s := emb x)
        (Fin.castAdd m d) v (by rw [emb_cpu]; exact hloc) (by rw [emb_cpu]; exact htake)
      simp only [emb_step_cpu] at hl' ht' hns' hlt
      simp only [emb_step_cpu, emb_step_g] at hp1
      simp only [emb_cpu] at hp0 hch hlt
      have hp0' : pn x.p.g (x.p.cpu d) = 0 := hp0
      have hw := jwait_le (K := K) hK hL hn hr' d
      have hlp : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤
          SECM ((step prog x.p d v).cpu d) + 6 + K.record + K.drop + WAIT K (n + m) := by
        unfold jlockPart
        rw [ite_eq_left ht']
        split
        · have := ownerRank_poll_le ht' hns'
          unfold ownerCost
          rw [ite_eq_right hns']
          omega
        · have hw' : jwait K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤
              WAIT K (n + m) := hw
          omega
      rw [hp0', hp1, z, hch]
      exact ⟨hl', by omega, fun _ => by omega⟩
    · have hN : NStep K (emb x) (Fin.castAdd m d) v := by
        have hloc' : LocalInv ((emb x).cpu (Fin.castAdd m d)) := by rw [emb_cpu]; exact hloc
        have hpc := emb_cpu (x := x) d
        unfold inTenure at ht
        by_cases a1 : (x.p.cpu d).pc ≤ 100
        · exact own_N1 (emb_link hn hr) _ v hloc' (by rw [hpc]; omega)
        · by_cases a2 : (x.p.cpu d).pc ≤ 168
          · exact own_N2 _ v hloc' (by rw [hpc]; exact (jpriority hr).limit_base d)
              (by rw [hpc]; omega)
          · by_cases a3 : (x.p.cpu d).pc ≤ 230
            · exact own_N3 _ v hloc' (by rw [hpc]; omega)
            · by_cases a4 : (x.p.cpu d).pc = 231
              · exact own_231 (emb_link hn hr) _ v (by rw [hpc]; exact a4)
              · by_cases a5 : (x.p.cpu d).pc ≤ 252
                · exact own_N4 hK _ v hloc' (by rw [hpc]; omega)
                · exact own_N5 _ v hloc' (by rw [hpc]; omega)
      unfold NStep at hN
      simp only [emb_step_cpu, emb_step_g, emb_cpu] at hN
      obtain ⟨hl', ht', hcase⟩ := hN hP'
      have z' : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) = 0 := by
        simp [jlockPart, ht']
      have hg : (emb x).g = x.p.g := rfl
      rw [hg] at hcase
      rw [z, z']
      refine ⟨hl', ?_, fun ha => ?_⟩
      · rcases hcase with h | ⟨h, -⟩ <;> omega
      · rcases hcase with h | ⟨-, hr2, hm⟩
        · omega
        · exfalso
          unfold Aw at ha
          rw [ite_eq_right (fun h => ht h.1), ite_eq_left ⟨hr2, hm⟩] at ha
          have := ha.2; omega

end own

/-! ## J2: an enqueue outside a pass -/

section work
variable {x : Joint n m}

theorem jlockPart_out {y : Joint n m} {c : Cpu} (h : ¬ inTenure c.pc) : jlockPart K y c = 0 := by
  simp [jlockPart, h]

private def jworkKeeps (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (42 ≤ q) && decide (q ≤ 74))

private theorem jwork_tbl : allPcs prog 299
    (fun p => !(decide (42 ≤ p) && decide (p ≤ 73))) jworkKeeps = true := by decide +kernel

theorem jmuW_own (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (d : Fin n) (v : Nat)
    (hP : inWork (x.p.cpu d).pc) :
    (inWork ((step prog x.p d v).cpu d).pc →
      jmuW K { x with p := step prog x.p d v } d ≤ jmuW K x d ∧
      (AwW d x.p d → jmuW K { x with p := step prog x.p d v } d + 1 + charge K (x.p.cpu d) ≤ jmuW K x d)) ∧
    (¬ inWork ((step prog x.p d v).cpu d).pc → 1 + charge K (x.p.cpu d) ≤ jmuW K x d) := by
  unfold inWork at hP
  have hr' : JReach ({ x with p := step prog x.p d v } : Joint n m) := hr.step (.prog d v)
  have F := pfacts hr
  have F' := pfacts hr'
  have hLK : 40 ≤ LKE K (n + m) := by unfold LKE; omega
  by_cases ht : inTenure (x.p.cpu d).pc
  · have hd := holds_self ht
    have hlo : 42 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 73 := by unfold inTenure at ht; omega
    obtain ⟨i, hi, chk⟩ := allPcs_get jwork_tbl (show (x.p.cpu d).pc < 299 by omega) (by
      simp; omega)
    simp only [jworkKeeps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    have hin' : inWork ((step prog x.p d v).cpu d).pc := by unfold inWork; omega
    have hr1 : restW K (n + m) (x.p.cpu d) = 1 := by
      unfold restW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hr2 : restW K (n + m) ((step prog x.p d v).cpu d) = 1 := by
      unfold restW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨fun _ => ?_, fun h => absurd hin' h⟩
    have hother : ∀ j, j ≠ d → (step prog x.p d v).cpu j = x.p.cpu j :=
      fun j hj => step_cpu_other prog x.p d j v hj
    by_cases hs : x.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d)
    · have hsv : HoldsTicket (x.p.cpu d) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) := by
        rw [hs]; exact hd
      by_cases hrel : (x.p.cpu d).pc = 73
      · have ht' : ¬ inTenure ((step prog x.p d v).cpu d).pc := by
          step_simp hrel prog_eq with [progL]
          simp [inTenure, upd_same]
        have hsk : inSec (x.p.cpu d).pc := by unfold inSec; omega
        have hpos := (F.work v hsv).1
        have hch : charge K (x.p.cpu d) = K.drop := by
          unfold charge
          rw [ite_eq_right (by omega), ite_eq_left (Or.inl hrel)]
        unfold jmuW; try dsimp only
        rw [hr1, hr2, jlockPart_out ht', hch]
        simp only [jlockPart, ht, hs, ite_true, ownerCost, hsk, ite_false]
        exact ⟨by omega, fun _ => by omega⟩
      · have hnr : (x.p.cpu d).pc ≠ 73 ∧ (x.p.cpu d).pc ≠ 133 ∧ (x.p.cpu d).pc ≠ 197 ∧
            (x.p.cpu d).pc ≠ 285 := by omega
        obtain ⟨hsv', hdec⟩ := served_step_of (K := K) F d v hsv hnr
        obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hsv'
        have hlp' : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
            ownerCost K ((step prog x.p d v).cpu d) := by
          simp only [jlockPart, ht', ite_true, hq', htk']
        unfold jmuW; try dsimp only
        rw [hr1, hr2, hlp']
        simp only [jlockPart, ht, hs, ite_true]
        exact ⟨by omega, fun _ => by omega⟩
    · have hb := held_bounds_of F.safe hd
      have hnsd : ¬ inSec (x.p.cpu d).pc := fun h => hs (section_served_of F.safe d h).symm
      have hnr : (x.p.cpu d).pc ≠ 73 ∧ (x.p.cpu d).pc ≠ 133 ∧ (x.p.cpu d).pc ≠ 197 ∧
          (x.p.cpu d).pc ≠ 285 := by unfold inSec at hnsd; omega
      have hown := owner_keep (s := x.p) d v (lq (x.p.cpu d)) hnr
      have hd' := keep_issued d d v _ _ F.safe hd (by rw [hown]; exact hb.1)
      obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hd'
      have hsecm : SECM ((step prog x.p d v).cpu d) = SECM (x.p.cpu d) := by
        unfold SECM; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hw : wait K (step prog x.p d v) ((step prog x.p d v).cpu d) = wait K x.p (x.p.cpu d) := by
        unfold wait
        rw [hq', htk', hown]
        refine cpuSum_congr (fun j => ?_)
        by_cases hj : j = d
        · subst hj
          unfold costAhead
          rw [ite_eq_right (fun h => by rw [htk'] at h; omega), ite_eq_right (fun h => by omega)]
        · rw [hother j hj]
      have hlp : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
          jlockPart K x (x.p.cpu d) := by
        have hls : lsum K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
            lsum K x (x.p.cpu d) := by
          unfold lsum
          show cpuSum x.ag (lcostAhead K ((step prog x.p d v).g "lk_owner"
            (lq ((step prog x.p d v).cpu d))) (lq ((step prog x.p d v).cpu d))
            (ltk ((step prog x.p d v).cpu d))) = _
          rw [hq', htk', hown]
        rw [jlockPart_eq, jlockPart_eq, hls]
        simp only [lockPartE, ht, ht', ite_true, hq', htk', hown, hs, ite_false, hsecm]
        show _ = SECM (x.p.cpu d) + 6 + K.record + K.drop + wait K x.p (x.p.cpu d) + _
        rw [← hw]
      unfold jmuW; try dsimp only
      rw [hr1, hr2, hlp]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      exfalso
      unfold AwW at ha
      rw [ite_eq_left ⟨ht, hs⟩] at ha
      exact hs ((holds_tenure.1 ha).2.2).symm
  · have hnt := ht
    unfold inTenure at hnt
    have hlp0 : jlockPart K x (x.p.cpu d) = 0 := jlockPart_out ht
    pc_cases (x.p.cpu d).pc : 34 .. 75 with hp
    all_goals first | omega | skip
    all_goals
      first
      | (guard_hyp hp : (x.p.cpu d).pc = 41
         -- the ticket's fetch
         have ht' : inTenure ((step prog x.p d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]; simp [inTenure, upd_same]
         have hns' : ¬ inSec ((step prog x.p d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]; simp [inSec, upd_same]
         have hpc' : ((step prog x.p d v).cpu d).pc = 42 := by
           step_simp hp prog_eq with [progL]; simp [upd_same]
         have hw : jwait K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤
             WAIT K (n + m) := jwait_le (K := K) hK hL hn hr' d
         have hsm : SECM ((step prog x.p d v).cpu d) = 34 := by
           unfold SECM; rw [ite_eq_right (by omega)]; rfl
         have hlp : jlockPart K { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤ LKE K (n + m) := by
           unfold jlockPart
           rw [ite_eq_left ht']
           split
           · have := ownerRank_poll_le ht' hns'
             unfold ownerCost
             rw [ite_eq_right hns']
             unfold LKE; omega
           · unfold LKE; omega
         have hch : charge K (x.p.cpu d) = 0 := by simp [charge, hp]
         have h1 : restW K (n + m) (x.p.cpu d) = 2 + LKE K (n + m) := by simp [restW, hp]
         have h2 : restW K (n + m) ((step prog x.p d v).cpu d) = 1 := by simp [restW, hpc']
         unfold jmuW; try dsimp only
         rw [hlp0, hch, h1, h2]
         exact ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ => by omega⟩)
      | (guard_hyp hp : (x.p.cpu d).pc = 74
         have hch : charge K (x.p.cpu d) = 0 := by simp [charge, hp]
         have h1 : restW K (n + m) (x.p.cpu d) = 1 := by simp [restW, hp]
         refine ⟨fun h => ?_, fun _ => by unfold jmuW; omega⟩
         exfalso; revert h
         step_simp hp prog_eq with [progL]
         simp [inWork, upd_same])
      | (-- a step of the enqueue before its ticket
         have ht' : ¬ inTenure ((step prog x.p d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]
           simp only [upd_same]
           (try split) <;> simp [inTenure]
         have hdec : restW K (n + m) ((step prog x.p d v).cpu d) + 1 + charge K (x.p.cpu d) ≤
             restW K (n + m) (x.p.cpu d) := by
           step_simp hp prog_eq with [progL]
           simp only [upd_same]
           (try split) <;> simp [restW, charge, hp] <;> omega
         unfold jmuW; try dsimp only
         rw [hlp0, jlockPart_out ht']
         exact ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ => by omega⟩)


end work

/-! ## The count -/

theorem jact_reach {x : Joint n m} (hr : JReach x) (a : Fin n ⊕ Fin m) (v : Nat) :
    JReach (jact x a v) := by
  cases a with
  | inl k => exact hr.step (.prog k v)
  | inr j =>
    show JReach (if (x.ag j).pc = LRET then lcall x j else lstep x j v)
    by_cases h : (x.ag j).pc = LRET
    · rw [ite_eq_left h]; exact hr.step (.call j h)
    · rw [ite_eq_right h]; exact hr.step (.lender j v h)

theorem JCharged.zero_of_done {P : Joint n m → Prop} {A : Joint n m → Fin n ⊕ Fin m → Prop}
    {x : Joint n m} {σ : List ((Fin n ⊕ Fin m) × Nat)} {c : Nat}
    (h : JCharged K P A x σ c) (hP : ¬ P x) : c = 0 := by
  cases h with
  | nil => rfl
  | hit h1 _ _ => exact absurd h1 hP
  | miss h1 _ _ => exact absurd h1 hP

/-- A weighted ranking bounds the weighted count, of the joined
system: `Charged.bound` with lenders among the actors. -/
theorem JCharged.bound {P : Joint n m → Prop} {A : Joint n m → Fin n ⊕ Fin m → Prop}
    {I : Joint n m → Prop} {M : Joint n m → Nat}
    (hstep : ∀ (x : Joint n m) (a : Fin n ⊕ Fin m) (v : Nat), JReach x → I x → P x →
      (P (jact x a v) → I (jact x a v) ∧ M (jact x a v) ≤ M x ∧
        (A x a → M (jact x a v) + 1 + jcharge K x a ≤ M x)) ∧
      (¬ P (jact x a v) → A x a → 1 + jcharge K x a ≤ M x))
    {x : Joint n m} {σ : List ((Fin n ⊕ Fin m) × Nat)} {c : Nat} (hr : JReach x) (hI : I x)
    (ha : JCharged K P A x σ c) : c ≤ M x := by
  induction ha with
  | nil => exact Nat.zero_le _
  | @hit x a v σ c hP hA hrest ih =>
    obtain ⟨h1, h2⟩ := hstep x a v hr hI hP
    by_cases hP' : P (jact x a v)
    · obtain ⟨hI', -, hlt⟩ := h1 hP'
      have := ih (jact_reach hr a v) hI'
      have := hlt hA
      omega
    · have h0 := hrest.zero_of_done hP'
      have := h2 hP' hA
      omega
  | @miss x a v σ c hP hA hrest ih =>
    obtain ⟨h1, -⟩ := hstep x a v hr hI hP
    by_cases hP' : P (jact x a v)
    · obtain ⟨hI', hle, -⟩ := h1 hP'
      have := ih (jact_reach hr a v) hI'
      omega
    · have h0 := hrest.zero_of_done hP'
      omega

/-! ## J1 -/

theorem jmu_entry {x : Joint n m} (d : Fin n) (hp : (x.p.cpu d).pc = 83) :
    jmu K x d = SCHED_MAX_OF K (n + m) := by
  have h1 : pn x.p.g (x.p.cpu d) = 0 := pn_out (by omega)
  have h2 : jlockPart K x (x.p.cpu d) = 0 := by
    simp [jlockPart, inTenure, hp]
  unfold jmu
  rw [h1, h2]
  simp [rest, hp, SCHED_MAX_OF]

/-- From any state of a pass with the locals as the pass leaves them,
the awaited steps of CPUs and lenders and their charges are within
the joined measure. -/
theorem jcharged_le_jmu (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core)
    (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    {σ : List ((Fin n ⊕ Fin m) × Nat)} {c : Nat} (hr : JReach x) (hloc : LocalInv (x.p.cpu d))
    (ha : JCharged K (fun y => inSched (y.p.cpu d).pc) (JAw d) x σ c) : c ≤ jmu K x d := by
  refine JCharged.bound (I := fun y => LocalInv (y.p.cpu d)) (M := fun y => jmu K y d) ?_ hr hloc ha
  intro x a v hr hloc hP
  cases a with
  | inl k =>
    refine ⟨fun hP' => ?_, fun hP' hA => ?_⟩
    · by_cases hk : k = d
      · subst hk; exact jmu_own hK hL hn hr k v hloc hP hP'
      · refine ⟨?_, (jmu_cpu hK hL hn hr d k hk v).1, (jmu_cpu hK hL hn hr d k hk v).2⟩
        show LocalInv ((step prog x.p k v).cpu d)
        rw [step_cpu_other prog x.p k d v (Ne.symm hk)]; exact hloc
    · obtain ⟨hk, hp⟩ := exit_at (jlink hn hr) d k v hP hP'
      subst hk
      have hch : charge K (x.p.cpu k) = 0 := by
        unfold charge
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrest1 : rest K (n + m) (x.p.cpu k) = 1 := by simp [rest, hp]
      show 1 + charge K (x.p.cpu k) ≤ jmu K x k
      unfold jmu
      omega
  | inr j =>
    have hc : (jact x (.inr j) v).p.cpu d = x.p.cpu d := by
      show (if (x.ag j).pc = LRET then lcall x j else lstep x j v).p.cpu d = _
      split <;> rfl
    have hstay : inSched ((jact x (.inr j) v).p.cpu d).pc := by rw [hc]; exact hP
    refine ⟨fun _ => ?_, fun hP' _ => absurd hstay hP'⟩
    have hloc' : LocalInv ((jact x (.inr j) v).p.cpu d) := by rw [hc]; exact hloc
    refine ⟨hloc', ?_⟩
    by_cases hp : (x.ag j).pc = LRET
    · have e : jact x (.inr j) v = lcall x j := by
        show (if (x.ag j).pc = LRET then lcall x j else lstep x j v) = _; rw [ite_eq_left hp]
      show jmu K (jact x (.inr j) v) d ≤ jmu K x d ∧ _
      rw [e, jmu_lcall d j hp]
      refine ⟨Nat.le_refl _, fun hA => ?_⟩
      exact absurd hA.2.2.1 (by rw [hp]; decide)
    · have e : jact x (.inr j) v = lstep x j v := by
        show (if (x.ag j).pc = LRET then lcall x j else lstep x j v) = _; rw [ite_eq_right hp]
      show jmu K (jact x (.inr j) v) d ≤ jmu K x d ∧
        (JAw d x (.inr j) → jmu K (jact x (.inr j) v) d + 1 + lcharge K (x.ag j) ≤ jmu K x d)
      rw [e]
      exact jmu_lender hK hL hn hr d j v hp

/-- **J1, THE PASS IS BOUNDED WITH LENDERS BESIDE THE LOOP**
(scheduler/whole4_jq.lean's `JointPassBounded`). -/
theorem joint_pass_bounded : JointPassBounded n m := by
  intro K hK hL hn d x hr hp σ c ha
  rw [← jmu_entry (K := K) d hp]
  exact jcharged_le_jmu hK hL hn d hr
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩ ha

/-- info: 'Scheduler.Whole4.joint_pass_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_pass_bounded

/-! ## J2 -/

/-- **J2, ONE ENQUEUE OUTSIDE A PASS IS BOUNDED WITH LENDERS BESIDE
THE LOOP** (scheduler/whole4_jq.lean's `JointWorkBounded`). -/
theorem joint_work_bounded : JointWorkBounded n m := by
  intro K hK hL hn d x hr hp σ c ha
  have hm : jmuW K x d = WORK_OF K (n + m) := by
    have h2 : jlockPart K x (x.p.cpu d) = 0 := jlockPart_out (by unfold inTenure; omega)
    unfold jmuW
    rw [h2]
    simp [restW, hp, WORK_OF]
  rw [← hm]
  refine JCharged.bound (I := fun _ => True) (M := fun y => jmuW K y d) ?_ hr trivial ha
  intro x a v hr _ hP
  cases a with
  | inl k =>
    by_cases hk : k = d
    · subst hk
      obtain ⟨h1, h2⟩ := jmuW_own hK hL hn hr k v hP
      exact ⟨fun hP' => ⟨trivial, h1 hP'⟩, fun hP' _ => h2 hP'⟩
    · have hc : (step prog x.p k v).cpu d = x.p.cpu d := step_cpu_other prog x.p k d v (Ne.symm hk)
      have h1 := jlock_cpu hK hL hn hr d k hk v
      refine ⟨fun _ => ⟨trivial, ?_, fun ha => ?_⟩, fun hP' _ => ?_⟩
      · show jmuW K { x with p := step prog x.p k v } d ≤ jmuW K x d
        unfold jmuW; dsimp only; rw [hc]; omega
      · show jmuW K { x with p := step prog x.p k v } d + 1 + charge K (x.p.cpu k) ≤ jmuW K x d
        have ha' : AwW d x.p k := ha
        unfold AwW at ha'
        split at ha'
        · rename_i c1
          have := h1.2 c1.1 c1.2 ha'
          unfold jmuW; dsimp only; rw [hc]; omega
        · exact absurd ha' hk
      · exact absurd hP (by
          have : ¬ inWork ((step prog x.p k v).cpu d).pc := hP'
          rwa [hc] at this)
  | inr j =>
    have hc : (jact x (.inr j) v).p.cpu d = x.p.cpu d := by
      show (if (x.ag j).pc = LRET then lcall x j else lstep x j v).p.cpu d = _
      split <;> rfl
    have hstay : inWork ((jact x (.inr j) v).p.cpu d).pc := by rw [hc]; exact hP
    refine ⟨fun _ => ⟨trivial, ?_⟩, fun hP' _ => absurd hstay hP'⟩
    by_cases hp : (x.ag j).pc = LRET
    · have e : jact x (.inr j) v = lcall x j := by
        show (if (x.ag j).pc = LRET then lcall x j else lstep x j v) = _; rw [ite_eq_left hp]
      have z : ∀ c : Cpu, lsum K (lcall x j) c = lsum K x c := fun c => by
        have := jmu_lcall (K := K) d j hp
        unfold lsum
        refine cpuSum_congr (fun j' => ?_)
        by_cases hj : j' = j
        · subst hj
          show lcostAhead K _ _ _ (upd x.ag j' { x.ag j' with pc := 3 } j') = _
          rw [upd_same]
          unfold lcostAhead
          rw [ite_eq_right (fun h => h.1 (by show lph 3 = 0; decide)),
            ite_eq_right (fun h => h.1 (by rw [hp]; show lph LRET = 0; decide))]
        · show lcostAhead K _ _ _ (upd x.ag j { x.ag j with pc := 3 } j') = _
          rw [upd_ne _ _ _ _ hj]
      show jmuW K (jact x (.inr j) v) d ≤ jmuW K x d ∧ _
      rw [e]
      have ej : jmuW K (lcall x j) d = jmuW K x d := by
        unfold jmuW; rw [jlockPart_eq, jlockPart_eq, z]; rfl
      rw [ej]
      exact ⟨Nat.le_refl _, fun hA => absurd hA.2.2.1 (by rw [hp]; decide)⟩
    · have e : jact x (.inr j) v = lstep x j v := by
        show (if (x.ag j).pc = LRET then lcall x j else lstep x j v) = _; rw [ite_eq_right hp]
      show jmuW K (jact x (.inr j) v) d ≤ jmuW K x d ∧
        (JAwW d x (.inr j) → jmuW K (jact x (.inr j) v) d + 1 + lcharge K (x.ag j) ≤ jmuW K x d)
      rw [e]
      have h1 := jlock_lender hK hL hn hr d j v hp
      have hcc : (lstep x j v).p.cpu d = x.p.cpu d := rfl
      unfold jmuW
      rw [hcc]
      exact ⟨by omega, fun ha => by have := h1.2 ha.1 ha.2.1 ha.2.2; omega⟩

/-- info: 'Scheduler.Whole4.joint_work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_work_bounded

end Scheduler.Whole4
