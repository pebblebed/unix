-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lk
import scheduler.whole4_w

/-!
# scheduler/whole4_lg.lean

THE WAKE LISTS' HALF joined to the run queues' relation (Linear
PEB-1171): which threads R's parameter holds, and the last three
of the loop's pcs as cases of "every step keeps R": 78, 91, 94.
With them every one of the 284 pcs has a case; THE THEOREM OVER
REACHABLE STATES THAT PUTS THE CASES TOGETHER IS NOT HERE, and no
statement of scheduler/whole4_lq.lean is concluded.

## The set

    WkOf x L τ   `τ` is on the wake words' witness `L`
                 (scheduler/whole4_w.lean: a CPU's list, a
                 remainder, a drainer's chain) and no drain is AT
                 it (`inDrain`: pcs 94 to 132 with `wc = τ`)

The witness holds a thread until its enqueue's RUNNABLE store; R
seats a drain's own thread from 94 (the worker's seat parked in the
drain's hand, then the CPU's seat in the enqueue). The difference
is exactly the thread a drain is at, so the set leaves it out.

A step of the loop changes the set at two pcs only: 78 adds the
thread pushed (`wk_78`), and 91, its test passed, removes the
thread the drain goes on to (in `R_b91`). At 132 the witness drops
the thread and the drain stops being at it, which cancel
(`wk_132`); everywhere else neither changes (`wk_other`,
`drain_step`). R reads the set at workers' ids only (`R_congr`).

## What the wake words' invariant needed

`fresh_of_R`: scheduler/whole4_w.lean's hypothesis `FreshW`, of a
reachable state related by R to a state with runqueue3's
invariant. A thread being pushed is in the pusher's hand, so the
set does not hold it (`offHand`); and no drain is at it, since a
drain's hand would be a second hand (`oneHand`) and a drain past
its enqueue's entry has its CPU's seat in runqueue3's enqueue for
the thread while the worker's seat is parked with it, two owners
(runqueue3's `ownU`).

## The three cases

    R_b78   the push's exchange. The thread leaves the pusher's
            hand; the set gains it; its worker's seat stays
            parked, now by R's `listed`.
    R_b91   the test of the link. PENDING: the drain waits and
            nothing changes. Written: the drain takes the thread it
            is at. It was in the set (on this drain's chain, and at
            no other drain: the chains are disjoint), so its
            worker's seat is parked and no CPU had it in hand.
            THIS ESTABLISHES A DRAIN'S HAND, from which
            scheduler/whole4_le.lean's `R_drain_enter` starts.
    R_b94   `et := wc`: the same hand.

Each concludes R with the set of the state after and the witness
after, the related state as it was.

## Two facts of the loop's locals

`wk_jreach`: a push's `t` is 5 to 12 through 76..79, and a drain's
`et` is its `wc` through 95..132. `worker_wc`: a drain's `wc` is a
worker's id from 90 to 94 (the typing, scheduler/whole4_lz.lean).

The drain's wait at 91..93 on a PENDING link is not shown to end
here; scheduler/whole4_w.lean's header says where that stands.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole Scheduler.Whole4W

variable {n m : Nat}

/-! ## The wake words' invariant under a write to other words -/

/-- `JW` reads the store at the wake words alone. -/
theorem JW_of_g {s : Sys n} {L : Lists n} (h : JW s L) (g' : Store)
    (hn : ∀ a, g' "wnext" a = s.g "wnext" a) (hh : ∀ d, g' "whead" d = s.g "whead" d) :
    JW ({ s with g := g' } : Sys n) L := by
  have hs : ∀ a b, WSucc ({ s with g := g' } : Sys n) a b ↔ WSucc s a b := fun a b => by
    simp only [WSucc, hn]
  refine ⟨fun d => ?_, fun c => ?_, h.nodH, h.nodD, h.HH, h.DD, h.HD, h.bnd,
    fun c => (h.cpu c).congr hn (Or.inl (hh _)), h.lnk1, h.lnkM, h.ctx⟩
  · show Chain _ (g' "whead" d) _
    rw [hh]; exact (h.chH d).congr_on (fun a _ b => (hs a b).symm)
  · exact (h.chD c).congr_on (fun a _ b => (hs a b).symm)

/-! ## Two facts of the loop's locals at the wake lists -/

def wT (p : Nat) : Bool := 76 ≤ p && p ≤ 79
def wE (p : Nat) : Bool := 95 ≤ p && p ≤ 132

/-- A push's thread is a worker's id; a drain's `et` is the thread
it is at. -/
structure WkCpu (c : Cpu) : Prop where
  tP : wT c.pc = true → 5 ≤ c.l "t" ∧ c.l "t" ≤ 12
  eW : wE c.pc = true → c.l "et" = c.l "wc"

private def wkChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (!wT q || (wT p && i.def? != some "t")) &&
    (!wE q || (wE p && i.def? != some "et" && i.def? != some "wc")))

private theorem wk_tbl :
    allPcs prog 284 (fun p => p == 28 || p == 33 || p == 94 || p == 216) wkChk = true := by
  decide +kernel

private theorem wk_self {s : Sys n} (k : Fin n) (h : WkCpu (s.cpu k)) (hs : SavedAt s)
    (ht : (s.cpu k).pc = 33 → 5 ≤ (s.cpu k).l "t" ∧ (s.cpu k).l "t" ≤ 12) (v : Nat) :
    WkCpu ((step prog s k v).cpu k) := by
  by_cases bound : (s.cpu k).pc < 284
  · by_cases h216 : (s.cpu k).pc = 216
    · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
        have := savedAt_step hs k v ((s.cpu k).l "next")
        simpa [step, hsw, Expr.eval] using this
      constructor <;> intro hr <;> rcases hpc with e | e <;> rw [e] at hr <;>
        simp [wT, wE, ENTRY] at hr
    by_cases h28 : (s.cpu k).pc = 28
    · have hc : (step prog s k v).cpu k = walkC (s.cpu k) 29 (s.cpu k).l := by
        simp [step, h28, entry_is.2, walkC]
      rw [hc]
      constructor <;> intro hr <;> simp [wT, wE, walkC] at hr
    by_cases h33 : (s.cpu k).pc = 33
    · have hi : prog[(s.cpu k).pc]? = some (.br (.eq (.var "kind") (.lit 0)) 76) := by
        rw [h33, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      have t33 := ht h33
      rw [hc]
      by_cases e : (s.cpu k).l "kind" = 0 <;> constructor <;> intro hr <;>
        simp [execInstr, Cond.eval, Expr.eval, wT, wE, e, h33] at hr ⊢ <;> exact t33
    by_cases h94 : (s.cpu k).pc = 94
    · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "wc")) := by
        rw [h94, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      rw [hc]
      constructor <;> intro hr <;>
        simp [execInstr, Expr.eval, wT, wE, h94, upd_apply] at hr ⊢
    obtain ⟨i, hi, chk⟩ := allPcs_get wk_tbl bound (by simp [h216, h28, h33, h94])
    simp only [wkChk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at chk
    obtain ⟨pl, hall⟩ := chk
    obtain ⟨c1, c2⟩ := hall _ (step_pc_succs (v := v) hi pl)
    have hl : ∀ y, i.def? ≠ some y →
        ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
      step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
    constructor
    · intro hr
      rcases c1 with f | ⟨f, d1⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1]; exact h.tP f
    · intro hr
      rcases c2 with f | ⟨⟨f, d1⟩, d2⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1, hl _ d2]; exact h.eW f
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact h

/-- **Of every state the joined system reaches.** -/
theorem wk_jreach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    ∀ k, WkCpu (x.p.cpu k) := by
  induction h with
  | init =>
    intro k
    constructor <;> intro hr <;> simp [jinit, init, wT, wE] at hr
  | @step x0 y0 hr hs ih =>
    obtain ⟨_, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v =>
      intro j
      by_cases hj : j = k
      · subst hj
        exact wk_self j (ih j) saved
          (fun e => ((more_jreach hn hr) j).t25 (by rw [e]; decide)) v
      · show WkCpu ((step prog x0.p k v).cpu j)
        rw [step_cpu_other prog x0.p k j v hj]; exact ih j
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- The worker whose thread a CPU is pushing. -/
theorem worker_push (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (k : Fin n)
    (hp : 76 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 79) :
    ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "t" := by
  have ht := (wk_jreach hn hr k).tP (by simp only [wT, Bool.and_eq_true, decide_eq_true_eq]; omega)
  exact ⟨⟨(x.p.cpu k).l "t" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
     by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩

/-- The worker whose thread a drain is at, from its link's load to
its enqueue. -/
theorem worker_wc (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (k : Fin n)
    (hp : 90 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 94) :
    ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "wc" := by
  have hv := (worker_typed hn hr).loop k "wc"
  have e : envW (x.p.cpu k).pc "wc" = .S := by
    rcases (by omega : (x.p.cpu k).pc = 90 ∨ (x.p.cpu k).pc = 91 ∨ (x.p.cpu k).pc = 92 ∨
      (x.p.cpu k).pc = 93 ∨ (x.p.cpu k).pc = 94) with q | q | q | q | q <;> rw [q] <;> rfl
  rw [e] at hv
  have hne := ((more_jreach hn hr) k).wcN (by
    simp only [rWcN, Bool.and_eq_true, decide_eq_true_eq]; omega)
  have ht : 5 ≤ (x.p.cpu k).l "wc" ∧ (x.p.cpu k).l "wc" ≤ 12 := by
    rcases hv with e' | e'
    · exact absurd e' hne
    · exact e'
  exact ⟨⟨(x.p.cpu k).l "wc" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
     by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩

/-! ## Which threads the wake lists hold -/

/-- A drain is at `τ`: from its link's test passed to its enqueue's
RUNNABLE store. -/
def inDrain (c : Cpu) (τ : Nat) : Prop := 94 ≤ c.pc ∧ c.pc ≤ 132 ∧ c.l "wc" = τ

/-- **The wake lists hold `τ`**: it is on the wake words' witness (a
CPU's list, a remainder, a drainer's chain) and is not the thread a
drain is at. R's parameter. -/
def WkOf (x : Joint n m) (L : Lists n) (τ : Nat) : Prop :=
  L.mem τ ∧ ∀ k, ¬ inDrain (x.p.cpu k) τ

/-- R reads its parameter at workers' ids only. -/
theorem R_congr {Wk Wk' : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (e : ∀ w, Wk' (workerOf w) ↔ Wk (workerOf w)) : R Wk' x S :=
  ⟨h.store, h.lend, h.loop, h.hands, fun w hW => h.listed w ((e w).1 hW),
   fun w hne => (h.idleT w hne).imp id (e w).2, h.oneHand,
   fun w hW => h.offHand w ((e w).1 hW)⟩

/-- **What the wake words' invariant needs of its callers, from R**:
a thread being pushed is a worker's id on no list. It is in the
pusher's hand, so the wake lists do not hold it (`offHand`); and no
drain is at it: a drain's own hand would be a second hand
(`oneHand`), and a drain past its enqueue's entry has a seat in
runqueue3's enqueue for it while the worker's seat is parked with
it, two owners (`ownU`). -/
theorem fresh_of_R (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} {L : Lists n}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S)
    (h : R (WkOf x L) x S) : FreshW x.p L := by
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  refine ⟨ids, fun k hp => ?_⟩
  obtain ⟨w, hw⟩ := worker_push hn hr k (by omega)
  have ht := (wk_jreach hn hr k).tP (by
    simp only [wT, Bool.and_eq_true, decide_eq_true_eq]; omega)
  refine ⟨by omega, ht.2, fun hm => ?_⟩
  have hin : inWakeHand (x.p.cpu k) (workerOf w) := Or.inr (Or.inl ⟨by omega, by omega, hw.symm⟩)
  have hT : Parked (workerOf w) (S.cpu (seatT w)) :=
    (h.hands k w).hand ⟨Or.inr ⟨by omega, by omega⟩, hw.symm⟩
  by_cases hD : ∃ k', inDrain (x.p.cpu k') ((x.p.cpu k).l "t")
  · obtain ⟨k', a1, a2, a3⟩ := hD
    by_cases c1 : (x.p.cpu k').pc ≤ 99
    · have hin2 : inWakeHand (x.p.cpu k') (workerOf w) := by
        by_cases c2 : (x.p.cpu k').pc = 94
        · exact Or.inr (Or.inr (Or.inl ⟨c2, by rw [a3, hw]⟩))
        · have e := (wk_jreach hn hr k').eW (by
            simp only [wE, Bool.and_eq_true, decide_eq_true_eq]; omega)
          exact Or.inr (Or.inr (Or.inr ⟨by omega, c1, by rw [e, a3, hw]⟩))
      have := h.oneHand k' k w hin2 hin
      subst this; omega
    · obtain ⟨b', hb'⟩ := h.loop k'
      have hO : (S.cpu (oSeat b' k')).pc = (x.p.cpu k').pc + 53 ∧
          Corr enqueueLocal EV (x.p.cpu k') (S.cpu (oSeat b' k')) := hb'.oDrn ⟨by omega, by omega⟩
      obtain ⟨opc, ocorr⟩ := hO
      have e := (wk_jreach hn hr k').eW (by
        simp only [wE, Bool.and_eq_true, decide_eq_true_eq]; omega)
      have ot : (S.cpu (oSeat b' k')).l "t" = workerOf w := by
        have := ocorr "t" (by decide)
        rw [show enqueueLocal "t" = "et" from rfl] at this
        rw [← this, e, a3, hw]
      have o1 : RunQueue3.own (S.cpu (oSeat b' k')) (workerOf w) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨ot, by
          show 152 ≤ (S.cpu (oSeat b' k')).pc; omega, by
          show (S.cpu (oSeat b' k')).pc ≤ 185; omega⟩)))
      obtain ⟨p1, p2, p3⟩ := hT
      have o2 : RunQueue3.own (S.cpu (seatT w)) (workerOf w) :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨p3, Or.inr (Or.inr p1), p2⟩)))
      exact seatT_ne_o b' k' w (inv.ownU _ _ _ o2 o1)
  · exact h.offHand w ⟨hw ▸ hm, fun k' hk' => hD ⟨k', hw ▸ hk'⟩⟩ k hin

/-! ## How a step of the loop changes that set -/

def inD (p : Nat) : Bool := 94 ≤ p && p ≤ 132

private theorem dr_tbl :
    allPcs prog 284 (fun p => p == 28 || p == 91 || p == 132 || p == 216)
      (fun p i => i.plain &&
        (i.succs p).all (fun q => (inD q == inD p) && (!inD q || i.def? != some "wc"))) =
      true := by decide +kernel

/-- Off the test at 91 and the RUNNABLE store at 132, a step of the
loop leaves every CPU's drain where it was. -/
theorem drain_step {s : Sys n} (hs : SavedAt s) (k : Fin n) (v : Nat)
    (h91 : (s.cpu k).pc ≠ 91) (h132 : (s.cpu k).pc ≠ 132) (k' : Fin n) (τ : Nat) :
    inDrain ((step prog s k v).cpu k') τ ↔ inDrain (s.cpu k') τ := by
  by_cases e0 : ¬ k' = k
  · rw [step_cpu_other prog s k k' v e0]
  have e := Classical.not_not.1 e0
  subst e
  by_cases bound : (s.cpu k').pc < 284
  · by_cases h216 : (s.cpu k').pc = 216
    · have hsw : prog[(s.cpu k').pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k' v).cpu k').pc = 0 ∨ ((step prog s k' v).cpu k').pc = ENTRY := by
        have := savedAt_step hs k' v ((s.cpu k').l "next")
        simpa [step, hsw, Expr.eval] using this
      unfold inDrain
      rcases hpc with q | q <;> rw [q, h216] <;> simp [ENTRY]
    by_cases h28 : (s.cpu k').pc = 28
    · have hc : (step prog s k' v).cpu k' = walkC (s.cpu k') 29 (s.cpu k').l := by
        simp [step, h28, entry_is.2, walkC]
      rw [hc]; unfold inDrain; simp [walkC, h28]
    obtain ⟨i, hi, chk⟩ := allPcs_get dr_tbl bound (by simp [h216, h28, h91, h132])
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq, beq_iff_eq] at chk
    obtain ⟨pl, hall⟩ := chk
    obtain ⟨c1, c2⟩ := hall _ (step_pc_succs (v := v) hi pl)
    have hl : ∀ y, i.def? ≠ some y →
        ((step prog s k' v).cpu k').l y = (s.cpu k').l y := fun y hy =>
      step_keeps_local prog s k' v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
    by_cases hd : inD (s.cpu k').pc = true
    · have hd' : inD ((step prog s k' v).cpu k').pc = true := by rw [c1]; exact hd
      rcases c2 with f | d1
      · rw [hd'] at f; cases f
      · simp only [inD, Bool.and_eq_true, decide_eq_true_eq] at hd hd'
        unfold inDrain; rw [hl _ d1]
        exact ⟨fun ⟨_, _, a⟩ => ⟨hd.1, hd.2, a⟩, fun ⟨_, _, a⟩ => ⟨hd'.1, hd'.2, a⟩⟩
    · have hd' : ¬ inD ((step prog s k' v).cpu k').pc = true := by rw [c1]; exact hd
      simp only [inD, Bool.and_eq_true, decide_eq_true_eq] at hd hd'
      unfold inDrain
      exact ⟨fun ⟨a, b, _⟩ => absurd ⟨a, b⟩ hd', fun ⟨a, b, _⟩ => absurd ⟨a, b⟩ hd⟩
  · have endPC : prog[(s.cpu k').pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]

/-- Off 78, 91 and 132 a step of the loop leaves the set as it was. -/
theorem wk_other {x : Joint n m} {L L' : Lists n} (hs : SavedAt x.p) (k : Fin n) (v : Nat)
    (rel : Lrel x.p k L L') (h78 : (x.p.cpu k).pc ≠ 78) (h91 : (x.p.cpu k).pc ≠ 91)
    (h132 : (x.p.cpu k).pc ≠ 132) (τ : Nat) :
    WkOf { x with p := step prog x.p k v } L' τ ↔ WkOf x L τ := by
  simp only [Lrel, h78, h132, ↓reduceIte] at rel
  unfold WkOf
  rw [rel τ]
  exact ⟨fun ⟨a, b⟩ => ⟨a, fun k' hk' => b k' ((drain_step hs k v h91 h132 k' τ).2 hk')⟩,
    fun ⟨a, b⟩ => ⟨a, fun k' hk' => b k' ((drain_step hs k v h91 h132 k' τ).1 hk')⟩⟩

private theorem next_tbl :
    allPcs prog 284 (fun p => !(p == 78 || p == 94 || p == 132))
      (fun p i => i.plain && i.keepsW "current" && i.def? != some "t" && i.def? != some "wc" &&
        (i.succs p).all (fun q => q == p + 1)) = true := by decide +kernel

/-- The RUNNABLE store of a drain's enqueue: the witness drops the
thread and the drain is no longer at it; the set is as it was. -/
theorem wk_132 {x : Joint n m} {L L' : Lists n} (k : Fin n) (v : Nat)
    (rel : Lrel x.p k L L') (hp : (x.p.cpu k).pc = 132) (τ : Nat) :
    WkOf { x with p := step prog x.p k v } L' τ ↔ WkOf x L τ := by
  have h78 : (x.p.cpu k).pc ≠ 78 := by omega
  simp only [Lrel, h78, hp, ↓reduceIte] at rel
  obtain ⟨i, hi, chk⟩ := allPcs_get next_tbl (by omega : (x.p.cpu k).pc < 284) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
  have hpc : ((step prog x.p k v).cpu k).pc = 133 := by
    rw [chk.2 _ (step_pc_succs (v := v) hi chk.1.1.1.1), hp]
  have other : ∀ k', k' ≠ k → (step prog x.p k v).cpu k' = x.p.cpu k' := fun k' e =>
    step_cpu_other prog x.p k k' v e
  unfold WkOf
  rw [rel τ]
  constructor
  · rintro ⟨⟨a, ne⟩, b⟩
    refine ⟨a, fun k' hk' => ?_⟩
    by_cases e : k' = k
    · subst e; exact ne hk'.2.2.symm
    · exact b k' (by show inDrain ((step prog x.p k v).cpu k') τ; rw [other k' e]; exact hk')
  · rintro ⟨a, b⟩
    refine ⟨⟨a, fun e => b k ⟨by omega, by omega, e.symm⟩⟩, fun k' hk' => ?_⟩
    have hk'' : inDrain ((step prog x.p k v).cpu k') τ := hk'
    by_cases e : k' = k
    · subst e; unfold inDrain at hk''; omega
    · rw [other k' e] at hk''; exact b k' hk''

/-- The push's exchange: the set gains the thread pushed. -/
theorem wk_78 {x : Joint n m} {L L' : Lists n} (hs : SavedAt x.p) (k : Fin n) (v : Nat)
    (rel : Lrel x.p k L L') (hp : (x.p.cpu k).pc = 78) (τ : Nat) :
    WkOf { x with p := step prog x.p k v } L' τ ↔
      (L.mem τ ∨ τ = (x.p.cpu k).l "t") ∧ ∀ k', ¬ inDrain (x.p.cpu k') τ := by
  simp only [Lrel, hp, ↓reduceIte] at rel
  unfold WkOf
  rw [rel τ]
  exact ⟨fun ⟨a, b⟩ => ⟨a, fun k' hk' =>
      b k' ((drain_step hs k v (by omega) (by omega) k' τ).2 hk')⟩,
    fun ⟨a, b⟩ => ⟨a, fun k' hk' =>
      b k' ((drain_step hs k v (by omega) (by omega) k' τ).1 hk')⟩⟩

/-! ## R after a step that changes the set -/

/-- `R_of_hand` with the wake lists' set changing at worker `w`: the
caller says what the new set asks of `w`'s seat and of `k`'s hand. -/
theorem R_of_hand2 {Wk Wk' : Nat → Prop} {x : Joint n m} {S S' : Sys (Seats n m)}
    (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat) (w : Fin Scheduler.Loop.NWORK)
    (b : Bool) (hstore : S'.g = viewG (step prog x.p k v).g)
    (hother : ∀ c : Fin (Seats n m), c ≠ seatT w → c ≠ nSeat b k → c ≠ oSeat b k →
      S'.cpu c = S.cpu c)
    (hsolo : ∀ k', k' ≠ k → ¬ inWakeHand (x.p.cpu k') (workerOf w))
    (hWO : ∀ w', w' ≠ w → (Wk' (workerOf w') ↔ Wk (workerOf w')))
    (hseat : LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k)
      (S'.cpu (nSeat b k)) (S'.cpu (oSeat b k)))
    (hhandw : WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S'.cpu (seatT w)))
    (hlisted : Wk' (workerOf w) → Parked (workerOf w) (S'.cpu (seatT w)))
    (hrest : ¬ Rest (S'.cpu (seatT w)) →
      inWakeHand ((step prog x.p k v).cpu k) (workerOf w) ∨ Wk' (workerOf w))
    (hoff : Wk' (workerOf w) → ¬ inWakeHand ((step prog x.p k v).cpu k) (workerOf w))
    (hkeepO : ∀ w', w' ≠ w → (inWakeHand (x.p.cpu k) (workerOf w') ↔
      inWakeHand ((step prog x.p k v).cpu k) (workerOf w')))
    (hhandO : ∀ w', w' ≠ w →
      WakeHand ((step prog x.p k v).cpu k) (workerOf w') (S.cpu (seatT w'))) :
    R Wk' { x with p := step prog x.p k v } S' := by
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  have own := own_jreach hr
  have eT : ∀ w', w' ≠ w → S'.cpu (seatT w') = S.cpu (seatT w') := fun w' hw' =>
    hother _ (seatT_ne hw') (seatT_ne_n b k w') (seatT_ne_o b k w')
  have lift : ∀ k' w', w' ≠ w → inWakeHand ((step prog x.p k v).cpu k') (workerOf w') →
      inWakeHand (x.p.cpu k') (workerOf w') := fun k' w' hw' hk' => by
    by_cases e : k' = k
    · subst e; exact (hkeepO w' hw').2 hk'
    · rw [step_cpu_other prog x.p k k' v e] at hk'; exact hk'
  have only : ∀ k', inWakeHand ((step prog x.p k v).cpu k') (workerOf w) → k' = k :=
    fun k' hk' => Classical.byContradiction fun e => by
      rw [step_cpu_other prog x.p k k' v e] at hk'; exact hsolo k' e hk'
  refine ⟨hstore, fun j => ?_, fun k' => ?_, fun k' w' => ?_, fun w' hW => ?_, fun w' hne => ?_,
    fun k1 k2 w' h1 h2 => ?_, fun w' hW k1 hk1 => ?_⟩
  · rw [hother _ (seatT_ne_L w j).symm (nSeat_ne_L b k j).symm (seatL_ne_o b k j)]; exact h.lend j
  · by_cases hk' : k' = k
    · subst hk'; exact ⟨b, hseat⟩
    · obtain ⟨b', hb'⟩ := h.loop k'
      refine ⟨b', ?_⟩
      show LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k') (S'.cpu (nSeat b' k'))
        (S'.cpu (oSeat b' k'))
      rw [hother _ (seatT_ne_n b' k' w).symm (seats_ne_n hk' b b').1 (seats_ne_o hk' b b').1,
        hother _ (seatT_ne_o b' k' w).symm (seats_ne_n hk' b b').2 (seats_ne_o hk' b b').2,
        step_cpu_other prog x.p k k' v hk']
      have ne : (x.p.cpu k').id ≠ k.val := by
        rw [ids k']; exact fun e => hk' (Fin.ext e)
      exact hb'.of_g (own_frame ids own k v rfl ne) (own_frame ids own k v rfl ne)
        (own_frame ids own k v rfl ne)
  · by_cases hk' : k' = k
    · subst hk'
      by_cases hw' : w' = w
      · subst hw'; exact hhandw
      · rw [eT w' hw']; exact hhandO w' hw'
    · show WakeHand ((step prog x.p k v).cpu k') _ _
      rw [step_cpu_other prog x.p k k' v hk']
      by_cases hw' : w' = w
      · subst hw'; exact WakeHand.vac (hsolo k' hk') _
      · rw [eT w' hw']; exact h.hands k' w'
  · by_cases hw' : w' = w
    · subst hw'; exact hlisted hW
    · rw [eT w' hw']; exact h.listed w' ((hWO w' hw').1 hW)
  · by_cases hw' : w' = w
    · subst hw'; exact (hrest hne).imp (fun hh => ⟨k, hh⟩) id
    · rw [eT w' hw'] at hne
      rcases h.idleT w' hne with ⟨k', hk'⟩ | hW
      · refine Or.inl ⟨k', ?_⟩
        by_cases e : k' = k
        · subst e; exact (hkeepO w' hw').1 hk'
        · show inWakeHand ((step prog x.p k v).cpu k') _
          rw [step_cpu_other prog x.p k k' v e]; exact hk'
      · exact Or.inr ((hWO w' hw').2 hW)
  · by_cases hw' : w' = w
    · subst hw'; rw [only k1 h1, only k2 h2]
    · exact h.oneHand k1 k2 w' (lift _ _ hw' h1) (lift _ _ hw' h2)
  · by_cases hw' : w' = w
    · subst hw'
      have e := only k1 hk1
      subst e; exact hoff hW hk1
    · exact h.offHand w' ((hWO w' hw').1 hW) k1 (lift _ _ hw' hk1)

/-- The clauses a pc outside every range leaves empty. -/
local macro "vac" : tactic => `(tactic| (intro hq'; omega))

/-! ## The push and the drain's take: 78, 91, 94 -/

/-- 78, the push's exchange: the thread leaves the pusher's hand for
the wake lists; its worker's seat stays parked. -/
theorem R_b78 (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} {L L' : Lists n}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S) (jw : JW x.p L)
    (h : R (WkOf x L) x S) (k : Fin n) (v : Nat) (rel : Lrel x.p k L L')
    (hp : (x.p.cpu k).pc = 78) :
    R (WkOf { x with p := step prog x.p k v } L') { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨_, _, saved⟩ := boot_jreach hr
  obtain ⟨w, hw⟩ := worker_push hn hr k (by omega)
  have hin : inWakeHand (x.p.cpu k) (workerOf w) := Or.inr (Or.inl ⟨by omega, by omega, hw.symm⟩)
  have hT : Parked (workerOf w) (S.cpu (seatT w)) :=
    (h.hands k w).hand ⟨Or.inr ⟨by omega, by omega⟩, hw.symm⟩
  have fresh := (fresh_of_R hn hr inv h).2 k (Or.inr hp)
  have nodr : ∀ k', ¬ inDrain (x.p.cpu k') (workerOf w) := fun k' hk' =>
    fresh.2.2 (Or.inr ⟨k', by rw [← hw, ← hk'.2.2]; exact jw.wc_mem k' ⟨by have := hk'.1; omega, hk'.2.1⟩⟩)
  obtain ⟨i, hi, chk⟩ := allPcs_get next_tbl (by omega : (x.p.cpu k).pc < 284) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, dt⟩, dw⟩, hsucc⟩ := chk
  have hpc : ((step prog x.p k v).cpu k).pc = 79 := by
    rw [hsucc _ (step_pc_succs (v := v) hi pl), hp]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hcur : ∀ z, (step prog x.p k v).g "current" z = x.p.g "current" z := fun z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact kc) z
  have hnew : ∀ τ, ¬ inWakeHand ((step prog x.p k v).cpu k) τ := fun τ hτ => by
    unfold inWakeHand at hτ; omega
  refine R_of_hand2 hr h k v w b
    (by rw [loop_frame_reach hn hr k v (by rw [hp]; decide)]; exact h.store)
    (fun _ _ _ _ => rfl) (fun k' hk' hh => hk' (h.oneHand k' k w hh hin))
    (fun w' hw' => ?_) ?_ (WakeHand.vac (hnew _) _) (fun _ => hT)
    (fun _ => Or.inr ((wk_78 saved k v rel hp _).2 ⟨Or.inr hw, nodr⟩))
    (fun _ hh => hnew _ hh)
    (fun w' hw' => ⟨fun h1 => absurd (workerOf_inj (inWakeHand_unique h1 hin)) hw',
      fun h2 => absurd h2 (hnew _)⟩)
    (fun _ _ => WakeHand.vac (hnew _) _)
  · rw [wk_78 saved k v rel hp]
    have ne : workerOf w' ≠ (x.p.cpu k).l "t" := fun e => hw' (workerOf_inj (e.trans hw.symm))
    exact ⟨fun ⟨a, c⟩ => ⟨a.resolve_right ne, c⟩, fun ⟨a, c⟩ => ⟨Or.inl a, c⟩⟩
  · constructor
    · intro _; rw [hid, hcur]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac

/-- 91, the test of the link a drain loaded. Still pending: the
drain waits, nothing changes. Written: the drain takes the thread it
is at off the wake lists into its hand; the thread was on its chain
and at no other drain (the chains are disjoint), so its worker's
seat is parked and no CPU had it. THIS ESTABLISHES A DRAIN'S HAND. -/
theorem R_b91 (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} {L L' : Lists n}
    {S : Sys (Seats n m)} (hr : JReach x) (jw : JW x.p L)
    (h : R (WkOf x L) x S) (k : Fin n) (v : Nat) (rel : Lrel x.p k L L')
    (hp : (x.p.cpu k).pc = 91) :
    R (WkOf { x with p := step prog x.p k v } L') { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨w, hw⟩ := worker_wc hn hr k (by omega)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 94) := by rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  have hv := loop_frame_reach hn hr k v (by rw [hp]; decide)
  have other : ∀ k', k' ≠ k → (step prog x.p k v).cpu k' = x.p.cpu k' := fun k' e =>
    step_cpu_other prog x.p k k' v e
  have h78 : (x.p.cpu k).pc ≠ 78 := by omega
  have h132 : (x.p.cpu k).pc ≠ 132 := by omega
  simp only [Lrel, h78, h132, ↓reduceIte] at rel
  have seats : ((step prog x.p k v).cpu k).pc = 92 ∨ ((step prog x.p k v).cpu k).pc = 94 →
      LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k) (S.cpu (nSeat b k))
        (S.cpu (oSeat b k)) := fun hpc => by
    constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  by_cases e : (x.p.cpu k).l "wn" = 65
  · have hpc : ((step prog x.p k v).cpu k).pc = 92 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    refine R_congr (R_stay hr h k v hv b (seats (Or.inl hpc))
      (fun w' => by constructor <;> intro hq' <;> omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)) (fun w' => ?_)
    unfold WkOf
    rw [rel]
    refine ⟨fun ⟨a, c⟩ => ⟨a, fun k' hk' => c k' ?_⟩, fun ⟨a, c⟩ => ⟨a, fun k' hk' => c k' ?_⟩⟩
    · show inDrain ((step prog x.p k v).cpu k') _
      by_cases e' : k' = k
      · subst e'; unfold inDrain at hk'; omega
      · rw [other k' e']; exact hk'
    · have hk'' : inDrain ((step prog x.p k v).cpu k') (workerOf w') := hk'
      by_cases e' : k' = k
      · subst e'; unfold inDrain at hk''; omega
      · rw [other k' e'] at hk''; exact hk''
  · have hpc : ((step prog x.p k v).cpu k).pc = 94 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    have hWk : WkOf x L (workerOf w) := by
      refine ⟨Or.inr ⟨k, by rw [hw]; exact jw.wc_mem k ⟨by omega, by omega⟩⟩, fun k' hk' => ?_⟩
      have m1 := jw.wc_mem k' ⟨by have := hk'.1; omega, hk'.2.1⟩
      rw [hk'.2.2, hw] at m1
      have := jw.DD k' k _ m1 (jw.wc_mem k ⟨by omega, by omega⟩)
      subst this; unfold inDrain at hk'; omega
    have hT := h.listed w hWk
    have hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w) :=
      Or.inr (Or.inr (Or.inl ⟨hpc, by rw [hl]; exact hw.symm⟩))
    have hdr : inDrain ((step prog x.p k v).cpu k) (workerOf w) :=
      ⟨by omega, by omega, by rw [hl]; exact hw.symm⟩
    refine R_of_hand2 hr h k v w b (by rw [hv]; exact h.store) (fun _ _ _ _ => rfl)
      (fun k' _ hh => h.offHand w hWk k' hh) (fun w' hw' => ?_) (seats (Or.inr hpc)) ?_
      (fun _ => hT) (fun _ => Or.inl hin') (fun hW _ => hW.2 k hdr)
      (fun w' hw' => ⟨fun h1 => by unfold inWakeHand at h1; omega,
        fun h2 => absurd (workerOf_inj (inWakeHand_unique h2 hin')) hw'⟩)
      (fun _ hw' => WakeHand.vac (fun h2 => hw' (workerOf_inj (inWakeHand_unique h2 hin'))) _)
    · unfold WkOf
      rw [rel]
      have ne : (x.p.cpu k).l "wc" ≠ workerOf w' := fun e' => hw' (workerOf_inj (e'.symm.trans hw.symm))
      refine ⟨fun ⟨a, c⟩ => ⟨a, fun k' hk' => c k' ?_⟩, fun ⟨a, c⟩ => ⟨a, fun k' hk' => c k' ?_⟩⟩
      · show inDrain ((step prog x.p k v).cpu k') _
        by_cases e' : k' = k
        · subst e'; unfold inDrain at hk'; omega
        · rw [other k' e']; exact hk'
      · have hk'' : inDrain ((step prog x.p k v).cpu k') (workerOf w') := hk'
        by_cases e' : k' = k
        · subst e'; exact absurd (by rw [← hl]; exact hk''.2.2) ne
        · rw [other k' e'] at hk''; exact hk''
    · constructor
      case drain => intro _; exact hT
      all_goals vac

/-- 94, `et := wc`: the same hand. -/
theorem R_b94 (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} {L L' : Lists n}
    {S : Sys (Seats n m)} (hr : JReach x)
    (h : R (WkOf x L) x S) (k : Fin n) (v : Nat) (rel : Lrel x.p k L L')
    (hp : (x.p.cpu k).pc = 94) :
    R (WkOf { x with p := step prog x.p k v } L') { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨_, _, saved⟩ := boot_jreach hr
  obtain ⟨w, hw⟩ := worker_wc hn hr k (by omega)
  have hi : prog[(x.p.cpu k).pc]? = some (.assign "et" (.var "wc")) := by rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 95 := by rw [hc]; simp [execInstr, hp]
  have het : ((step prog x.p k v).cpu k).l "et" = (x.p.cpu k).l "wc" := by
    rw [hc]; simp [execInstr, Expr.eval, upd_apply]
  have hin : inWakeHand (x.p.cpu k) (workerOf w) := Or.inr (Or.inr (Or.inl ⟨hp, hw.symm⟩))
  have hin' : inWakeHand ((step prog x.p k v).cpu k) (workerOf w) :=
    Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by rw [het]; exact hw.symm⟩))
  have hT := (h.hands k w).drain (Or.inl ⟨hp, hw.symm⟩)
  refine R_congr (R_in_hand hr h k v w b
    (by rw [loop_frame_reach hn hr k v (by rw [hp]; decide)]; exact h.store)
    (fun _ _ _ _ => rfl) hin hin' ?_ ?_)
    (fun w' => wk_other saved k v rel (by omega) (by omega) (by omega) _)
  · constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · constructor
    case drain => intro _; exact hT
    all_goals vac

/-- info: 'Scheduler.Whole4.R_b78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b78

/-- info: 'Scheduler.Whole4.R_b91' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b91

/-- info: 'Scheduler.Whole4.R_b94' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b94

end Scheduler.Whole4
