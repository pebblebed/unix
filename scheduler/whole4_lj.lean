-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lg

/-!
# scheduler/whole4_lj.lean

THE RUN QUEUES' RELATION OF EVERY REACHABLE STATE (Linear
PEB-1171): the cases of "every step keeps R" put together.

    rel_jreach   n ≤ NCPU (4), any number m of lenders, `x` a state
                 the loop with the lenders beside it reaches
                 (scheduler/whole4_la.lean, `JReach`)
                 ⟹ there are a witness `L` of the wake words and
                 a state `S` of runqueue3's program on
                 n + m + n + NWORK CPUs with
                   JW x.p L             (scheduler/whole4_w.lean)
                   every member of L at least 5, a worker's id
                   RunQueue3.Inv S      (runqueue3's invariant)
                   R (WkOf x L) x S     (scheduler/whole4_lr.lean,
                                         scheduler/whole4_lg.lean)

WHAT THIS IS NOT. It is not yet a statement about the loop's own
lists: scheduler/whole4_lq.lean's `QueuesSound` is to be read off
`RunQueue3.Inv S` through R, and THAT IS NOT DONE HERE. `S` is a
state having the invariant, not a state runqueue3's program
reaches from its own start (scheduler/whole4_lr.lean, "What S
is"). The bound on the CPUs, NCPU = 4 (scheduler/loop.lean), is
the loop model's: the facts of the loop's locals this rests on
(scheduler/whole4_lo.lean, `more_jreach`) are proved with a CPU's
number below 4. The kernel's MAX_CPUS is 8; nothing here is of
more than four CPUs (Linear PEB-1177).

## The induction

`QRel x` is the conclusion. Initially: the empty witness, runqueue3's
initial state with the lenders at their choice, `R_init`. A step:

  - of the loop (`rel_step`): the wake words' invariant takes the
    step with its witness (`JW_stepL`, its hypothesis from
    `fresh_of_R`), and a cover of the 299 pcs sends the pc to its
    case. The cover is DECIDED: `cover_tbl`, by `decide +kernel`,
    says of every pc below 299 that it is a frame pc or one of the
    ranges and pcs listed; no case theorem carries a hypothesis
    beyond reachability, the wake words' invariant, runqueue3's
    invariant of the related state and R.
      141 frame pcs            R_frame       whole4_lf.lean
      the four stretches       R_pick, R_yield, R_arrive, R_drain
                               and each one's _rel; whole4_lc.lean
      their entries            R_*_enter     whole4_le.lean
      4, 26, 28, 33, 34, 162, 221, 225, 231, 242, 245, 290
                               R_b…          whole4_lb.lean
      25, 30, 31, 289          R_b…          whole4_lk.lean
      78, 91, 94               R_b…          whole4_lg.lean
    A pc past the listing's end is a frame pc (the step is none).
    Off 78 and 91 the case keeps R for the wake lists' set as it
    was, and the set is the same after (`wk_other`, `wk_132`).
  - of a lender (`R_lstep`; the lender's two cases are in the
    induction itself, `rel_jreach`), which writes neither wake word
    (`lender_wake`, decided of runqueue3's listing on the lender's
    path), so the wake words' invariant stands (`JW_of_g`);
  - a lender's next call (`R_lcall`).

No case steps a seat of `S` at runqueue3's pc 72. That matters
because 72 writes `need_resched`, which the related state's store
leaves out (scheduler/whole4_lv.lean): a seat stepping there would
break R's `store` clause. Each case names the pcs its seats step
at (scheduler/whole4_lr.lean says where).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole Scheduler.Whole4W

variable {n m : Nat}

/-- No instruction on the lender's path writes a wake word. -/
theorem lender_wake :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p)
      (fun _ i => i.keepsW "wnext" && i.keepsW "whead") = true := by decide +kernel

private def coverB (p : Nat) : Bool :=
  framePc p || (decide (40 ≤ p) && decide (p ≤ 72)) || p == 73 ||
  (decide (100 ≤ p) && decide (p ≤ 132)) || p == 133 ||
  (decide (168 ≤ p) && decide (p ≤ 196)) || p == 197 ||
  (decide (252 ≤ p) && decide (p ≤ 284)) || p == 285 ||
  p == 167 || p == 38 || p == 39 || p == 98 || p == 99 || p == 250 || p == 251 ||
  p == 4 || p == 26 || p == 28 || p == 33 || p == 34 || p == 162 || p == 221 || p == 225 ||
  p == 231 || p == 242 || p == 245 || p == 290 || p == 30 || p == 25 || p == 31 || p == 289 ||
  p == 78 || p == 91 || p == 94

private theorem cover_tbl : (List.range 299).all coverB = true := by decide +kernel

/-- Every pc of the loop has its case. -/
private theorem cover (p : Nat) (hp : p < 299) :
    framePc p = true ∨ (40 ≤ p ∧ p ≤ 72) ∨ p = 73 ∨ (100 ≤ p ∧ p ≤ 132) ∨ p = 133 ∨
    (168 ≤ p ∧ p ≤ 196) ∨ p = 197 ∨ (252 ≤ p ∧ p ≤ 284) ∨ p = 285 ∨
    p = 167 ∨ p = 38 ∨ p = 39 ∨ p = 98 ∨ p = 99 ∨ p = 250 ∨ p = 251 ∨
    p = 4 ∨ p = 26 ∨ p = 28 ∨ p = 33 ∨ p = 34 ∨ p = 162 ∨ p = 221 ∨ p = 225 ∨ p = 231 ∨
    p = 242 ∨ p = 245 ∨ p = 290 ∨ p = 30 ∨ p = 25 ∨ p = 31 ∨ p = 289 ∨
    p = 78 ∨ p = 91 ∨ p = 94 := by
  have := List.all_eq_true.1 cover_tbl p (List.mem_range.2 hp)
  simpa only [coverB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    or_assoc] using this

private theorem frame_high (p : Nat) (h : ¬ p < 299) : framePc p = true := by
  have h1 : inStep p = false := by
    simp only [inStep, inStretch, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  have h2 : bdry.contains p = false := by
    simp only [bdry, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne]
    omega
  unfold framePc; rw [h1, h2]; rfl

/-- The state the cases are about. -/
def QRel (x : Joint n m) : Prop :=
  ∃ (L : Lists n) (S : Sys (Seats n m)),
    JW x.p L ∧ (∀ τ, L.mem τ → 5 ≤ τ) ∧ RunQueue3.InvL S ∧ R (WkOf x L) x S

set_option maxHeartbeats 1600000 in
/-- A step of the loop keeps it. -/
theorem rel_step (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (h : QRel x)
    (k : Fin n) (v : Nat) : QRel { x with p := step prog x.p k v } := by
  obtain ⟨L, S, jw, mem5, inv, hR⟩ := h
  obtain ⟨_, _, saved⟩ := boot_jreach hr
  obtain ⟨L', jw', rel, _⟩ := JW_stepL jw (fresh_of_R hn hr inv hR) k v
  -- the witness's members are workers' ids: the push adds one, nothing else adds
  have mem5' : ∀ τ, L'.mem τ → 5 ≤ τ := fun τ hm => by
    have rel' := rel
    unfold Lrel at rel'
    split at rel'
    · next hp =>
      rcases (rel' τ).1 hm with a | a
      · exact mem5 τ a
      · rw [a]; exact ((wk_jreach hn hr k).tP (by rw [hp]; decide)).1
    · split at rel'
      · exact mem5 τ ((rel' τ).1 hm).1
      · exact mem5 τ ((rel' τ).1 hm)
  -- a case that keeps R for the set as it was, at a pc where the set does not change
  have same : (x.p.cpu k).pc ≠ 78 → (x.p.cpu k).pc ≠ 91 →
      (∃ S', RunQueue3.InvL S' ∧ R (WkOf x L) { x with p := step prog x.p k v } S') →
      QRel { x with p := step prog x.p k v } := fun h78 h91 ⟨S', inv', h'⟩ => by
    refine ⟨L', S', jw', mem5', inv', R_congr h' (fun w => ?_)⟩
    by_cases h132 : (x.p.cpu k).pc = 132
    · exact wk_132 k v rel h132 _
    · exact wk_other saved k v rel h78 h91 h132 _
  by_cases bound : (x.p.cpu k).pc < 299
  · rcases cover _ bound with c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c |
      c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c
    · exact same (fun e => by rw [e] at c; revert c; decide) (fun e => by rw [e] at c; revert c; decide)
        ⟨S, inv, R_frame hn hr hR k v c⟩
    · exact same (by omega) (by omega) (let ⟨_, _, _, a, b⟩ := R_arrive hn hr inv hR k v c; ⟨_, a, b⟩)
    · exact same (by omega) (by omega) (R_arrive_rel hn hr inv hR k v c)
    · exact same (by omega) (by omega) (let ⟨_, _, _, a, b⟩ := R_drain hn hr inv hR k v c; ⟨_, a, b⟩)
    · exact same (by omega) (by omega) (R_drain_rel hn hr inv hR k v c)
    · exact same (by omega) (by omega) (let ⟨_, _, _, a, b⟩ := R_pick hn hr inv hR k v c; ⟨_, a, b⟩)
    · exact same (by omega) (by omega) (R_pick_rel hn hr inv hR k v c)
    · exact same (by omega) (by omega) (let ⟨_, _, _, a, b⟩ := R_yield hn hr inv hR k v c; ⟨_, a, b⟩)
    · exact same (by omega) (by omega) (R_yield_rel hn hr inv hR k v c)
    · exact same (by omega) (by omega) (R_pick_enter hr inv hR k v c)
    · exact same (by omega) (by omega) (R_arrive_enter hn hr inv hR k v (Or.inl c))
    · exact same (by omega) (by omega) (R_arrive_enter hn hr inv hR k v (Or.inr c))
    · exact same (by omega) (by omega) (R_drain_enter hn hr inv hR k v (Or.inl c))
    · exact same (by omega) (by omega) (R_drain_enter hn hr inv hR k v (Or.inr c))
    · exact same (by omega) (by omega) (R_yield_enter hn hr inv hR k v (Or.inl c))
    · exact same (by omega) (by omega) (R_yield_enter hn hr inv hR k v (Or.inr c))
    · exact same (by omega) (by omega) ⟨S, inv, R_b4 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b26 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b28 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b33 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b34 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b162 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b221 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b225 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b231 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b242 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b245 hn hr hR k v c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_b290 hn hr hR k v c⟩
    · exact same (by omega) (by omega) (R_b30 hn hr inv hR k v c)
    · exact same (by omega) (by omega) (R_b25 hn hr inv hR k v c)
    · exact same (by omega) (by omega) (R_b31 hn hr inv hR k v c)
    · exact same (by omega) (by omega) (R_b289 hn hr inv hR k v c)
    · exact ⟨L', S, jw', mem5', inv, R_b78 hn hr inv jw hR k v rel c⟩
    · exact ⟨L', S, jw', mem5', inv, R_b91 hn hr jw hR k v rel c⟩
    · exact same (by omega) (by omega) ⟨S, inv, R_congr (R_b94 hn hr hR k v rel c) (fun w =>
        (wk_other saved k v rel (by omega) (by omega) (by omega) _).symm)⟩
  · exact same (by omega) (by omega) ⟨S, inv, R_frame hn hr hR k v (frame_high _ bound)⟩

/-- **THE RUN QUEUES' RELATION, OF EVERY REACHABLE STATE.** Every
state the loop reaches with any number of lenders beside it, on at
most NCPU (4) CPUs, has a witness of its wake words and a related
state of runqueue3's program that has runqueue3's invariant. -/
theorem rel_jreach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) : QRel x := by
  induction h with
  | init =>
    refine ⟨{ LH := fun _ => [], LD := fun _ => [] }, sinit n m, JW_init, fun τ hm => ?_,
      (R_init n m).1, R_congr (R_init n m).2 (fun w => ⟨fun hW => ?_, fun hF => hF.elim⟩)⟩
    · rcases hm with ⟨d, hd⟩ | ⟨c, hc⟩
      · simp at hd
      · simp at hc
    · rcases hW.1 with ⟨d, hd⟩ | ⟨c, hc⟩
      · simp at hd
      · simp at hc
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v => exact rel_step hn hr ih k v
    | lender j v _ =>
      obtain ⟨L, S, jw, mem5, inv, hR⟩ := ih
      obtain ⟨inv', h'⟩ := R_lstep hr inv hR j v
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_wake (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      simp only [Bool.and_eq_true] at chk
      have keep : ∀ w, i.keepsW w = true → ∀ y, (lstep x0 j v).p.g w y = x0.p.g w y :=
        fun w hw y => step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi] at h3; cases h3; exact hw) y
      exact ⟨L, _, JW_of_g jw _ (keep _ chk.1) (keep _ chk.2), mem5, inv', h'⟩
    | call j hp =>
      obtain ⟨L, S, jw, mem5, inv, hR⟩ := ih
      obtain ⟨inv', h'⟩ := R_lcall hr inv hR j hp
      exact ⟨L, _, jw, mem5, inv', h'⟩

/-- info: 'Scheduler.Whole4.rel_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rel_jreach

end Scheduler.Whole4
