-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jp
import scheduler.whole4_lm
import scheduler.runqueue3_qstep

/-!
# scheduler/whole4_jk.lean

THE BOUND BY LEVEL, WITH LENDERS BESIDE THE LOOP: THE PROOFS
(Linear PEB-1181). scheduler/whole4_jp.lean's statements.

## What a step of the joined system does to the lists

`jq_step`: across one step of a CPU of the loop or of a lender, in
that party's own pcs and locals, the lists (`JQAt`) are the lists
before, but that

    a CPU at 173             pops the head of list `pi`, its `next`
    a CPU at an enqueue's    links its `et` at the tail of list
    link (65, 69, 125,       `ei`; `et` was on no list
    129, 262, 266)
    a lender at 118, 120     unlinks its `t` from list `i`, from
                             anywhere in it
    a lender at 130, 134     links its `t` at the tail of list `i`;
                             `t` was on no list

It is read across the relation to runqueue3's program
(scheduler/whole4_lj.lean, `rel_jreach`): a lender's step is one
step of that program by the lender's seat, a CPU's step inside its
pick or one of its three enqueues is one step of it by the CPU's
seat, in step with the CPU at a fixed offset and under a renaming
of locals (scheduler/whole4_lc.lean's `R_pick`, `R_arrive`,
`R_drain`, `R_yield`), and scheduler/runqueue3_qstep.lean's
`q_step` says what such a step does. Every other step of a CPU
writes no head word and no link word (decided over the 284).
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-! ## The lists across a step -/

theorem JQAt.unique {x : Joint n m} {i : Nat} {L L' : List Nat} (h : JQAt x i L)
    (h' : JQAt x i L') : L = L' :=
  Chain.unique (R := JNxt x) (fun _ _ _ a b => a.symm.trans b) h h'

/-- What one step of a party does to the lists, in its own pcs and
locals. -/
def JQStep (x : Joint n m) (Q Q' : Nat → List Nat) : Fin n ⊕ Fin m → Prop
  | .inl k =>
    ((x.p.cpu k).pc = 173 →
      Q ((x.p.cpu k).l "pi") = (x.p.cpu k).l "next" :: Q' ((x.p.cpu k).l "pi") ∧
      ∀ i, i ≠ (x.p.cpu k).l "pi" → Q' i = Q i) ∧
    (enqLinkP (x.p.cpu k).pc →
      Q' ((x.p.cpu k).l "ei") = Q ((x.p.cpu k).l "ei") ++ [(x.p.cpu k).l "et"] ∧
      (∀ i, (x.p.cpu k).l "et" ∉ Q i) ∧ ∀ i, i ≠ (x.p.cpu k).l "ei" → Q' i = Q i) ∧
    ((x.p.cpu k).pc ≠ 173 → ¬ enqLinkP (x.p.cpu k).pc → ∀ i, Q' i = Q i)
  | .inr j =>
    (((x.ag j).pc = 118 ∨ (x.ag j).pc = 120) →
      (∃ l1 l2, Q ((x.ag j).l "i") = l1 ++ (x.ag j).l "t" :: l2 ∧
        Q' ((x.ag j).l "i") = l1 ++ l2) ∧
      ∀ i, i ≠ (x.ag j).l "i" → Q' i = Q i) ∧
    (lenderLinkP (x.ag j).pc →
      Q' ((x.ag j).l "i") = Q ((x.ag j).l "i") ++ [(x.ag j).l "t"] ∧
      (∀ i, (x.ag j).l "t" ∉ Q i) ∧ ∀ i, i ≠ (x.ag j).l "i" → Q' i = Q i) ∧
    ((x.ag j).pc ≠ 118 → (x.ag j).pc ≠ 120 → ¬ lenderLinkP (x.ag j).pc → ∀ i, Q' i = Q i)

/-- The loop's instructions that write a head word or a link word. -/
private def jlistPcs : List Nat := [61, 65, 69, 121, 125, 129, 173, 258, 262, 266]

private theorem jquiet_tbl : allPcs prog 284 jlistPcs.contains
    (fun _ i => i.keepsW "qhead" && i.keepsW "qnext") = true := by decide +kernel

/-- The related state's lists are the joined system's. -/
private theorem lists_of_rel {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)}
    (hR : R Wk x S) {Q : Nat → List Nat} (hQ : ∀ i, JQAt x i (Q i)) : RunQueue3.Lists S Q := by
  intro i
  have eh : S.g "qhead" i = x.p.g "qhead" i := rel_word hR (by decide) (by decide) i
  rw [eh]
  exact (hQ i).congr_on (fun a _ b => by
    show x.p.g "qnext" a = b ↔ S.g "qnext" a = b
    rw [rel_word hR (by decide) (by decide) a])

/-- A step that is one step of runqueue3's program by a seat: what
it does to the joined system's lists, in the seat's pc and locals. -/
private theorem seat_qstep {Wk : Nat → Prop} {x y : Joint n m} {S : Sys (Seats n m)}
    (inv : RunQueue3.InvL S) (hR : R Wk x S) (c : Fin (Seats n m)) (v : Nat)
    (hR' : R Wk y (step RunQueue3.prog S c v)) {Q Q' : Nat → List Nat}
    (hQ : ∀ i, JQAt x i (Q i)) (hQ' : ∀ i, JQAt y i (Q' i)) :
    RunQueue3.QStep (S.cpu c) Q Q' := by
  obtain ⟨Q0, hQ0⟩ := inv.q
  have e : Q0 = Q := funext fun i => RunQueue3.Lists.unique hQ0.chain (lists_of_rel hR hQ) i
  subst e
  exact RunQueue3.q_step S c v inv hQ0 (lists_of_rel hR' hQ')

set_option maxHeartbeats 1600000 in
/-- **What a step of the joined system does to the lists.** -/
theorem jq_step (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    (b : Fin n ⊕ Fin m) (v : Nat) {Q Q' : Nat → List Nat} (hQ : ∀ i, JQAt x i (Q i))
    (hQ' : ∀ i, JQAt (jact x b v) i (Q' i)) : JQStep x Q Q' b := by
  obtain ⟨L, S, jw, mem5, inv, hR⟩ := rel_jreach hn hr
  cases b with
  | inr j =>
    have hl := lpath_pc (lpath_reach hr j)
    simp only [lenderPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨e1, e2, e3, _, _⟩ := lseat_eq hR j
    show (_ ∧ _ ∧ _)
    unfold lenderLinkP
    by_cases hret : (x.ag j).pc = LRET
    · have same : ∀ i, Q' i = Q i := fun i => by
        have h' : JQAt x i (Q' i) := by
          have := hQ' i; simp only [jact, hret, ↓reduceIte] at this; exact this
        exact h'.unique (hQ i)
      unfold LRET at hret
      exact ⟨fun h => by omega, fun h => by omega, fun _ _ _ => same⟩
    · have hQ'' : ∀ i, JQAt (lstep x j v) i (Q' i) := fun i => by
        have := hQ' i; simp only [jact, hret, ↓reduceIte] at this; exact this
      obtain ⟨_, hR'⟩ := R_lstep hr inv hR j v
      obtain ⟨o, h39, hun, hln, hno⟩ := seat_qstep inv hR (seatL j) v hR' hQ hQ''
      rw [e1, e2, e3] at *
      refine ⟨fun h => ⟨hun h, o⟩, fun h => ?_, fun a b c i => ?_⟩
      · obtain ⟨p1, p2⟩ := hln (by omega)
        exact ⟨p1, p2, o⟩
      · by_cases ei : i = (x.ag j).l "i"
        · rw [ei]; exact hno (by omega)
        · exact o i ei
  | inl k =>
    have hQ'' : ∀ i, JQAt ({ x with p := step prog x.p k v } : Joint n m) i (Q' i) := hQ'
    show (_ ∧ _ ∧ _)
    unfold enqLinkP
    by_cases hm : (x.p.cpu k).pc ∈ jlistPcs
    · simp only [jlistPcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      by_cases hpk : 153 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 181
      · obtain ⟨c, hpc, hcorr, _, hR'⟩ := R_pick hn hr inv hR k v hpk
        obtain ⟨o, h39, hun, hln, hno⟩ := seat_qstep inv hR c v hR' hQ hQ''
        have et : (S.cpu c).l "t" = (x.p.cpu k).l "next" := (corrP hcorr).1
        have ei : (S.cpu c).l "i" = (x.p.cpu k).l "pi" := (hcorr "i" (by decide)).symm
        rw [et, ei] at h39
        rw [ei] at o
        refine ⟨fun h => ⟨h39 (by omega), o⟩, fun h => by omega, fun a _ => by omega⟩
      · have enq : ∃ c : Fin (Seats n m), ((((S.cpu c).pc = 178 ∨ (S.cpu c).pc = 182) ∧
              ((x.p.cpu k).pc = 65 ∨ (x.p.cpu k).pc = 69 ∨ (x.p.cpu k).pc = 125 ∨
                (x.p.cpu k).pc = 129 ∨ (x.p.cpu k).pc = 262 ∨ (x.p.cpu k).pc = 266)) ∨
            ((S.cpu c).pc ≠ 39 ∧ (S.cpu c).pc ≠ 118 ∧ (S.cpu c).pc ≠ 120 ∧ (S.cpu c).pc ≠ 130 ∧
              (S.cpu c).pc ≠ 134 ∧ (S.cpu c).pc ≠ 178 ∧ (S.cpu c).pc ≠ 182 ∧
              ((x.p.cpu k).pc = 61 ∨ (x.p.cpu k).pc = 121 ∨ (x.p.cpu k).pc = 258))) ∧
            Corr enqueueLocal EV (x.p.cpu k) (S.cpu c) ∧
            R (WkOf x L) ({ x with p := step prog x.p k v } : Joint n m)
              (step RunQueue3.prog S c v) := by
          by_cases ha : 40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 72
          · obtain ⟨c, hpc, hcorr, _, hR'⟩ := R_arrive hn hr inv hR k v ha
            exact ⟨c, by omega, hcorr, hR'⟩
          · by_cases hd : 100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 132
            · obtain ⟨c, hpc, hcorr, _, hR'⟩ := R_drain hn hr inv hR k v hd
              exact ⟨c, by omega, hcorr, hR'⟩
            · obtain ⟨c, hpc, hcorr, _, hR'⟩ := R_yield hn hr inv hR k v (by omega)
              exact ⟨c, by omega, hcorr, hR'⟩
        obtain ⟨c, hpc, hcorr, hR'⟩ := enq
        obtain ⟨o, h39, hun, hln, hno⟩ := seat_qstep inv hR c v hR' hQ hQ''
        obtain ⟨et, ei⟩ := corrE hcorr
        rw [et, ei] at hln
        rw [ei] at o hno
        refine ⟨fun h => by omega, fun h => ?_, fun a b i => ?_⟩
        · obtain ⟨p1, p2⟩ := hln (by omega)
          exact ⟨p1, p2, o⟩
        · by_cases e : i = (x.p.cpu k).l "ei"
          · rw [e]; exact hno (by omega)
          · exact o i e
    · have same : ∀ i, Q' i = Q i := fun i => by
        refine (hQ'' i).unique ?_
        by_cases bound : (x.p.cpu k).pc < 284
        · obtain ⟨ins, hi, chk⟩ := allPcs_get jquiet_tbl bound (by simpa using hm)
          simp only [Bool.and_eq_true] at chk
          have eh : (step prog x.p k v).g "qhead" i = x.p.g "qhead" i :=
            step_keepsW (fun i' h' => by rw [hi] at h'; cases h'; exact chk.1) i
          show Chain _ ((step prog x.p k v).g "qhead" i) (Q i)
          rw [eh]
          exact (hQ i).congr_on (fun a _ b => by
            show x.p.g "qnext" a = b ↔ (step prog x.p k v).g "qnext" a = b
            rw [step_keepsW (fun i' h' => by rw [hi] at h'; cases h'; exact chk.2) a])
        · have endPC : prog[(x.p.cpu k).pc]? = none :=
            List.getElem?_eq_none (by rw [prog_length]; omega)
          show JQAt ({ x with p := step prog x.p k v } : Joint n m) i (Q i)
          rw [step_none endPC]; exact hQ i
      simp only [jlistPcs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      exact ⟨fun h => by omega, fun h => by omega, fun _ _ => same⟩

/-- info: 'Scheduler.Whole4.jq_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jq_step

end Scheduler.Whole4
