-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jp
import scheduler.whole4_lm
import scheduler.runqueue3_qstep
import scheduler.whole4_jv
import scheduler.whole4_jo

/-!
# scheduler/whole4_jk.lean

THE BOUND BY LEVEL, WITH LENDERS BESIDE THE LOOP: THE PROOFS
(Linear PEB-1181). scheduler/whole4_jp.lean's statements, of
scheduler/whole4_la.lean's joined system at no more than NCPU = 4
CPUs, NWORK = 8 worker threads, NPRIO = 4 levels a queue, any
number of lenders, under sequential consistency:

    joint_prio_bounded      B1: the bound of one stay on one list
    joint_prio_bounded_top  B2: at the top, with no budget
    joint_prio_fair         B3: under a fair schedule
    joint_leaves            B4: a thread leaves a list only by a
                            pick's pop of it or a lender's unlink
    joint_move_differs      B5: a lender goes on to its unlink
                            only if the level it computed is not
                            the thread's `qlv` at its test
    lent_is_list            L0: outside the windows a queued
                            thread is on its lent level's list

What they do not say is whole4_jp.lean's list, and first: NO BOUND
ON A THREAD'S TOTAL WAIT ACROSS REQUEUES.

## How

`jq_step` (below) says what a step does to the lists. From it,
`jahead_step`: while the thread stays on its list, `d`'s pop from
that list or a better one lowers the count ahead; no step that is
not a link into a better list raises it; and no step raises it by
more than 1. The ranking (`jprio_ranked`) is
scheduler/whole4_prio.lean's with lenders: the count ahead, the
budget left and the pop's flag, each worth a claim's bound and
one, and the claim's own ranking (scheduler/whole4_jv.lean's
`JLMeas`), which starts again at each claim.

B4 is `jq_step` read for one thread. B5 is one branch of a
lender's listing and runqueue3's invariant at it. L0 is
scheduler/whole4_lq.lean's S2 with scheduler/whole4_jo.lean's
`joint_lent_queued`.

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

/-! ## The count ahead across a change of the lists -/

theorem pos_erase_le {τ t : Nat} (h : t ≠ τ) (l2 : List Nat) :
    ∀ l1 : List Nat, pos τ (l1 ++ l2) ≤ pos τ (l1 ++ t :: l2)
  | [] => by simp [pos, h]
  | y :: l1 => by
    by_cases e : y = τ
    · simp [pos, e]
    · simp [pos, e, pos_erase_le h l2 l1]

theorem aboveLen_le {Q Q' : Nat → List Nat} {q : Nat} :
    ∀ m, (∀ j, j < m → (Q' (q * 4 + j)).length ≤ (Q (q * 4 + j)).length) →
      aboveLen Q' q m ≤ aboveLen Q q m
  | 0, _ => Nat.le_refl _
  | m + 1, h => by
    have := aboveLen_le m (fun j hj => h j (by omega))
    have := h m (by omega)
    simp only [aboveLen]; omega

theorem aboveLen_le_succ {Q Q' : Nat → List Nat} {q : Nat} (i0 : Nat)
    (h0 : (Q' i0).length ≤ (Q i0).length + 1) :
    ∀ m, (∀ j, j < m → q * 4 + j ≠ i0 → (Q' (q * 4 + j)).length ≤ (Q (q * 4 + j)).length) →
      aboveLen Q' q m ≤ aboveLen Q q m + 1
  | 0, _ => Nat.le_succ _
  | m + 1, h => by
    simp only [aboveLen]
    by_cases e : q * 4 + m = i0
    · have := aboveLen_le (Q := Q) (Q' := Q') (q := q) m (fun j hj => h j (by omega) (by omega))
      rw [e]; omega
    · have := aboveLen_le_succ i0 h0 m (fun j hj hne => h j (by omega) hne)
      have := h m (by omega) e
      omega

theorem aboveLen_succ_le {Q Q' : Nat → List Nat} {q j0 : Nat}
    (h0 : (Q' (q * 4 + j0)).length + 1 ≤ (Q (q * 4 + j0)).length) :
    ∀ m, j0 < m → (∀ j, j < m → (Q' (q * 4 + j)).length ≤ (Q (q * 4 + j)).length) →
      aboveLen Q' q m + 1 ≤ aboveLen Q q m
  | 0, hj, _ => by omega
  | m + 1, hj, h => by
    simp only [aboveLen]
    have hle := aboveLen_le (Q := Q) (Q' := Q') (q := q) m (fun j hj' => h j (by omega))
    by_cases e : j0 = m
    · subst e; omega
    · have := aboveLen_succ_le h0 m (by omega) (fun j hj' => h j (by omega))
      have := h m (by omega)
      omega

section ahead
variable {Q Q' : Nat → List Nat} {d : Fin n} {pin : Bool} {lvl τ : Nat}

/-- No better list is longer and τ no further back: no more ahead. -/
theorem ahead_le_of
    (hp : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)))
    (hl : ∀ i, higherIdx d pin lvl i → (Q' i).length ≤ (Q i).length) :
    ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ := by
  have h1 := aboveLen_le (Q := Q) (Q' := Q') (q := qOf d pin) lvl
    (fun j hj => hl _ (Or.inl ⟨j, hj, rfl⟩))
  unfold ahead
  cases pin with
  | true => simp only [↓reduceIte]; omega
  | false =>
    have h2 := aboveLen_le (Q := Q) (Q' := Q') (q := d.val + 8) 4
      (fun j hj => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩))
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- One list longer by one at most: one more ahead at most. -/
theorem ahead_le_succ_of (hlvl : lvl < 4)
    (hp : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl))) (i0 : Nat)
    (h0 : (Q' i0).length ≤ (Q i0).length + 1)
    (hl : ∀ i, higherIdx d pin lvl i → i ≠ i0 → (Q' i).length ≤ (Q i).length) :
    ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ + 1 := by
  unfold ahead
  cases pin with
  | true =>
    have h1 := aboveLen_le_succ (Q := Q) (Q' := Q') (q := qOf d true) i0 h0 lvl
      (fun j hj hne => hl _ (Or.inl ⟨j, hj, rfl⟩) hne)
    simp only [↓reduceIte]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases e : ∃ j, j < lvl ∧ i0 = qOf d false * 4 + j
    · obtain ⟨j0, hj0, e0⟩ := e
      have h1 := aboveLen_le_succ (Q := Q) (Q' := Q') (q := qOf d false) i0 h0 lvl
        (fun j hj hne => hl _ (Or.inl ⟨j, hj, rfl⟩) hne)
      have h2 := aboveLen_le (Q := Q) (Q' := Q') (q := d.val + 8) 4
        (fun j hj => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩) (by simp only [qOf] at e0; simp at e0; omega))
      omega
    · have h1 := aboveLen_le (Q := Q) (Q' := Q') (q := qOf d false) lvl
        (fun j hj => hl _ (Or.inl ⟨j, hj, rfl⟩) (fun e' => e ⟨j, hj, e'.symm⟩))
      have h2 := aboveLen_le_succ (Q := Q) (Q' := Q') (q := d.val + 8) i0 h0 4
        (fun j hj hne => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩) hne)
      omega

/-- τ one place forward: one fewer ahead. -/
theorem ahead_succ_le_pos
    (hp : pos τ (Q' (qOf d pin * 4 + lvl)) + 1 ≤ pos τ (Q (qOf d pin * 4 + lvl)))
    (hl : ∀ i, higherIdx d pin lvl i → (Q' i).length ≤ (Q i).length) :
    ahead Q' d pin lvl τ + 1 ≤ ahead Q d pin lvl τ := by
  have h1 := aboveLen_le (Q := Q) (Q' := Q') (q := qOf d pin) lvl
    (fun j hj => hl _ (Or.inl ⟨j, hj, rfl⟩))
  unfold ahead
  cases pin with
  | true => simp only [↓reduceIte]; omega
  | false =>
    have h2 := aboveLen_le (Q := Q) (Q' := Q') (q := d.val + 8) 4
      (fun j hj => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩))
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- A better list one shorter: one fewer ahead. -/
theorem ahead_succ_le_hi
    (hp : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)))
    (hl : ∀ i, higherIdx d pin lvl i → (Q' i).length ≤ (Q i).length) {i0 : Nat}
    (hi : higherIdx d pin lvl i0) (h0 : (Q' i0).length + 1 ≤ (Q i0).length) :
    ahead Q' d pin lvl τ + 1 ≤ ahead Q d pin lvl τ := by
  unfold ahead
  rcases hi with ⟨j0, hj0, e0⟩ | ⟨hpf, j0, hj0, e0⟩
  · subst e0
    have h1 := aboveLen_succ_le (Q := Q) (Q' := Q') (q := qOf d pin) h0 lvl hj0
      (fun j hj => hl _ (Or.inl ⟨j, hj, rfl⟩))
    cases pin with
    | true => simp only [↓reduceIte]; omega
    | false =>
      have h2 := aboveLen_le (Q := Q) (Q' := Q') (q := d.val + 8) 4
        (fun j hj => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩))
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · subst hpf; subst e0
    have h1 := aboveLen_le (Q := Q) (Q' := Q') (q := qOf d false) lvl
      (fun j hj => hl _ (Or.inl ⟨j, hj, rfl⟩))
    have h2 := aboveLen_succ_le (Q := Q) (Q' := Q') (q := d.val + 8) h0 4 hj0
      (fun j hj => hl _ (Or.inr ⟨rfl, j, hj, rfl⟩))
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

end ahead

/-! ## The count ahead across a step of the joined system -/

set_option maxHeartbeats 1600000 in
/-- While τ stays on its list: the pop of a CPU from that list or a
better one lowers the count ahead; no step that is not a link into
a better list raises it; and no step raises it by more than 1. -/
theorem jahead_step (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    (b : Fin n ⊕ Fin m) (v : Nat) {Q Q' : Nat → List Nat} (hQ : ∀ i, JQAt x i (Q i))
    (hQ' : ∀ i, JQAt (jact x b v) i (Q' i)) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) (hτ : τ ∈ Q (qOf d pin * 4 + lvl)) (hτ' : τ ∈ Q' (qOf d pin * 4 + lvl)) :
    (∀ k, b = .inl k → (x.p.cpu k).pc = 173 →
      ((x.p.cpu k).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((x.p.cpu k).l "pi")) →
      ahead Q' d pin lvl τ + 1 ≤ ahead Q d pin lvl τ) ∧
    (¬ jHigherLink d pin lvl x b → ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ) ∧
    ahead Q' d pin lvl τ ≤ ahead Q d pin lvl τ + 1 := by
  have hnd : ∀ i, (Q i).Nodup := fun i => by
    obtain ⟨Q0, hl, _⟩ := queues_sound hn hr
    have : Q0 i = Q i := JQAt.unique (hl.1 i) (hQ i)
    rw [← this]; exact hl.2.1 i
  have hs := jq_step hn hr b v hQ hQ'
  cases b with
  | inl k =>
    obtain ⟨hpop, hlink, hsame⟩ := hs
    by_cases h173 : (x.p.cpu k).pc = 173
    · obtain ⟨hp, ho⟩ := hpop h173
      have hlen : ∀ i, (Q' i).length ≤ (Q i).length := fun i => by
        by_cases e : i = (x.p.cpu k).l "pi"
        · rw [e, hp]; simp
        · rw [ho i e]; exact Nat.le_refl _
      have hpos : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)) ∧
          ((x.p.cpu k).l "pi" = qOf d pin * 4 + lvl →
            pos τ (Q' (qOf d pin * 4 + lvl)) + 1 ≤ pos τ (Q (qOf d pin * 4 + lvl))) := by
        by_cases e : (x.p.cpu k).l "pi" = qOf d pin * 4 + lvl
        · have hp' : Q (qOf d pin * 4 + lvl) =
              (x.p.cpu k).l "next" :: Q' (qOf d pin * 4 + lvl) := by rw [← e]; exact hp
          have hne : (x.p.cpu k).l "next" ≠ τ := by
            intro e'
            have := hnd (qOf d pin * 4 + lvl)
            rw [hp', e'] at this
            exact (List.nodup_cons.1 this).1 hτ'
          have : pos τ (Q (qOf d pin * 4 + lvl)) = pos τ (Q' (qOf d pin * 4 + lvl)) + 1 := by
            rw [hp', pos_cons hne]
          exact ⟨by omega, fun _ => by omega⟩
        · rw [ho _ (Ne.symm e)]; exact ⟨Nat.le_refl _, fun h => absurd h e⟩
      refine ⟨fun k' hk' _ htar => ?_, fun _ => ahead_le_of hpos.1 (fun i _ => hlen i),
        Nat.le_succ_of_le (ahead_le_of hpos.1 (fun i _ => hlen i))⟩
      cases hk'
      rcases htar with e | hhi
      · exact ahead_succ_le_pos (hpos.2 e) (fun i _ => hlen i)
      · exact ahead_succ_le_hi hpos.1 (fun i _ => hlen i) hhi (by rw [hp]; simp)
    · by_cases hl : enqLinkP (x.p.cpu k).pc
      · obtain ⟨happ, _, ho⟩ := hlink hl
        have hpos : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)) := by
          by_cases e : (x.p.cpu k).l "ei" = qOf d pin * 4 + lvl
          · rw [e] at happ
            rw [happ, pos_append _ hτ]; exact Nat.le_refl _
          · rw [ho _ (Ne.symm e)]; exact Nat.le_refl _
        have h0 : (Q' ((x.p.cpu k).l "ei")).length ≤ (Q ((x.p.cpu k).l "ei")).length + 1 := by
          rw [happ]; simp
        have hoth : ∀ i, i ≠ (x.p.cpu k).l "ei" → (Q' i).length ≤ (Q i).length :=
          fun i e => by rw [ho i e]; exact Nat.le_refl _
        refine ⟨fun k' hk' hp _ => ?_, fun hno => ?_,
          ahead_le_succ_of hlvl hpos _ h0 (fun i _ e => hoth i e)⟩
        · cases hk'; exact absurd hp h173
        · refine ahead_le_of hpos (fun i hi => ?_)
          by_cases e : i = (x.p.cpu k).l "ei"
          · exact absurd ⟨hl, e ▸ hi⟩ hno
          · exact hoth i e
      · have e : Q' = Q := funext (hsame h173 hl)
        rw [e]
        exact ⟨fun k' hk' hp _ => by cases hk'; exact absurd hp h173, fun _ => Nat.le_refl _,
          Nat.le_succ _⟩
  | inr j =>
    obtain ⟨hun, hlink, hsame⟩ := hs
    refine ⟨fun k hk => (by cases hk), ?_⟩
    by_cases hu : (x.ag j).pc = 118 ∨ (x.ag j).pc = 120
    · obtain ⟨⟨l1, l2, e, e'⟩, ho⟩ := hun hu
      have hlen : ∀ i, (Q' i).length ≤ (Q i).length := fun i => by
        by_cases ei : i = (x.ag j).l "i"
        · rw [ei, e, e']; simp
        · rw [ho i ei]; exact Nat.le_refl _
      have hpos : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)) := by
        by_cases ei : (x.ag j).l "i" = qOf d pin * 4 + lvl
        · rw [ei] at e e'
          have hne : (x.ag j).l "t" ≠ τ := by
            intro et
            have := hnd (qOf d pin * 4 + lvl)
            rw [e, et] at this
            rw [e'] at hτ'
            exact RunQueue3.nodup_mid_notin this hτ'
          rw [e, e']; exact pos_erase_le hne l2 l1
        · rw [ho _ (Ne.symm ei)]; exact Nat.le_refl _
      exact ⟨fun _ => ahead_le_of hpos (fun i _ => hlen i),
        Nat.le_succ_of_le (ahead_le_of hpos (fun i _ => hlen i))⟩
    · by_cases hl : lenderLinkP (x.ag j).pc
      · obtain ⟨happ, _, ho⟩ := hlink hl
        have hpos : pos τ (Q' (qOf d pin * 4 + lvl)) ≤ pos τ (Q (qOf d pin * 4 + lvl)) := by
          by_cases e : (x.ag j).l "i" = qOf d pin * 4 + lvl
          · rw [e] at happ
            rw [happ, pos_append _ hτ]; exact Nat.le_refl _
          · rw [ho _ (Ne.symm e)]; exact Nat.le_refl _
        have h0 : (Q' ((x.ag j).l "i")).length ≤ (Q ((x.ag j).l "i")).length + 1 := by
          rw [happ]; simp
        have hoth : ∀ i, i ≠ (x.ag j).l "i" → (Q' i).length ≤ (Q i).length :=
          fun i e => by rw [ho i e]; exact Nat.le_refl _
        refine ⟨fun hno => ?_, ahead_le_succ_of hlvl hpos _ h0 (fun i _ e => hoth i e)⟩
        refine ahead_le_of hpos (fun i hi => ?_)
        by_cases e : i = (x.ag j).l "i"
        · exact absurd ⟨hl, e ▸ hi⟩ hno
        · exact hoth i e
      · have e : Q' = Q := funext (hsame (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) hl)
        rw [e]
        exact ⟨fun _ => Nat.le_refl _, Nat.le_succ _⟩

/-! ## The ranking -/

/-- A run the budgeted discipline allows is one `jsched TS` allows. -/
theorem jschedPrio_preach {TS : Nat} {d : Fin n} {pin : Bool} {lvl : Nat}
    {c0 c : Clock n × Nat} {x : Joint n m}
    (hr : Actors.PReach jact (jschedPrio TS d pin lvl) c0 (jinit n m) c x) :
    Actors.PReach jact (jsched TS) c0.1 (jinit n m) c.1 x := by
  induction hr with
  | refl => exact .refl
  | next a v _ hok hnx ih => exact ih.next a v hok.1 hnx.1

theorem JQAt.head_ne_zero {x : Joint n m} {i τ : Nat} {L : List Nat} (h : JQAt x i L)
    (hm : τ ∈ L) : x.p.g "qhead" i ≠ 0 := fun h0 => by
  unfold JQAt at h; rw [h0] at h; rw [h.zero] at hm; simp at hm

/-- At `d`'s pop in its queue's round, τ on (qOf d pin, lvl): the
pop is from that list or from a strictly better one. -/
theorem jprio_pop (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    {Q : Nat → List Nat} (hQ : ∀ i, JQAt x i (Q i)) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hpk : PickOK (x.p.cpu d)) (hτ : τ ∈ Q (qOf d pin * 4 + lvl))
    (hp : (x.p.cpu d).pc = 173) (hA : willClaim pin (x.p.cpu d)) :
    (x.p.cpu d).l "pi" = qOf d pin * 4 + lvl ∨ higherIdx d pin lvl ((x.p.cpu d).l "pi") := by
  have hid := jid_reach hr d
  obtain ⟨hnz, hl4, hhd, hemp⟩ := joint_pick_best hn d x hr hp
  have hf := (jqfacts hn hr).fnd d (Or.inr (Or.inr hp))
  have hpi : (x.p.cpu d).l "pi" = (x.p.cpu d).l "q" * 4 + (x.p.cpu d).l "lvl" := hf.2.2.2.1
  have hq0 := hpk.q0 (by omega)
  have hq1 := hpk.q1 (Or.inl (by omega))
  have hne : x.p.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := (hQ _).head_ne_zero hτ
  unfold willClaim at hA
  rcases hA with hA | ⟨-, -, -, hA⟩
  · omega
  · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · subst h1
      have hql : (x.p.cpu d).l "q" = qOf d true := by rw [hq0 (Or.inr h2), hid]; rfl
      have hle : (x.p.cpu d).l "lvl" ≤ lvl := by
        refine Classical.byContradiction fun hgt => hne ?_
        rw [← hql]; exact hemp lvl (by omega)
      by_cases e : (x.p.cpu d).l "lvl" = lvl
      · exact Or.inl (by rw [hpi, hql, e])
      · exact Or.inr (Or.inl ⟨(x.p.cpu d).l "lvl", by omega, by rw [hpi, hql]⟩)
    · subst h1
      rcases h2 with h2 | ⟨h2, -⟩
      · have hql : (x.p.cpu d).l "q" = d.val + 8 := by rw [hq0 (Or.inr h2), hid]
        exact Or.inr (Or.inr ⟨rfl, (x.p.cpu d).l "lvl", hl4, by rw [hpi, hql]⟩)
      · have hql : (x.p.cpu d).l "q" = qOf d false := by rw [hq1 h2, hid]; rfl
        have hle : (x.p.cpu d).l "lvl" ≤ lvl := by
          refine Classical.byContradiction fun hgt => hne ?_
          rw [← hql]; exact hemp lvl (by omega)
        by_cases e : (x.p.cpu d).l "lvl" = lvl
        · exact Or.inl (by rw [hpi, hql, e])
        · exact Or.inr (Or.inl ⟨(x.p.cpu d).l "lvl", by omega, by rw [hpi, hql]⟩)

/-- The product ranking: the count ahead, the budget left and the
pop's flag, each worth a claim's bound and one; and the claim's own
ranking. -/
def JPMeas (TS : Nat) (d : Fin n) (pin : Bool) (lvl τ : Nat) (c : Clock n × Nat)
    (x : Joint n m) (r : Nat) : Prop :=
  ∃ Q r0, (∀ i, JQAt x i (Q i)) ∧ JLMeas TS d pin c.1 x r0 ∧ r0 ≤ LIVE_MAX_L (n + m) TS ∧
    r = (ahead Q d pin lvl τ + c.2 + popFlag pin (x.p.cpu d)) * (LIVE_MAX_L (n + m) TS + 1) + r0

set_option maxHeartbeats 1600000 in
/-- The ranking is one, on the schedules the budgeted discipline
allows. -/
theorem jprio_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n × Nat)
    (d : Fin n) (pin : Bool) (lvl τ : Nat) (hlvl : lvl < 4) :
    Actors.PRanked jact (jschedPrio TS d pin lvl) c0 (jinit n m)
      (JPrioQueued d pin lvl τ) (JAw d) (JPMeas TS d pin lvl τ) where
  pos := fun _ _ ⟨_, r0, _, hm, _, e⟩ => by
    have := jlmeas_pos hm; omega
  step := by
    intro c c' x r a v hr hP hm hok hnx hP'
    obtain ⟨Q, r0, hQ, hlm, hle, e⟩ := hm
    obtain ⟨Q1, hQ1, hτ1⟩ := hP
    obtain ⟨Q', hQ', hτ'⟩ := hP'
    have hτ : τ ∈ Q (qOf d pin * 4 + lvl) := by
      rw [(hQ _).unique (hQ1 _)]; exact hτ1
    have hR : JReach x := hlm.1
    have hR' : JReach (jact x a v) := jact_reach hR a v
    have hB : Busy (qOf d pin) x.p := ⟨lvl, hlvl, (hQ _).head_ne_zero hτ⟩
    have hrS := jschedPrio_preach hr
    have hpk := jpick_reach hn hrS d
    obtain ⟨hA1, hA2, hA3⟩ := jahead_step hn hR a v hQ hQ' d pin lvl τ hlvl hτ hτ'
    have hbud : ahead Q' d pin lvl τ + c'.2 ≤ ahead Q d pin lvl τ + c.2 ∧
        (a = .inl d → (x.p.cpu d).pc = 173 → willClaim pin (x.p.cpu d) →
          ahead Q' d pin lvl τ + c'.2 + 1 ≤ ahead Q d pin lvl τ + c.2) := by
      by_cases hh : jHigherLink d pin lvl x a
      · have h1 := hnx.2.1 hh
        refine ⟨by omega, fun had hp _ => ?_⟩
        subst had
        have : enqLinkP (x.p.cpu d).pc := hh.1
        unfold enqLinkP at this; omega
      · have h1 := hnx.2.2 hh
        have h2 := hA2 hh
        refine ⟨by omega, fun had hp hA => ?_⟩
        have := hA1 d had hp (jprio_pop hn hR hQ d pin lvl τ hpk hτ hp hA)
        omega
    rcases jlmeas_step hn hrS a v hok.1 hnx.1 hB hlm with ⟨had, h180, hA, hc⟩ | ⟨r1, hlm1, hr1, hrlt⟩
    · -- `d` claims: the flag falls and the claim's ranking starts again
      subst had
      have hc' : ((step prog x.p d v).cpu d).pc = 181 ∧ ((step prog x.p d v).cpu d).l "next" ≠ 0 :=
        hc
      have hnz : (x.p.cpu d).l "next" ≠ 0 := by
        have : ((step prog x.p d v).cpu d).l "next" = (x.p.cpu d).l "next" := by
          step_simp h180 prog_eq with [progL]; simp [upd_same]
        rw [← this]; exact hc'.2
      have hf1 : popFlag pin (x.p.cpu d) = 1 := by simp [popFlag, h180, hnz, hA]
      have hf0 : popFlag pin ((jact x (.inl d) v).p.cpu d) = 0 := by
        show popFlag pin ((step prog x.p d v).cpu d) = 0
        simp [popFlag, hc'.1]
      obtain ⟨r1, hlm1, hle1, -⟩ := jlmeas_reach hn d pin TS c'.1 hR'
      have hpos := jlmeas_pos hlm
      refine ⟨(ahead Q' d pin lvl τ + c'.2 + popFlag pin ((jact x (.inl d) v).p.cpu d)) *
          (LIVE_MAX_L (n + m) TS + 1) + r1, ⟨Q', r1, hQ', hlm1, hle1, rfl⟩, ?_, fun _ => ?_⟩
      all_goals
        have := hbud.1
        rw [hf1] at e
        rw [hf0]
        have hmul : (ahead Q' d pin lvl τ + c'.2 + 0) * (LIVE_MAX_L (n + m) TS + 1) +
            (LIVE_MAX_L (n + m) TS + 1) ≤
            (ahead Q d pin lvl τ + c.2 + 1) * (LIVE_MAX_L (n + m) TS + 1) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    · -- any other step: the sum does not rise, the claim's ranking falls
      have hsum : ahead Q' d pin lvl τ + c'.2 + popFlag pin ((jact x a v).p.cpu d) ≤
          ahead Q d pin lvl τ + c.2 + popFlag pin (x.p.cpu d) := by
        by_cases had : a = .inl d
        · subst had
          have hfl := flag_le pin (x.p.cpu d)
          by_cases hf1 : popFlag pin ((step prog x.p d v).cpu d) = 1
          · have hf1' : popFlag pin ((jact x (.inl d) v).p.cpu d) = 1 := hf1
            rcases flag_own_of (jpc_lt hn hR d) (boot_jreach hR).2.2 v pin hf1 with ⟨hp, hA⟩ | hf0
            · have := hbud.2 rfl hp hA; omega
            · have := hbud.1; omega
          · have hf0 : popFlag pin ((jact x (.inl d) v).p.cpu d) = 0 := by
              have := flag_le pin ((step prog x.p d v).cpu d)
              show popFlag pin ((step prog x.p d v).cpu d) = 0
              omega
            have := hbud.1; omega
        · rw [jact_cpu_other v had]
          have := hbud.1; omega
      have hmul := Nat.mul_le_mul_right (LIVE_MAX_L (n + m) TS + 1) hsum
      exact ⟨(ahead Q' d pin lvl τ + c'.2 + popFlag pin ((jact x a v).p.cpu d)) *
          (LIVE_MAX_L (n + m) TS + 1) + r1, ⟨Q', r1, hQ', hlm1, by omega, rfl⟩, by omega,
        fun ha => by have := hrlt ha; omega⟩

/-! ## The theorems -/

/-- **B1, THE BOUND BY LEVEL, WITH LENDERS.** At most NCPU = 4 CPUs,
NWORK = 8 worker threads, NPRIO = 4 levels a queue, any number of
lenders, under sequential consistency: while τ stays on the list
(qOf d pin, lvl), those `d` waits on take at most
`PRIO_MAX_L (n + m) TS R A` steps, `R` the count ahead and `A` the
budget left. -/
theorem joint_prio_bounded : JointPrioBounded n m := by
  intro hn d pin lvl τ hlvl TS A0 A c0 c x hr Q hQ σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r0, hlm, hle, -⟩ := jlmeas_reach hn d pin TS c hR
  have hpm : JPMeas TS d pin lvl τ (c, A) x
      ((ahead Q d pin lvl τ + A + popFlag pin (x.p.cpu d)) * (LIVE_MAX_L (n + m) TS + 1) + r0) :=
    ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hb := (jprio_ranked hn TS (c0, A0) d pin lvl τ hlvl).bound hr hpm hd ha
  have hfl := flag_le pin (x.p.cpu d)
  have hmul : (ahead Q d pin lvl τ + A + popFlag pin (x.p.cpu d)) * (LIVE_MAX_L (n + m) TS + 1) +
      (LIVE_MAX_L (n + m) TS + 1) ≤ (ahead Q d pin lvl τ + A + 2) * (LIVE_MAX_L (n + m) TS + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold PRIO_MAX_L; omega

/-- info: 'Scheduler.Whole4.joint_prio_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_prio_bounded

theorem not_jHigherLink_top (d : Fin n) (x : Joint n m) (b : Fin n ⊕ Fin m) :
    ¬ jHigherLink d true 0 x b := by
  cases b with
  | inl k => exact fun h => not_higherIdx_top d _ h.2
  | inr j => exact fun h => not_higherIdx_top d _ h.2

theorem jpaced_top {TS : Nat} {d : Fin n} {c : Clock n} {x : Joint n m}
    {σ : Actors.Trace (Fin n ⊕ Fin m)} (hd : Actors.Paced jact (jsched TS) c x σ) :
    Actors.Paced jact (jschedPrio TS d true 0) (c, 0) x σ := by
  induction hd with
  | nil c x => exact .nil (c, 0) x
  | @cons c1 c2 x1 a v τ hok hnx _ ih =>
    have hno := not_jHigherLink_top d x1 a
    exact .cons (m' := (c2, 0)) ⟨hok, fun h => absurd h hno⟩
      ⟨hnx, fun h => absurd h hno, fun _ => rfl⟩ ih

theorem jpreach_top {TS : Nat} {d : Fin n} {c0 c : Clock n} {x : Joint n m}
    (hr : Actors.PReach jact (jsched TS) c0 (jinit n m) c x) :
    Actors.PReach jact (jschedPrio TS d true 0) (c0, 0) (jinit n m) (c, 0) x := by
  induction hr with
  | refl => exact .refl
  | @next c1 c2 x1 a v _ hok hnx ih =>
    have hno := not_jHigherLink_top d x1 a
    exact ih.next a v ⟨hok, fun h => absurd h hno⟩ ⟨hnx, fun h => absurd h hno, fun _ => rfl⟩

/-- **B2, AT THE TOP, NO BUDGET.** The same numbers. Unconditional
in the budget only: a lender's unlink of τ ends the stay. -/
theorem joint_prio_bounded_top : JointPrioBoundedTop n m := by
  intro hn d τ TS c0 c x hr Q hQ σ k hd ha
  have hb := joint_prio_bounded hn d true 0 τ (by omega) TS 0 0 c0 c x (jpreach_top hr) Q hQ σ k
    (jpaced_top hd) ha
  unfold PRIO_MAX_L ahead aboveLen qOf at hb
  simpa using hb

/-- info: 'Scheduler.Whole4.joint_prio_bounded_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_prio_bounded_top

/-- **B3, UNDER A SCHEDULER.** The same numbers. -/
theorem joint_prio_fair : JointPrioFair n m := by
  intro hn d pin lvl τ hlvl TS A0 A F c0 c x hr Q hQ hτ σ hd hF hlen
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r0, hlm, hle, -⟩ := jlmeas_reach hn d pin TS c hR
  have hpm : JPMeas TS d pin lvl τ (c, A) x
      ((ahead Q d pin lvl τ + A + popFlag pin (x.p.cpu d)) * (LIVE_MAX_L (n + m) TS + 1) + r0) :=
    ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hrle : (ahead Q d pin lvl τ + A + popFlag pin (x.p.cpu d)) * (LIVE_MAX_L (n + m) TS + 1) +
      r0 ≤ PRIO_MAX_L (n + m) TS (ahead Q d pin lvl τ) A := by
    have hfl := flag_le pin (x.p.cpu d)
    have hmul : (ahead Q d pin lvl τ + A + popFlag pin (x.p.cpu d)) *
        (LIVE_MAX_L (n + m) TS + 1) + (LIVE_MAX_L (n + m) TS + 1) ≤
        (ahead Q d pin lvl τ + A + 2) * (LIVE_MAX_L (n + m) TS + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold PRIO_MAX_L; omega
  exact (jprio_ranked hn TS (c0, A0) d pin lvl τ hlvl).fair_exit (jwaits hn .init d _) _ (c, A) x σ
    hr ⟨Q, hQ, hτ⟩ hpm hd hF (Nat.le_trans (Nat.mul_le_mul_left F hrle) hlen)

/-- info: 'Scheduler.Whole4.joint_prio_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_prio_fair

/-- **B4, A THREAD LEAVES A LIST ONLY BY A PICK'S POP OF IT OR BY A
LENDER'S UNLINK OF IT.** The same numbers. -/
theorem joint_leaves : JointLeaves n m := by
  intro hn x hr b v Q Q' hQ hQ' i τ hτ hτ'
  have hs := jq_step hn hr b v hQ hQ'
  cases b with
  | inl k =>
    obtain ⟨hpop, hlink, hsame⟩ := hs
    left
    by_cases h173 : (x.p.cpu k).pc = 173
    · obtain ⟨hp, ho⟩ := hpop h173
      have ei : (x.p.cpu k).l "pi" = i := by
        refine Classical.byContradiction fun hne => hτ' ?_
        rw [ho i (Ne.symm hne)]; exact hτ
      rw [← ei, hp] at hτ
      rw [← ei] at hτ'
      rcases List.mem_cons.1 hτ with e | h
      · exact ⟨k, rfl, h173, ei, e.symm⟩
      · exact absurd h hτ'
    · exfalso
      by_cases hl : enqLinkP (x.p.cpu k).pc
      · obtain ⟨happ, _, ho⟩ := hlink hl
        by_cases ei : i = (x.p.cpu k).l "ei"
        · rw [ei, happ] at hτ'; rw [ei] at hτ
          exact hτ' (List.mem_append_left _ hτ)
        · rw [ho i ei] at hτ'; exact hτ' hτ
      · rw [hsame h173 hl i] at hτ'; exact hτ' hτ
  | inr j =>
    obtain ⟨hun, hlink, hsame⟩ := hs
    right
    by_cases hu : (x.ag j).pc = 118 ∨ (x.ag j).pc = 120
    · obtain ⟨⟨l1, l2, e, e'⟩, ho⟩ := hun hu
      have ei : (x.ag j).l "i" = i := by
        refine Classical.byContradiction fun hne => hτ' ?_
        rw [ho i (Ne.symm hne)]; exact hτ
      rw [← ei, e] at hτ
      rw [← ei, e'] at hτ'
      refine ⟨j, rfl, hu, ei, ?_⟩
      rcases List.mem_append.1 hτ with h | h
      · exact absurd (List.mem_append_left _ h) hτ'
      · rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd (List.mem_append_right _ h) hτ'
    · exfalso
      by_cases hl : lenderLinkP (x.ag j).pc
      · obtain ⟨happ, _, ho⟩ := hlink hl
        by_cases ei : i = (x.ag j).l "i"
        · rw [ei, happ] at hτ'; rw [ei] at hτ
          exact hτ' (List.mem_append_left _ hτ)
        · rw [ho i ei] at hτ'; exact hτ' hτ
      · rw [hsame (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) hl i] at hτ'; exact hτ' hτ

/-- info: 'Scheduler.Whole4.joint_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_leaves

/-- **B5, A LENDER GOES ON TO ITS UNLINK ONLY IF THE LEVEL IT
COMPUTED IS NOT THE THREAD'S `qlv`.** The same numbers. At its test
(runqueue3's 107) the lender's `lv` is `qlv` of its thread
(runqueue3's invariant, read across the relation), and the branch
lands on 113 only if `lv` is not `p`. -/
theorem joint_move_differs : JointMoveDiffers n m := by
  intro hn x hr j v hp h113
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  obtain ⟨e1, hl⟩ := hR.lend j
  have elv : (S.cpu (seatL j)).l "lv" = (x.ag j).l "lv" :=
    hl "lv" (by decide) (fun e => absurd e (by decide))
  have et : (S.cpu (seatL j)).l "t" = (x.ag j).l "t" :=
    hl "t" (by decide) (fun e => absurd e (by decide))
  have h107 := (hQ.cpus (seatL j)).lv107 (Or.inl (e1.trans hp))
  rw [elv, et, rel_word hR (by decide) (by decide)] at h107
  rw [← h107]
  intro e
  have hi : RunQueue3.prog[((x.sa).cpu j).pc]? =
      some (.br (.eq (.var "lv") (.var "p")) 113) := by
    show RunQueue3.prog[(x.ag j).pc]? = _
    rw [hp, RunQueue3.prog_eq]; rfl
  have hc : (lstep x j v).ag j = (execInstr x.sa.g (x.ag j) v _).2 := step_cpu (v := v) hi rfl
  rw [hc] at h113
  simp [execInstr, Cond.eval, Expr.eval, e, hp] at h113

/-- info: 'Scheduler.Whole4.joint_move_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_move_differs

/-- **L0, A QUEUED THREAD OUTSIDE THE WINDOWS IS ON ITS LENT LEVEL'S
LIST.** The same numbers. scheduler/whole4_lq.lean's S2 puts it on
the list its words name, and scheduler/whole4_jo.lean's
`joint_lent_queued` says its `qlv` is its lent level. -/
theorem lent_is_list : LentIsList n m := by
  intro hn x hr Q hQ τ q lvl hof hni hnp hL
  obtain ⟨Q0, hl, hw, _⟩ := queues_sound hn hr
  have hq0 : x.p.g "qof" τ ≠ 0 := by omega
  have hlq := joint_lent_queued hn x hr τ hq0 hni
  have elv : x.p.g "qlv" τ = lvl := RunQueue3.Lvl.unique hlq hL
  have hnu : ¬ unlinkedAt x τ := by
    rintro (⟨k, hk⟩ | ⟨j, hj⟩)
    · rcases hk with hk | ⟨hk, h1, h2⟩
      · exact hni (Or.inr ⟨k, hk⟩)
      · exact hnp k ⟨hk, hk ▸ (jqfacts hn hr).nz k (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega⟩)))), h1, by omega⟩
    · have hlp := lpath_pc (lpath_reach hr j)
      simp only [lenderPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlp
      unfold RunQueue3.unlinked at hj
      exact hni (Or.inl ⟨j, hj.1, by omega⟩)
  have hm := (hw.2 τ hq0 hnu).2
  rw [hof, elv] at hm
  have : Q0 (q * 4 + lvl) = Q (q * 4 + lvl) := JQAt.unique (hl.1 _) (hQ _)
  rw [← this]
  exact hm

/-- info: 'Scheduler.Whole4.lent_is_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lent_is_list

end Scheduler.Whole4
