-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lj

/-!
# scheduler/whole4_lh.lean

THE RUN QUEUES' LISTS ARE SOUND OF EVERY REACHABLE STATE (Linear
PEB-1171): scheduler/whole4_lq.lean's six statements, read off
runqueue3's invariant of the related state through R.

    queues_sound   n ≤ NCPU = 4 CPUs, any number m of lenders,
                   NWORK = 8 worker threads, NPRIO = 4 levels a
                   queue; `x` a state the loop with the lenders
                   beside it reaches (scheduler/whole4_la.lean)
                   ⟹ QueuesSound x

It is of scheduler/whole4.lean's program and runqueue3's on the
lender's path, sharing a store: the models. What the kernel's C
has beyond them is where it was (scheduler/whole4_la.lean says:
the bracket's mask, one lender a CPU, the two primitives, relevel's
self arm). Nothing here is of more than four CPUs (Linear
PEB-1177).

## How each of the six is read

`rel_jreach` (scheduler/whole4_lj.lean) gives a state `S` with
`RunQueue3.Inv S` and R. The witness of the lists is the
invariant's own (`Inv.q`, a `QOK S Q`). The lists' words read the
same in `S` and in the loop's store (`rel_word`: `qhead`, `qnext`,
`qprev`, `qtail`, `qof`, `qlv` are of runqueue3's vocabulary and
the view erases none of them). Each statement, and what it comes
through:

    S1 ListsOK       `s1_lists`     QOK.chain, nodup, disj, tail,
                                    mirror
    S2 WordsOK       `s2_words`     QOK.memOf, ofMem
    S3 LenderFinds   `s3_lender`    QOK.ofMem, with CpuOK.ofRq at
                                    the lender's seat and
                                    Inv.lock_exclusive (CpuOK.ofPop,
                                    ofRq, ofEnq) for "no seat holds
                                    the thread off its list"
    S4 EnqueueFresh  `s4_fresh`     QOK.ownNQ, ofMem; Inv.ownU,
                                    movO, CpuOK.last
    S5 RunnableOK    `s5_runnable`  QOK.runQ, memS; AND `idle_state`
    S6 OnePlace      `s6_one`       Inv.ownU, movO, movU; QOK.ownNQ,
                                    movNQ

The excuses of S1 and S2 (a tail word, a back link, `qlv`, `qof`
running behind) are stated at the loop's pcs and the lender's;
runqueue3's are of its seats. `seat_stale`, `seat_pstale`,
`seat_linking`, `seat_unlinked`, `seat_insDone`, `seat_popped` and
`seat_moving` carry each from a seat to a party of the loop, by
`seat_kind`: every seat is a lender's (same pc, same locals), or
stands at 0, 12, 13, 51 or 151 where it does nothing to a list, or
is in a stretch in step with a CPU of the loop (corresponding
locals). The hands of S4 and S6 go the other way: `enq_owner` and
`pop_owner` give the seat that OWNS the thread a CPU of the loop
has in an enqueue's hand or has popped.

## What is NOT read off the related state

S5's first clause, "a RUNNABLE thread is on a list, popped or
being moved", for an IDLE thread. The related state's store reads
every idle thread's state word as BLOCKED (scheduler/whole4_lv.lean),
so runqueue3's invariant says nothing of it. That an idle thread's
state word is never RUNNABLE is `idle_state`, proved here of the
loop itself over every reachable state: the loop writes it at the
boot only (RUNNING); its other six stores of a state word are to
threads that are not idle threads (scheduler/whole4_lz.lean,
`no_idle_listed`; the wake's by the boot's invariant); and no
instruction on the lender's path writes a state word
(`lender_state`, decided of runqueue3's listing, as
scheduler/whole4_li.lean's `lender_off_state` decides that none
names it).

No other of the six names a word the view erases.

## What the six do not say (scheduler/whole4_lq.lean, "Changed")

`enqHand` ends at an enqueue's RUNNABLE store. At the release, one
pc on, S6 says nothing of the releasing CPU's thread. A REMARK, not
a theorem: if that thread is on a list, then by S4 and S6 no
enqueue before its exchange, no pick and no lender has it in hand;
but that it IS on a list at the release is not among the six
(runqueue3's invariant has no clause at its release), so the six
as they stand do not exclude a second hand there. The machine
does, by the queue's lock: READ, NOT PROVED.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole Scheduler.Whole4W

variable {n m : Nat}

/-! ## The related state's words are the loop's -/

/-- A word of runqueue3's vocabulary other than the state word reads
the same in the related state. -/
theorem rel_word {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    {w : String} (hw : viewW w = true) (hs : w ≠ "state") (i : Nat) : S.g w i = x.p.g w i := by
  rw [h.store]
  exact viewG_read (fun e => by
    rcases e with e | e
    · rw [hw] at e; cases e
    · exact hs e.1) _

/-- The state word of a thread that is not an idle thread too. -/
theorem rel_state {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    {τ : Nat} (hi : ¬ Idle τ) : S.g "state" τ = x.p.g "state" τ := by
  rw [h.store]
  exact viewG_read (fun e => by
    rcases e with e | e
    · revert e; decide
    · exact hi e.2) _

/-- An idle thread's reads BLOCKED there. -/
theorem rel_state_idle {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    {τ : Nat} (hi : Idle τ) : S.g "state" τ = 0 := by
  rw [h.store]; unfold viewG
  have e : erased "state" τ := Or.inr ⟨rfl, hi⟩
  simp only [e, ↓reduceIte]

/-! ## What a seat can be -/

theorem seat_cases (c : Fin (Seats n m)) :
    (∃ k : Fin n, c = seatA k) ∨ (∃ j : Fin m, c = seatL j) ∨ (∃ k : Fin n, c = seatB k) ∨
    (∃ w : Fin Scheduler.Loop.NWORK, c = seatT w) := by
  have hc := c.isLt
  unfold Seats at hc
  by_cases h1 : c.val < n
  · exact Or.inl ⟨⟨c.val, h1⟩, Fin.ext rfl⟩
  by_cases h2 : c.val < n + m
  · exact Or.inr (Or.inl ⟨⟨c.val - n, by omega⟩, Fin.ext (by simp only [seatL]; omega)⟩)
  by_cases h3 : c.val < n + m + n
  · exact Or.inr (Or.inr (Or.inl ⟨⟨c.val - (n + m), by omega⟩,
      Fin.ext (by simp only [seatB]; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨c.val - (n + m + n), by omega⟩,
      Fin.ext (by simp only [seatT]; omega)⟩))

theorem holds_pc {i τ : Nat} {c : Cpu} (h : Holds i τ c) : c.pc = 0 ∨ c.pc = 51 := by
  unfold Holds at h
  split at h
  · exact Or.inl h
  · exact Or.inr h.1

/-- A worker's seat is at rest, at 12 or 13, or parked. -/
theorem tseat_pc {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (w : Fin Scheduler.Loop.NWORK) :
    (S.cpu (seatT w)).pc = 0 ∨ (S.cpu (seatT w)).pc = 12 ∨ (S.cpu (seatT w)).pc = 13 ∨
    (S.cpu (seatT w)).pc = 151 := by
  by_cases hne : Rest (S.cpu (seatT w))
  · exact Or.inl hne
  rcases h.idleT w hne with ⟨k, hk⟩ | hW
  · rcases hk with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    · by_cases c1 : (x.p.cpu k).pc ≤ 30
      · exact Or.inr (Or.inl ((h.hands k w).won ⟨a1, c1, a3, a4⟩).1)
      · by_cases c2 : (x.p.cpu k).pc = 31
        · exact Or.inr (Or.inr (Or.inl ((h.hands k w).base ⟨c2, a3⟩).1))
        · exact Or.inr (Or.inr (Or.inr ((h.hands k w).hand ⟨Or.inl ⟨by omega, a2⟩, a3⟩).1))
    · exact Or.inr (Or.inr (Or.inr ((h.hands k w).hand ⟨Or.inr ⟨a1, a2⟩, a3⟩).1))
    · exact Or.inr (Or.inr (Or.inr ((h.hands k w).drain (Or.inl ⟨a1, a3⟩)).1))
    · exact Or.inr (Or.inr (Or.inr ((h.hands k w).drain (Or.inr ⟨a1, a2, a3⟩)).1))
  · exact Or.inr (Or.inr (Or.inr (h.listed w hW).1))

/-- A seat in a stretch with a CPU of the loop. -/
def InStretch (lc c : Cpu) : Prop :=
  (168 ≤ lc.pc ∧ lc.pc ≤ 197 ∧ c.pc + 149 = lc.pc ∧ Corr renP PV lc c) ∨
  (252 ≤ lc.pc ∧ lc.pc ≤ 285 ∧ c.pc + 99 = lc.pc ∧ Corr enqueueLocal EV lc c) ∨
  (40 ≤ lc.pc ∧ lc.pc ≤ 73 ∧ c.pc = lc.pc + 113 ∧ Corr enqueueLocal EV lc c) ∨
  (100 ≤ lc.pc ∧ lc.pc ≤ 133 ∧ c.pc = lc.pc + 53 ∧ Corr enqueueLocal EV lc c)

/-- **Every seat of the related state is a lender's, or stands at
one of five pcs where it does nothing to a list (0, 12, 13, 51,
151), or is in a stretch in step with a CPU of the loop.** -/
theorem seat_kind {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) :
    (∃ j, c = seatL j) ∨ (S.cpu c).pc = 0 ∨ (S.cpu c).pc = 12 ∨ (S.cpu c).pc = 13 ∨
    (S.cpu c).pc = 51 ∨ (S.cpu c).pc = 151 ∨ ∃ k, InStretch (x.p.cpu k) (S.cpu c) := by
  have loopSeat : ∀ k (b : Bool) (hb : LoopSeats x.p.g (x.p.cpu k) (S.cpu (nSeat b k))
      (S.cpu (oSeat b k))),
      ((S.cpu (nSeat b k)).pc = 0 ∨ (S.cpu (nSeat b k)).pc = 51) ∧
      ((S.cpu (oSeat b k)).pc = 0 ∨ (S.cpu (oSeat b k)).pc = 51 ∨
        InStretch (x.p.cpu k) (S.cpu (oSeat b k))) := fun k b hb => by
    constructor
    · rcases (by omega : ((x.p.cpu k).pc ≤ 231 ∨ (x.p.cpu k).pc = 243 ∨
          (246 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 287) ∨ 291 ≤ (x.p.cpu k).pc) ∨
          ((232 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 242) ∨ (x.p.cpu k).pc = 244 ∨
            (x.p.cpu k).pc = 245 ∨ (x.p.cpu k).pc = 288 ∨ (x.p.cpu k).pc = 289) ∨
          (x.p.cpu k).pc = 290) with q | q | q
      · exact holds_pc (hb.nCur q)
      · exact holds_pc (hb.nPrev q)
      · exact Or.inl (hb.nDone q)
    · rcases (by omega : ((x.p.cpu k).pc ≤ 39 ∨ (74 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 99) ∨
          (134 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 162) ∨ (x.p.cpu k).pc = 243 ∨
          (x.p.cpu k).pc = 286 ∨ (x.p.cpu k).pc = 287 ∨ 291 ≤ (x.p.cpu k).pc) ∨
          ((163 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 167) ∨
            (198 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 231)) ∨
          (168 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 197) ∨
          ((232 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 242) ∨ (x.p.cpu k).pc = 244 ∨
            (x.p.cpu k).pc = 245 ∨ (288 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 290)) ∨
          (246 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 251) ∨
          (252 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 285) ∨
          (40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 73) ∨
          (100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 133)) with q | q | q | q | q | q | q | q
      · exact Or.inl (hb.oRest q)
      · exact (holds_pc (hb.oNext q)).imp id Or.inl
      · exact Or.inr (Or.inr (Or.inl ⟨q.1, q.2, (hb.oPick q).1, (hb.oPick q).2⟩))
      · exact (holds_pc (hb.oNew q)).imp id Or.inl
      · exact (holds_pc (hb.oYield q)).imp id Or.inl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q.1, q.2, (hb.oEnq q).1, (hb.oEnq q).2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q.1, q.2, (hb.oArr q).1, (hb.oArr q).2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q.1, q.2, (hb.oDrn q).1, (hb.oDrn q).2⟩))))
  have ofLoop : ∀ k (c' : Fin (Seats n m)), (c' = seatA k ∨ c' = seatB k) →
      (S.cpu c').pc = 0 ∨ (S.cpu c').pc = 12 ∨ (S.cpu c').pc = 13 ∨
      (S.cpu c').pc = 51 ∨ (S.cpu c').pc = 151 ∨ ∃ k, InStretch (x.p.cpu k) (S.cpu c') :=
    fun k c' hc' => by
      obtain ⟨b, hb⟩ := h.loop k
      obtain ⟨hN, hO⟩ := loopSeat k b hb
      have isN : c' = nSeat b k ∨ c' = oSeat b k := by
        cases b
        · rcases hc' with e | e
          · exact Or.inr e
          · exact Or.inl e
        · exact hc'
      rcases isN with e | e
      · subst e
        rcases hN with q | q
        · exact Or.inl q
        · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
      · subst e
        rcases hO with q | q | q
        · exact Or.inl q
        · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, q⟩))))
  rcases seat_cases c with ⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inr (ofLoop k _ (Or.inl rfl))
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (ofLoop k _ (Or.inr rfl))
  · rcases tseat_pc h w with q | q | q | q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl q)))))

/-! ## What a seat is doing to a list, some party of the loop is doing -/

theorem corrE {lc c : Cpu} (h : Corr enqueueLocal EV lc c) :
    c.l "t" = lc.l "et" ∧ c.l "i" = lc.l "ei" :=
  ⟨(h "t" (by decide)).symm, (h "i" (by decide)).symm⟩

theorem corrP {lc c : Cpu} (h : Corr renP PV lc c) :
    c.l "t" = lc.l "next" ∧ c.l "nx" = lc.l "nx" :=
  ⟨(h "t" (by decide)).symm, (h "nx" (by decide)).symm⟩

/-- A lender's seat has the lender's pc and the locals a list's
clause reads. -/
theorem lseat_eq {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (j : Fin m) : (S.cpu (seatL j)).pc = (x.ag j).pc ∧
      (S.cpu (seatL j)).l "t" = (x.ag j).l "t" ∧ (S.cpu (seatL j)).l "i" = (x.ag j).l "i" ∧
      (S.cpu (seatL j)).l "nx" = (x.ag j).l "nx" ∧ (S.cpu (seatL j)).l "q" = (x.ag j).l "q" := by
  obtain ⟨hp, hl⟩ := h.lend j
  exact ⟨hp, hl "t" (by decide) (fun e => absurd e (by decide)), hl "i" (by decide) (fun e => absurd e (by decide)),
    hl "nx" (by decide) (fun e => absurd e (by decide)), hl "q" (by decide) (fun e => absurd e (by decide))⟩

theorem seat_stale {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) (i : Nat) (hs : RunQueue3.stale (S.cpu c) i) : tailStaleAt x i := by
  unfold RunQueue3.stale at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, _, e3, e4, _⟩ := lseat_eq h j
    rw [e1, e3, e4] at hs
    exact Or.inr ⟨j, hs⟩
  any_goals omega
  rcases q with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩
  · omega
  all_goals
    refine Or.inl ⟨k, ?_⟩
    rw [(corrE cr).2] at hs
    exact ⟨hs.1, by omega⟩

theorem seat_pstale {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) (b : Nat) (hs : RunQueue3.prevStale (S.cpu c) b) : prevStaleAt x b := by
  unfold RunQueue3.prevStale at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, _, _, e4, _⟩ := lseat_eq h j
    rw [e1, e4] at hs
    exact Or.inr ⟨j, hs⟩
  any_goals omega
  rcases q with ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩
  · refine Or.inl ⟨k, ?_⟩
    rw [(corrP cr).2] at hs
    exact ⟨hs.1, by omega⟩
  all_goals omega

theorem seat_linking {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) (τ : Nat) (hs : RunQueue3.linking (S.cpu c) τ) : linkingAt x τ := by
  unfold RunQueue3.linking at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, e2, _, _, _⟩ := lseat_eq h j
    rw [e1, e2] at hs
    exact Or.inr ⟨j, hs⟩
  any_goals omega
  rcases q with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩
  · omega
  all_goals
    refine Or.inl ⟨k, ?_⟩
    rw [(corrE cr).1] at hs
    exact ⟨hs.1, by omega⟩

theorem seat_unlinked {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) (τ : Nat) (hs : RunQueue3.unlinked (S.cpu c) τ) : unlinkedAt x τ := by
  unfold RunQueue3.unlinked at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, e2, _, _, _⟩ := lseat_eq h j
    rw [e1, e2] at hs
    exact Or.inr ⟨j, hs⟩
  any_goals omega
  rcases q with ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩
  · refine Or.inl ⟨k, Or.inr ?_⟩
    rw [(corrP cr).1] at hs
    exact ⟨hs.1, by omega, by omega⟩
  all_goals
    refine Or.inl ⟨k, Or.inl ?_⟩
    rw [(corrE cr).1] at hs
    exact ⟨hs.1, by omega⟩

/-- A seat that has linked a thread and not stored its state is in
step with an enqueue of the loop: a lender's path has no such pc. -/
theorem seat_insDone {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (c : Fin (Seats n m)) (τ : Nat) (hs : RunQueue3.insDone (S.cpu c) τ) :
    ∃ k, enqHand (x.p.cpu k) τ := by
  unfold RunQueue3.insDone at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, _, _, _, _⟩ := lseat_eq h j
    have := (lpath_pc (lpath_reach hr j)).2
    omega
  any_goals omega
  rcases q with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, cr⟩
  · omega
  all_goals
    refine ⟨k, ?_⟩
    rw [(corrE cr).1] at hs
    exact ⟨hs.1, by omega⟩

theorem seat_popped {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (c : Fin (Seats n m)) (τ : Nat) (hs : RunQueue3.popped (S.cpu c) τ) :
    ∃ k, popHand (x.p.cpu k) τ := by
  unfold RunQueue3.popped at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, _, _, _, _⟩ := lseat_eq h j
    have := lpath_pc (lpath_reach hr j)
    simp only [lenderPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  any_goals omega
  rcases q with ⟨a1, a2, a3, cr⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩
  · refine ⟨k, ?_⟩
    rw [(corrP cr).1] at hs
    exact ⟨hs.1, hs.2.1, by omega, by omega⟩
  all_goals omega

theorem seat_moving {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)}
    (h : R Wk x S) (c : Fin (Seats n m)) (τ : Nat) (hs : RunQueue3.moving (S.cpu c) τ) :
    ∃ j, c = seatL j ∧ lenderMoving (x.ag j) τ := by
  unfold RunQueue3.moving at hs
  rcases seat_kind h c with ⟨j, rfl⟩ | q | q | q | q | q | ⟨k, q⟩
  · obtain ⟨e1, e2, _, _, _⟩ := lseat_eq h j
    rw [e1, e2] at hs
    exact ⟨j, rfl, hs⟩
  any_goals omega
  rcases q with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ <;> omega

/-! ## An idle thread's state word is never RUNNABLE -/

/-- No instruction on the lender's path writes the state word. -/
theorem lender_state :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => i.keepsW "state") = true := by
  decide +kernel

/-- Nor does the loop off its seven pcs. -/
theorem loop_state :
    allPcs prog 299 statePcs.contains (fun _ i => i.keepsW "state") = true := by decide +kernel

/-- **An idle thread's state word is BLOCKED or RUNNING**, of every
state the loop reaches with lenders beside it. The loop writes it
at the boot only (RUNNING); every other store of a state word is to
a thread that is not an idle thread (scheduler/whole4_lz.lean); and
no lender writes a state word (`lender_state`). The related state
cannot say this: its view of the store erases these words. -/
theorem idle_state (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    ∀ τ, Idle τ → x.p.g "state" τ ≤ 1 := by
  induction h with
  | init => intro τ _; exact Nat.zero_le _
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v =>
      intro τ hτ
      show (step prog x0.p k v).g "state" τ ≤ 1
      obtain ⟨_, boot, _⟩ := boot_jreach hr
      obtain ⟨_, _, het, hnx, hpp, _⟩ := no_idle_listed hn hr
      by_cases hm : (x0.p.cpu k).pc ∈ statePcs
      · simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hp | hp | hp | hp | hp | hp | hp
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.store { name := "state", idx := some (.var "self") } (.lit 1)) := by
            rw [hp, prog_eq]; rfl
          rw [step_plain hi rfl]
          simp only [execInstr, Ref.eval, Expr.eval, Store.set_def]
          split
          · exact Nat.le_refl _
          · exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.cas "old" { name := "state", idx := some (.var "t") } (.lit 0) (.lit 3)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "t" := he.2
            have := (boot k).2 hp
            have := hτ.2
            unfold Scheduler.Loop.NCPU at this; omega)]
          exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "et" := he.2
            exact het k (Or.inl ⟨by omega, by omega⟩) (e ▸ hτ))]
          exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "et" := he.2
            exact het k (Or.inr (Or.inl ⟨by omega, by omega⟩)) (e ▸ hτ))]
          exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.cas "old" { name := "state", idx := some (.var "next") } (.lit 2) (.lit 1)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "next" := he.2
            exact hnx k ⟨by omega, by omega⟩ (e ▸ hτ))]
          exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.store { name := "state", idx := some (.var "et") } (.lit 2)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "et" := he.2
            exact het k (Or.inr (Or.inr ⟨by omega, by omega⟩)) (e ▸ hτ))]
          exact ih τ hτ
        · have hi : prog[(x0.p.cpu k).pc]? =
              some (.store { name := "state", idx := some (.var "p") } (.sym "THREAD_BLOCKED" 0)) := by
            rw [hp, prog_eq]; rfl
          rw [step_g_frame prog x0.p k v hi (fun r hr' he => by
            cases hr'
            have e : τ = (x0.p.cpu k).l "p" := he.2
            exact hpp k ⟨by omega, by omega⟩ (e ▸ hτ))]
          exact ih τ hτ
      · by_cases bound : (x0.p.cpu k).pc < 299
        · obtain ⟨i, hi, chk⟩ := allPcs_get loop_state bound (by simpa using hm)
          rw [step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk)]
          exact ih τ hτ
        · have endPC : prog[(x0.p.cpu k).pc]? = none :=
            List.getElem?_eq_none (by rw [prog_length]; omega)
          rw [step_none endPC]; exact ih τ hτ
    | lender j v _ =>
      intro τ hτ
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_state (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      show (lstep x0 j v).p.g "state" τ ≤ 1
      rw [show (lstep x0 j v).p.g "state" τ = x0.p.g "state" τ from
        step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi] at h3; cases h3; exact chk) τ]
      exact ih τ hτ
    | call j _ => exact ih

/-! ## The seat that owns a thread in a hand of the loop -/

/-- **An enqueue's thread is owned by a seat**: the worker's seat,
parked, before the arrival's or the drain's entry; the CPU's other
seat after, in runqueue3's enqueue, and before the yield's entry,
running it. -/
theorem enq_owner (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} {L : Lists n}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R (WkOf x L) x S) (k : Fin n) (τ : Nat)
    (he : enqHand (x.p.cpu k) τ) :
    ∃ c, RunQueue3.own (S.cpu c) τ ∧
      (((∃ w, c = seatT w ∧ workerOf w = τ ∧ inWakeHand (x.p.cpu k) τ) ∧
          (S.cpu c).pc = 151) ∨
       ((∃ b, c = oSeat b k) ∧
         (((S.cpu c).pc = 51 ∧ 247 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 251) ∨
          (153 ≤ (S.cpu c).pc ∧ (S.cpu c).pc ≤ 185 ∧
            ((S.cpu c).pc = (x.p.cpu k).pc + 113 ∨ (S.cpu c).pc = (x.p.cpu k).pc + 53 ∨
              (S.cpu c).pc + 99 = (x.p.cpu k).pc))))) := by
  obtain ⟨het, hp⟩ := he
  obtain ⟨b, hb⟩ := h.loop k
  have parked : ∀ w, Parked (workerOf w) (S.cpu (seatT w)) →
      RunQueue3.own (S.cpu (seatT w)) (workerOf w) := fun w ⟨p1, p2, p3⟩ =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨p3, Or.inr (Or.inr p1), p2⟩)))
  have inEnq : ∀ c : Cpu, Corr enqueueLocal EV (x.p.cpu k) c → 153 ≤ c.pc → c.pc ≤ 185 →
      RunQueue3.own c τ := fun c cr h1 h2 =>
    Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [(corrE cr).1]; exact het, by omega, h2⟩)))
  rcases (by omega : (35 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 39) ∨
      (40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 72) ∨
      (95 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 99) ∨
      (100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 132) ∨
      (247 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 251) ∨
      (252 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 284)) with q | q | q | q | q | q
  · have e5 := ((more_jreach hn hr) k).etA (by
      simp only [rEtA, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have ett := (ent_jreach hr k).et (by simp only [eT, Bool.and_eq_true, decide_eq_true_eq]; omega)
    obtain ⟨w, hw⟩ : ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "et" :=
      ⟨⟨(x.p.cpu k).l "et" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
       by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩
    have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
      Or.inl ⟨by omega, by omega, by rw [hw, ett], fun e => by omega⟩
    have hP := (h.hands k w).hand ⟨Or.inl ⟨by omega, by omega⟩, by rw [hw, ett]⟩
    rw [← het, ← hw]
    exact ⟨seatT w, parked w hP, Or.inl ⟨⟨w, rfl, rfl, hin⟩, hP.1⟩⟩
  · have hO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 113 ∧
        Corr enqueueLocal EV (x.p.cpu k) (S.cpu (oSeat b k)) := hb.oArr ⟨q.1, by omega⟩
    obtain ⟨opc, cr⟩ := hO
    exact ⟨oSeat b k, inEnq _ cr (by show 153 ≤ (S.cpu (oSeat b k)).pc; omega)
        (by show (S.cpu (oSeat b k)).pc ≤ 185; omega),
      Or.inr ⟨⟨b, rfl⟩, Or.inr ⟨by show 153 ≤ (S.cpu (oSeat b k)).pc; omega,
        by show (S.cpu (oSeat b k)).pc ≤ 185; omega, Or.inl opc⟩⟩⟩
  · have e5 := (workers_listed hn hr).2.2.2 k (by omega)
    obtain ⟨w, hw⟩ : ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "et" :=
      ⟨⟨(x.p.cpu k).l "et" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
       by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩
    have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
      Or.inr (Or.inr (Or.inr ⟨q.1, q.2, hw.symm⟩))
    have hP := (h.hands k w).drain (Or.inr ⟨q.1, q.2, hw.symm⟩)
    rw [← het, ← hw]
    exact ⟨seatT w, parked w hP, Or.inl ⟨⟨w, rfl, rfl, hin⟩, hP.1⟩⟩
  · have hO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 53 ∧
        Corr enqueueLocal EV (x.p.cpu k) (S.cpu (oSeat b k)) := hb.oDrn ⟨q.1, by omega⟩
    obtain ⟨opc, cr⟩ := hO
    exact ⟨oSeat b k, inEnq _ cr (by show 153 ≤ (S.cpu (oSeat b k)).pc; omega)
        (by show (S.cpu (oSeat b k)).pc ≤ 185; omega),
      Or.inr ⟨⟨b, rfl⟩, Or.inr ⟨by show 153 ≤ (S.cpu (oSeat b k)).pc; omega,
        by show (S.cpu (oSeat b k)).pc ≤ 185; omega, Or.inr (Or.inl opc)⟩⟩⟩
  · have ent := ent_jreach hr k
    have own := own_jreach hr k
    have hep := ent.ep (by simp only [eP, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hpn := ent.pn (by simp only [eN, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hidl := own.idl (by
      simp only [idlR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hpp := own.p (by simp only [pR, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hp0 := ((more_jreach hn hr) k).prev (by
      simp only [rPrev, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hne : ¬ (x.p.g "prev" (x.p.cpu k).id = 0 ∨
        x.p.g "prev" (x.p.cpu k).id = (x.p.cpu k).id + 1) := by
      rw [← hpp, ← hidl]; rintro (e | e)
      · rw [hpp] at e; exact hp0 e
      · exact hpn e
    have hO : Holds (x.p.cpu k).id (x.p.g "prev" (x.p.cpu k).id) (S.cpu (oSeat b k)) :=
      hb.oYield ⟨by omega, q.2⟩
    unfold Holds at hO; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hO
    obtain ⟨opc, ot⟩ := hO
    have eτ : x.p.g "prev" (x.p.cpu k).id = τ := by rw [← hpp, ← hep]; exact het
    refine ⟨oSeat b k, Or.inr (Or.inr (Or.inl ⟨by rw [ot]; exact eτ, by rw [← eτ]; exact hp0,
      Or.inl ⟨by omega, by omega⟩⟩)), Or.inr ⟨⟨b, rfl⟩, Or.inl ⟨opc, q.1, q.2⟩⟩⟩
  · have hO : (S.cpu (oSeat b k)).pc + 99 = (x.p.cpu k).pc ∧
        Corr enqueueLocal EV (x.p.cpu k) (S.cpu (oSeat b k)) := hb.oEnq ⟨q.1, by omega⟩
    obtain ⟨opc, cr⟩ := hO
    exact ⟨oSeat b k, inEnq _ cr (by show 153 ≤ (S.cpu (oSeat b k)).pc; omega)
        (by show (S.cpu (oSeat b k)).pc ≤ 185; omega),
      Or.inr ⟨⟨b, rfl⟩, Or.inr ⟨by show 153 ≤ (S.cpu (oSeat b k)).pc; omega,
        by show (S.cpu (oSeat b k)).pc ≤ 185; omega, Or.inr (Or.inr opc)⟩⟩⟩

/-- **A popped thread is owned by the CPU's other seat**, in
runqueue3's pick from its unlink to its release. -/
theorem pop_owner {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (k : Fin n) (τ : Nat) (hp : popHand (x.p.cpu k) τ) :
    ∃ b, RunQueue3.own (S.cpu (oSeat b k)) τ ∧ 40 ≤ (S.cpu (oSeat b k)).pc ∧
      (S.cpu (oSeat b k)).pc ≤ 48 := by
  obtain ⟨hnx, h0, h1, h2⟩ := hp
  obtain ⟨b, hb⟩ := h.loop k
  have hO : (S.cpu (oSeat b k)).pc + 149 = (x.p.cpu k).pc ∧
      Corr renP PV (x.p.cpu k) (S.cpu (oSeat b k)) := hb.oPick ⟨by omega, h2⟩
  obtain ⟨opc', cr⟩ := hO
  have ot : (S.cpu (oSeat b k)).l "t" = τ := by rw [(corrP cr).1]; exact hnx
  refine ⟨b, ?_, by omega, by omega⟩
  by_cases c1 : (S.cpu (oSeat b k)).pc ≤ 46
  · exact Or.inr (Or.inl ⟨ot, h0, by omega, c1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ot, h0, Or.inl ⟨by omega, by omega⟩⟩))

/-! ## The six -/

section six
variable {x : Joint n m} {L : Lists n} {S : Sys (Seats n m)} {Q : Nat → List Nat}

/-- S1, from runqueue3's `QOK.chain`, `nodup`, `disj`, `tail`,
`mirror`. -/
theorem s1_lists (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : ListsOK x Q := by
  have eh : ∀ i, S.g "qhead" i = x.p.g "qhead" i := rel_word hR (by decide) (by decide)
  have en : ∀ i, S.g "qnext" i = x.p.g "qnext" i := rel_word hR (by decide) (by decide)
  have et : ∀ i, S.g "qtail" i = x.p.g "qtail" i := rel_word hR (by decide) (by decide)
  have ep : ∀ i, S.g "qprev" i = x.p.g "qprev" i := rel_word hR (by decide) (by decide)
  refine ⟨fun i => ?_, hQ.nodup, hQ.disj, fun i a hl hns => ?_, fun i l1 b l2 e hns => ?_⟩
  · have := hQ.chain i
    rw [eh] at this
    exact this.congr_on (fun a _ b => by
      show S.g "qnext" a = b ↔ x.p.g "qnext" a = b
      rw [en])
  · rw [← et]; exact hQ.tail i a hl (fun c hs => hns (seat_stale hR c i hs))
  · rw [← ep]; exact hQ.mirror i l1 b l2 e (fun c hs => hns (seat_pstale hR c b hs))

/-- S2, from `QOK.memOf` and `QOK.ofMem`. -/
theorem s2_words (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : WordsOK x Q := by
  have eo : ∀ i, S.g "qof" i = x.p.g "qof" i := rel_word hR (by decide) (by decide)
  have el : ∀ i, S.g "qlv" i = x.p.g "qlv" i := rel_word hR (by decide) (by decide)
  refine ⟨fun q p τ hp hm hnl => ?_, fun τ h0 hnu => ?_⟩
  · have := hQ.memOf q p τ hp hm (fun c hl => hnl (seat_linking hR c τ hl))
    rwa [eo, el] at this
  · have := hQ.ofMem τ (by rw [eo]; exact h0) (fun c hu => hnu (seat_unlinked hR c τ hu))
    rwa [eo, el] at this

/-- S3, from `QOK.ofMem`: the lender's seat's `qof[t]` names its
queue (`CpuOK.ofRq`), and no seat holds the thread off its list,
since each that could is inside the same queue's lock
(`Inv.lock_exclusive`, with `CpuOK.ofPop`, `ofRq`, `ofEnq`). -/
theorem s3_lender (inv : RunQueue3.Inv S) (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) :
    LenderFinds x Q := by
  intro j h1 h2
  have eo : ∀ i, S.g "qof" i = x.p.g "qof" i := rel_word hR (by decide) (by decide)
  have el : ∀ i, S.g "qlv" i = x.p.g "qlv" i := rel_word hR (by decide) (by decide)
  obtain ⟨e1, e2, _, _, e5⟩ := lseat_eq hR j
  have hof := (hQ.cpus (seatL j)).ofRq (Or.inr ⟨by omega, by omega⟩)
  have crit : RunQueue3.inCrit (S.cpu (seatL j)) :=
    Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have nou : ∀ c, ¬ RunQueue3.unlinked (S.cpu c) ((S.cpu (seatL j)).l "t") := fun c hu => by
    obtain ⟨ht, hp⟩ := hu
    have hq : (S.cpu c).l "q" = (S.cpu (seatL j)).l "q" := by
      have : S.g "qof" ((S.cpu c).l "t") = (S.cpu c).l "q" + 1 := by
        rcases hp with q | q | q
        · exact (hQ.cpus c).ofPop q
        · exact (hQ.cpus c).ofRq (Or.inr ⟨by omega, by omega⟩)
        · exact (hQ.cpus c).ofEnq ⟨q.1, by omega⟩
      rw [ht, hof] at this; omega
    have crit' : RunQueue3.inCrit (S.cpu c) := by unfold RunQueue3.inCrit; omega
    have := inv.lock_exclusive c (seatL j) crit' crit hq
    subst this; omega
  have := hQ.ofMem _ (by rw [hof]; omega) nou
  rw [hof, Nat.add_sub_cancel, e2, e5, el] at this
  exact this

/-- S4, from `QOK.ownNQ` and `QOK.ofMem`: the thread is owned by a
seat that has not linked it, so it is on no list; and were its
`qof` not 0 it would be on one, no seat holding it off its list
(`Inv.ownU`, `Inv.movO`, `CpuOK.last`). -/
theorem s4_fresh (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (inv : RunQueue3.Inv S)
    (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : EnqueueFresh x Q := by
  intro k τ hb
  have eo : ∀ i, S.g "qof" i = x.p.g "qof" i := rel_word hR (by decide) (by decide)
  have he : enqHand (x.p.cpu k) τ := ⟨hb.1, by have := hb.2; omega⟩
  obtain ⟨c, ho, hc⟩ := enq_owner hn hr hR k τ he
  have cpc : (S.cpu c).pc = 151 ∨ (S.cpu c).pc = 51 ∨
      (153 ≤ (S.cpu c).pc ∧ (S.cpu c).pc ≤ 160) := by
    have := hb.2
    rcases hc with ⟨_, q⟩ | ⟨_, q | ⟨a1, a2, a3⟩⟩
    · exact Or.inl q
    · exact Or.inr (Or.inl q.1)
    · exact Or.inr (Or.inr (by omega))
  have nins : ¬ RunQueue3.insDone (S.cpu c) τ := fun hi => by
    unfold RunQueue3.insDone at hi; omega
  have nq : ∀ i, τ ∉ Q i := fun i => hQ.ownNQ c τ i ho nins
  refine ⟨?_, nq⟩
  rw [← eo]
  refine Classical.byContradiction fun hne => ?_
  have := hQ.ofMem τ hne (fun c' hu => by
    obtain ⟨ht, hp⟩ := hu
    rcases hp with q | q | q
    · have h0 := (hQ.cpus c').tPop (Or.inl ⟨q.1, by omega⟩)
      have ho' : RunQueue3.own (S.cpu c') τ :=
        Or.inr (Or.inl ⟨ht, by rw [← ht]; exact h0, q.1, by omega⟩)
      have := inv.ownU c' c τ ho' ho
      subst this; omega
    · by_cases mv : (S.cpu c').pc = 119 ∨ (121 ≤ (S.cpu c').pc ∧ (S.cpu c').pc ≤ 130) ∨
          (132 ≤ (S.cpu c').pc ∧ (S.cpu c').pc ≤ 134)
      · exact inv.movO c' c τ ⟨ht, mv⟩ ho
      · have hl := (hQ.cpus c').last (by omega)
        rw [ht] at hl
        exact nq _ (mem_of_getLast? hl)
    · have ho' : RunQueue3.own (S.cpu c') τ :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, by omega, by omega⟩)))
      have := inv.ownU c' c τ ho' ho
      subst this; omega)
  exact nq _ this.2

/-- S5, from `QOK.runQ` and `QOK.memS`. Its first clause is NOT read
off the related state for an idle thread, whose state word that
state's store erases: that an idle thread is never RUNNABLE is
`idle_state`, of the loop itself. -/
theorem s5_runnable (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x)
    (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : RunnableOK x Q := by
  refine ⟨fun τ hs => ?_, fun i τ hm hne => ?_⟩
  · have hs' : x.p.g "state" τ = 2 := hs
    have hni : ¬ Idle τ := fun hi => by have := idle_state hn hr τ hi; omega
    rcases hQ.runQ τ (by rw [rel_state hR hni]; exact hs') with q | ⟨c, q⟩ | ⟨c, q⟩
    · exact Or.inl q
    · exact Or.inr (Or.inl (seat_popped hr hR c τ q))
    · obtain ⟨j, _, hm⟩ := seat_moving hR c τ q
      exact Or.inr (Or.inr ⟨j, hm⟩)
  · have h2 : S.g "state" τ = 2 := (hQ.memS i τ hm (fun c hi => by
      obtain ⟨k, hk⟩ := seat_insDone hr hR c τ hi
      exact hne k hk)).1
    have hni : ¬ Idle τ := fun hi => by rw [rel_state_idle hR hi] at h2; omega
    rw [rel_state hR hni] at h2; exact h2

/-- S6, from `Inv.ownU`, `Inv.movO`, `Inv.movU`, `QOK.ownNQ` and
`QOK.movNQ`: each hand of the loop has a seat that owns the thread
(`enq_owner`, `pop_owner`), a lender moving one is its own seat. -/
theorem s6_one (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (inv : RunQueue3.Inv S)
    (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : OnePlace x Q := by
  have lmov : ∀ j τ, lenderMoving (x.ag j) τ → RunQueue3.moving (S.cpu (seatL j)) τ :=
    fun j τ hm => by
      obtain ⟨e1, e2, _, _, _⟩ := lseat_eq hR j
      unfold lenderMoving RunQueue3.moving at hm
      unfold RunQueue3.moving
      rw [e1, e2]; exact hm
  have sameO : ∀ (k k' : Fin n) (b b' : Bool),
      (oSeat b k : Fin (Seats n m)) = oSeat b' k' → k = k' := fun k k' b b' e =>
    Classical.byContradiction fun ne => (seats_ne_o (k := k') (k' := k) ne b' b).2 e
  refine ⟨fun k τ hb => (s4_fresh hn hr inv hR hQ k τ hb).2, fun k τ hp i => ?_,
    fun j τ hm i => hQ.movNQ _ τ i (lmov j τ hm), fun j j' τ h1 h2 => ?_,
    fun j k τ hm => ⟨fun he => ?_, fun hp => ?_⟩, fun k k' τ h1 h2 => ?_,
    fun k k' τ h1 h2 => ?_, fun k k' τ h1 hp => ?_⟩
  · obtain ⟨b, ho, p1, p2⟩ := pop_owner hR k τ hp
    exact hQ.ownNQ _ τ i ho (fun hi => by unfold RunQueue3.insDone at hi; omega)
  · have e := inv.movU _ _ τ (lmov j τ h1) (lmov j' τ h2)
    exact Classical.byContradiction fun ne => seatL_ne (fun e' => ne e'.symm) e.symm
  · obtain ⟨c, ho, _⟩ := enq_owner hn hr hR k τ he
    exact inv.movO _ c τ (lmov j τ hm) ho
  · obtain ⟨b, ho, _⟩ := pop_owner hR k τ hp
    exact inv.movO _ _ τ (lmov j τ hm) ho
  · obtain ⟨c, ho, hc⟩ := enq_owner hn hr hR k τ h1
    obtain ⟨c', ho', hc'⟩ := enq_owner hn hr hR k' τ h2
    have e := inv.ownU c c' τ ho ho'
    rcases hc with ⟨⟨w, rfl, hw, hin⟩, _⟩ | ⟨⟨b, rfl⟩, _⟩ <;>
      rcases hc' with ⟨⟨w', rfl, hw', hin'⟩, _⟩ | ⟨⟨b', rfl⟩, _⟩
    · exact hR.oneHand k k' w (by rw [hw]; exact hin) (by rw [hw]; exact hin')
    · exact absurd e (seatT_ne_o b' k' w)
    · exact absurd e.symm (seatT_ne_o b k w')
    · exact sameO k k' b b' e
  · obtain ⟨b, ho, _⟩ := pop_owner hR k τ h1
    obtain ⟨b', ho', _⟩ := pop_owner hR k' τ h2
    exact sameO k k' b b' (inv.ownU _ _ τ ho ho')
  · obtain ⟨c, ho, hc⟩ := enq_owner hn hr hR k τ h1
    obtain ⟨b', ho', _⟩ := pop_owner hR k' τ hp
    have e := inv.ownU c _ τ ho ho'
    rcases hc with ⟨⟨w, rfl, _, _⟩, _⟩ | ⟨⟨b, rfl⟩, _⟩
    · exact seatT_ne_o b' k' w e
    · have := sameO k k' b b' e
      subst this
      have := h1.2
      have := hp.2.2
      omega

end six

/-- **THE RUN QUEUES' LISTS ARE SOUND, OF EVERY REACHABLE STATE.** At
most NCPU = 4 CPUs, NWORK = 8 worker threads, NPRIO = 4 levels a
queue, any number of lenders: every state the loop reaches with the
lenders beside it has a witness of its lists for which
scheduler/whole4_lq.lean's six statements hold. -/
theorem queues_sound (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    QueuesSound x := by
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  exact ⟨Q, s1_lists hR hQ, s2_words hR hQ, s3_lender inv hR hQ, s4_fresh hn hr inv hR hQ,
    s5_runnable hn hr hR hQ, s6_one hn hr inv hR hQ⟩

/-- info: 'Scheduler.Whole4.queues_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms queues_sound

/-- info: 'Scheduler.Whole4.idle_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle_state

end Scheduler.Whole4
