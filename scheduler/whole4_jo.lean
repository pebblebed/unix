-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jn
import scheduler.whole4_lh

/-!
# scheduler/whole4_jo.lean

QUEUED AT THE LEVEL LENT, WITH LENDERS BESIDE THE LOOP: THE PROOFS
(Linear PEB-1176) of scheduler/whole4_jn.lean's three statements:
`joint_lent_queued`, `joint_stale_has_party`, `joint_lent_on_list`.
At most NCPU = 4 CPUs, NWORK = 8, NPRIO = 4, any number of lenders,
SC.

How. Every reachable state of the joined system is related to a
state of runqueue3's own program that has that program's invariant
AND its lent layer (scheduler/whole4_lj.lean's `rel_jreach`, which
carries scheduler/whole4_ln.lean's `InvL` since PEB-1176). The
layer says of the related state: a thread whose list level is not
its level has a CPU pending on it, and a pending CPU is `inside`.
Read through the relation: the words `Lvl` and the layer read
(`qof`, `qlv`, `prio`, `back`, `lent`) are the loop's own
(`rel_view`), and a seat that is `inside` is a lender's, which is
the lender, or a seat in step with an enqueue of the loop past its
exchange (`seat_inside`, by scheduler/whole4_lh.lean's `seat_kind`:
every other seat stands at one of five pcs outside every window).
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model Scheduler.Whole

variable {n m : Nat}

/-- A word of runqueue3's vocabulary other than the state word is
the loop's own in the related state. -/
theorem rel_view {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    {w : String} (hw : viewW w = true) (hs : w ≠ "state") (i : Nat) : S.g w i = x.p.g w i := by
  rw [h.store]
  exact viewG_read (fun e => by
    rcases e with e | e
    · rw [hw] at e; exact absurd e (by decide)
    · exact hs e.1) _

/-- The level of a thread is the same in the related state. -/
theorem rel_lvl {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (τ r : Nat) : RunQueue3.Lvl S.g τ r ↔ RunQueue3.Lvl x.p.g τ r := by
  have hp : ∀ i, S.g "prio" i = x.p.g "prio" i := rel_view h (by decide) (by decide)
  have hb : ∀ i, S.g "back" i = x.p.g "back" i := rel_view h (by decide) (by decide)
  have hl : ∀ i, S.g "lent" i = x.p.g "lent" i := rel_view h (by decide) (by decide)
  simp only [RunQueue3.Lvl, RunQueue3.eqAt, hp, hb, hl]

/-- **A seat inside a window is a party of the joined system inside
one.** -/
theorem seat_inside {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (c : Fin (Seats n m)) (τ : Nat) (hin : RunQueue3.inside (S.cpu c) τ) : jinside x τ := by
  obtain ⟨ht, hpc⟩ := hin
  rcases seat_kind h c with ⟨j, rfl⟩ | p | p | p | p | p | ⟨k, hs⟩
  · obtain ⟨hp, hl⟩ := h.lend j
    have et : (S.cpu (seatL j)).l "t" = (x.ag j).l "t" :=
      hl "t" (by decide) (fun e => absurd e (by decide))
    refine Or.inl ⟨j, by rw [← et]; exact ht, ?_⟩
    rw [hp] at hpc
    rcases hpc with ⟨q, hm⟩ | q | q
    · have em : (S.cpu (seatL j)).l "mode" = (x.ag j).l "mode" :=
        hl "mode" (by decide) (fun _ => by omega)
      exact Or.inl ⟨q, by rw [← em]; exact hm⟩
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases hs with ⟨_, _, e, _⟩ | ⟨h1, h2, e, cr⟩ | ⟨h1, h2, e, cr⟩ | ⟨h1, h2, e, cr⟩
    · omega
    · exact Or.inr ⟨k, by rw [← (corrE cr).1]; exact ht, by omega⟩
    · exact Or.inr ⟨k, by rw [← (corrE cr).1]; exact ht, by omega⟩
    · exact Or.inr ⟨k, by rw [← (corrE cr).1]; exact ht, by omega⟩

/-- **Q1, QUEUED AT THE LEVEL LENT, WITH LENDERS BESIDE THE LOOP**
(scheduler/whole4_jn.lean's `JointLentQueued`). -/
theorem joint_lent_queued : JointLentQueued n m := by
  intro hn x hr τ hq hno
  apply Classical.byContradiction
  intro hns
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  have eq : S.g "qof" τ = x.p.g "qof" τ := rel_view hR (by decide) (by decide) τ
  have el : S.g "qlv" τ = x.p.g "qlv" τ := rel_view hR (by decide) (by decide) τ
  have st : RunQueue3.Stale S.g τ :=
    ⟨by rw [eq]; exact hq, by rw [rel_lvl hR, el]; exact hns⟩
  obtain ⟨c, hc⟩ := inv.ll τ (Or.inl st)
  exact hno (seat_inside hR c τ hc.inside)

/-- **Q2, WHAT IS STALE HAS A PARTY** (`JointStaleHasParty`). -/
theorem joint_stale_has_party : JointStaleHasParty n m := by
  intro hn x hr τ hq hns
  apply Classical.byContradiction
  intro hno
  exact hns (joint_lent_queued hn x hr τ hq hno)

/-- A party that has linked a thread and not written its level is
inside a window of it. -/
theorem linking_inside {x : Joint n m} {τ : Nat} (h : linkingAt x τ) : jinside x τ := by
  rcases h with ⟨k, ht, hp⟩ | ⟨j, ht, hp⟩
  · exact Or.inr ⟨k, ht, by omega⟩
  · exact Or.inl ⟨j, ht, by omega⟩

/-- **Q3, THE LIST IS THE LEVEL'S** (`JointLentOnList`). -/
theorem joint_lent_on_list : JointLentOnList n m := by
  intro hn x hr Q hQ i τ hmem hno
  obtain ⟨Q0, hL0, hW0, -⟩ := queues_sound hn hr
  -- the lists are determined by the heads and the links
  have eQ : Q i = Q0 i :=
    Chain.unique (fun a b b' h1 h2 => by unfold JNxt at h1 h2; rw [← h1, ← h2]) (hQ.1 i) (hL0.1 i)
  have hN : NPRIO = 4 := rfl
  have hi : i = i / 4 * NPRIO + i % 4 := by rw [hN]; omega
  have hmem0 : τ ∈ Q0 (i / 4 * NPRIO + i % 4) := by rw [← hi, ← eQ]; exact hmem
  obtain ⟨hqof, hqlv⟩ := hW0.1 (i / 4) (i % 4) τ (by rw [hN]; omega) hmem0
    (fun hl => hno (linking_inside hl))
  refine ⟨hqof, ?_⟩
  have := joint_lent_queued hn x hr τ (by rw [hqof]; omega) hno
  rwa [hqlv] at this

/-- info: 'Scheduler.Whole4.joint_lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_lent_queued

/-- info: 'Scheduler.Whole4.joint_stale_has_party' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_stale_has_party

/-- info: 'Scheduler.Whole4.joint_lent_on_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_lent_on_list

end Scheduler.Whole4
