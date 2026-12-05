-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lh
import scheduler.whole4_lu

/-!
# scheduler/whole4_lm.lean

NO THREAD IS IN TWO PLACES, OF EVERY REACHABLE STATE (Linear
PEB-1171): scheduler/whole4_lu.lean's four statements, with
scheduler/whole4_lq.lean's six, read off the run queues' relation.

    one_place_all   n ≤ NCPU = 4 CPUs, any number m of lenders,
                    NWORK = 8 worker threads, NPRIO = 4 levels a
                    queue; `x` a state the loop with the lenders
                    beside it reaches ⟹ OnePlaceAll x

It is AT MOST one place. It does not say a thread is in at least
one (scheduler/whole4_lu.lean, "What this does not say").

## How

`rel_jreach` (scheduler/whole4_lj.lean) gives the wake words'
witness `L`, whose members are workers' ids, and a state `S` with
runqueue3's invariant and R. Every place the statements name has a
seat of `S` that OWNS the thread in runqueue3's sense:

    the wake lists hold it   its worker's seat, parked
                             (`wake_owner`: R's `listed`)
    a wake's hand            its worker's seat at 12, 13 or parked
                             (`hand_owner`: R's `WakeHand`)
    a CPU holds it           one of that CPU's two seats, running
                             it (`held_owner`: R's `Holds`)
    an enqueue's hand        `enq_owner`  (scheduler/whole4_lh.lean)
    a pick's hand            `pop_owner`

and a lender's moving thread is its own seat's. Then:

    P1 WakeApart   `p1_wake`   Inv.ownU, movO; QOK.ownNQ; R's
                               offHand
    P2 HandApart   `p2_hand`   Inv.ownU, movO; QOK.ownNQ; R's
                               oneHand, offHand
    P3 HeldApart   `p3_held`   Inv.ownU, movO; QOK.ownNQ
    P4 IdleOwn     `p4_idle`   RoleOK's `run` clause

An owner is one seat (`ownU`); the seats of different places are
different seats (a worker's seat is no CPU's; one CPU's seats are
not another's); a thread a lender is moving has no owner (`movO`);
an owned thread not yet linked is on no list (`ownNQ`).

P4 is not a typing argument: a seat running a thread has that
thread's state word RUNNING in `S`, and `S` reads every idle
thread's state word as BLOCKED, so no seat runs an idle thread; R
then leaves a slot holding an idle id only the CPU's own.

`apart_not_runnable` is a corollary of the statements alone.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole Scheduler.Whole4W

variable {n m : Nat}

section owners
variable {x : Joint n m} {L : Lists n} {S : Sys (Seats n m)}

theorem parked_own {τ : Nat} {c : Cpu} (h : Parked τ c) : RunQueue3.own c τ :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2, Or.inr (Or.inr h.1), h.2.1⟩)))

theorem runs_own {τ : Nat} {c : Cpu} (h : Runs τ c) (h0 : τ ≠ 0) : RunQueue3.own c τ :=
  Or.inr (Or.inr (Or.inl ⟨h.2, h0, Or.inl ⟨by have := h.1; omega, by have := h.1; omega⟩⟩))

theorem holds_runs {i τ : Nat} {c : Cpu} (h0 : τ ≠ 0) (h1 : τ ≠ i + 1) (h : Holds i τ c) :
    Runs τ c := by
  have hne : ¬ (τ = 0 ∨ τ = i + 1) := fun e => e.elim h0 h1
  unfold Holds at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h; exact h

/-- A lender moving a thread is its own seat moving it. -/
theorem lender_seat_moving (hR : R (WkOf x L) x S) (j : Fin m) (τ : Nat)
    (hm : lenderMoving (x.ag j) τ) : RunQueue3.moving (S.cpu (seatL j)) τ := by
  obtain ⟨e1, e2, _, _, _⟩ := lseat_eq hR j
  unfold lenderMoving RunQueue3.moving at hm
  unfold RunQueue3.moving
  rw [e1, e2]; exact hm

/-- **A thread the wake lists hold is owned by its worker's seat,
parked.** -/
theorem wake_owner (mem5 : ∀ τ, L.mem τ → 5 ≤ τ) (jw : JW x.p L) (hR : R (WkOf x L) x S)
    (τ : Nat) (h : onWake x L τ) :
    ∃ w, workerOf w = τ ∧ WkOf x L (workerOf w) ∧ Parked (workerOf w) (S.cpu (seatT w)) := by
  have h5 := mem5 τ h.1
  have h12 := jw.bnd τ h.1
  have hw : workerOf (⟨τ - 5, by unfold Scheduler.Loop.NWORK; omega⟩ : Fin Scheduler.Loop.NWORK)
      = τ := by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega
  have hW : WkOf x L (workerOf ⟨τ - 5, by unfold Scheduler.Loop.NWORK; omega⟩) := by
    rw [hw]; exact h
  exact ⟨_, hw, hW, hR.listed _ hW⟩

/-- **A thread in a wake's hand is owned by its worker's seat**, at
runqueue3's 12 or 13 or parked. -/
theorem hand_owner (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (hR : R (WkOf x L) x S)
    (k : Fin n) (τ : Nat) (h : wakeHand (x.p.cpu k) τ) :
    ∃ w, workerOf w = τ ∧ inWakeHand (x.p.cpu k) (workerOf w) ∧
      RunQueue3.own (S.cpu (seatT w)) (workerOf w) ∧
      ((S.cpu (seatT w)).pc = 12 ∨ (S.cpu (seatT w)).pc = 13 ∨ (S.cpu (seatT w)).pc = 151) := by
  have hin : inWakeHand (x.p.cpu k) τ := h
  obtain ⟨w, hw⟩ : ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = τ := by
    rcases h with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    · obtain ⟨w, e⟩ := worker_t hn hr k ⟨by omega, a2⟩; exact ⟨w, e.trans a3⟩
    · obtain ⟨w, e⟩ := worker_push hn hr k ⟨a1, by omega⟩; exact ⟨w, e.trans a3⟩
    · obtain ⟨w, e⟩ := worker_wc hn hr k ⟨by omega, by omega⟩; exact ⟨w, e.trans a3⟩
    · have e5 := (workers_listed hn hr).2.2.2 k ⟨a1, by omega⟩
      rw [a3] at e5
      exact ⟨⟨τ - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
        by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩
  subst hw
  refine ⟨w, rfl, hin, ?_⟩
  have hw := hR.hands k w
  rcases hin with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
  · by_cases c1 : (x.p.cpu k).pc ≤ 30
    · obtain ⟨p1, p2⟩ := hw.won ⟨a1, c1, a3, a4⟩
      exact ⟨Or.inl ⟨p2, Or.inr (Or.inl p1)⟩, Or.inl p1⟩
    · by_cases c2 : (x.p.cpu k).pc = 31
      · obtain ⟨p1, p2, _⟩ := hw.base ⟨c2, a3⟩
        exact ⟨Or.inl ⟨p2, Or.inr (Or.inr (Or.inl p1))⟩, Or.inr (Or.inl p1)⟩
      · have hP := hw.hand ⟨Or.inl ⟨by omega, a2⟩, a3⟩
        exact ⟨parked_own hP, Or.inr (Or.inr hP.1)⟩
  · have hP := hw.hand ⟨Or.inr ⟨a1, a2⟩, a3⟩
    exact ⟨parked_own hP, Or.inr (Or.inr hP.1)⟩
  · have hP := hw.drain (Or.inl ⟨a1, a3⟩)
    exact ⟨parked_own hP, Or.inr (Or.inr hP.1)⟩
  · have hP := hw.drain (Or.inr ⟨a1, a2, a3⟩)
    exact ⟨parked_own hP, Or.inr (Or.inr hP.1)⟩

/-- What a slot names, one of the CPU's two seats holds. -/
theorem slot_seat (hR : R (WkOf x L) x S) (k : Fin n) (τ : Nat)
    (hc : inSlot x.p.g (x.p.cpu k) τ) :
    ∃ c : Fin (Seats n m), (∃ b, c = nSeat b k ∨ c = oSeat b k) ∧
      Holds (x.p.cpu k).id τ (S.cpu c) := by
  obtain ⟨b, hb⟩ := hR.loop k
  rcases hc with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩
  · exact ⟨nSeat b k, ⟨b, Or.inl rfl⟩, e ▸ hb.nCur hp⟩
  · by_cases c1 : 231 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 236
    · exact ⟨oSeat b k, ⟨b, Or.inr rfl⟩, e ▸ hb.oYield c1⟩
    · exact ⟨nSeat b k, ⟨b, Or.inl rfl⟩, e ▸ hb.nPrev (by omega)⟩
  · exact ⟨oSeat b k, ⟨b, Or.inr rfl⟩, e ▸ hb.oNew hp⟩
  · exact ⟨oSeat b k, ⟨b, Or.inr rfl⟩, e ▸ hb.oNext hp⟩

/-- **A thread a CPU holds is run by one of that CPU's two seats.** -/
theorem held_owner (hR : R (WkOf x L) x S) (k : Fin n) (τ : Nat)
    (h : cpuHolds x.p.g (x.p.cpu k) τ) :
    ∃ c : Fin (Seats n m), (∃ b, c = nSeat b k ∨ c = oSeat b k) ∧ Runs τ (S.cpu c) := by
  obtain ⟨h0, h1, hc⟩ := h
  obtain ⟨c, hc', hH⟩ := slot_seat hR k τ hc
  exact ⟨c, hc', holds_runs h0 h1 hH⟩

/-- A seat of one CPU is no seat of another. -/
theorem seats_same {k k' : Fin n} {c : Fin (Seats n m)}
    (h : ∃ b, c = nSeat b k ∨ c = oSeat b k) (h' : ∃ b, c = nSeat b k' ∨ c = oSeat b k') :
    k' = k := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  refine Classical.byContradiction fun ne => ?_
  rcases hb with e | e <;> rcases hb' with e' | e'
  · exact (seats_ne_n ne b b').1 (e'.symm.trans e)
  · exact (seats_ne_n ne b b').2 (e'.symm.trans e)
  · exact (seats_ne_o ne b b').1 (e'.symm.trans e)
  · exact (seats_ne_o ne b b').2 (e'.symm.trans e)

theorem seatT_not_loop {k : Fin n} {w : Fin Scheduler.Loop.NWORK}
    (h : ∃ b, (seatT w : Fin (Seats n m)) = nSeat b k ∨ (seatT w : Fin (Seats n m)) = oSeat b k) :
    False := by
  obtain ⟨b, e | e⟩ := h
  · exact seatT_ne_n b k w e
  · exact seatT_ne_o b k w e

end owners

section three
variable {x : Joint n m} {L : Lists n} {S : Sys (Seats n m)} {Q : Nat → List Nat}

/-- P1, from R's `listed` and `offHand`, `Inv.ownU`, `Inv.movO`,
`QOK.ownNQ`. -/
theorem p1_wake (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (inv : RunQueue3.Inv S)
    (mem5 : ∀ τ, L.mem τ → 5 ≤ τ) (jw : JW x.p L) (hR : R (WkOf x L) x S)
    (hQ : RunQueue3.QOK S Q) : WakeApart x Q L := by
  intro τ h
  obtain ⟨w, hw, hW, hP⟩ := wake_owner mem5 jw hR τ h
  subst hw
  have ho := parked_own hP
  have hpc := hP.1
  refine ⟨fun i => hQ.ownNQ _ _ i ho (fun hi => by unfold RunQueue3.insDone at hi; omega),
    fun k => ⟨fun he => ?_, fun hp => ?_, fun hh => hR.offHand w hW k hh, fun hc => ?_⟩,
    fun j hm => inv.movO _ _ _ (lender_seat_moving hR j _ hm) ho⟩
  · obtain ⟨c, ho', hc⟩ := enq_owner hn hr hR k _ he
    have e := inv.ownU _ _ _ ho ho'
    rcases hc with ⟨⟨w', rfl, _, hin⟩, _⟩ | ⟨⟨b, rfl⟩, _⟩
    · exact hR.offHand w hW k hin
    · exact seatT_ne_o b k w e
  · obtain ⟨b, ho', _⟩ := pop_owner hR k _ hp
    exact seatT_ne_o b k w (inv.ownU _ _ _ ho ho')
  · obtain ⟨c, hc', hrun⟩ := held_owner hR k _ hc
    have e := inv.ownU _ _ _ ho (runs_own hrun hc.1)
    subst e
    exact seatT_not_loop hc'

/-- P2, from R's `oneHand` and `offHand`, `Inv.ownU`, `Inv.movO`,
`QOK.ownNQ`. -/
theorem p2_hand (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (inv : RunQueue3.Inv S)
    (hR : R (WkOf x L) x S) (hQ : RunQueue3.QOK S Q) : HandApart x Q L := by
  intro k τ h
  obtain ⟨w, hw, hin, ho, hpc⟩ := hand_owner hn hr hR k τ h
  subst hw
  refine ⟨fun i => hQ.ownNQ _ _ i ho (fun hi => by unfold RunQueue3.insDone at hi; omega),
    fun hW => hR.offHand w hW k hin, fun k' h' => hR.oneHand k' k w h' hin,
    fun k' => ⟨fun hp => ?_, fun hc => ?_⟩, fun k' he => ?_,
    fun j hm => inv.movO _ _ _ (lender_seat_moving hR j _ hm) ho⟩
  · obtain ⟨b, ho', _⟩ := pop_owner hR k' _ hp
    exact seatT_ne_o b k' w (inv.ownU _ _ _ ho ho')
  · obtain ⟨c, hc', hrun⟩ := held_owner hR k' _ hc
    have e := inv.ownU _ _ _ ho (runs_own hrun hc.1)
    subst e
    exact seatT_not_loop hc'
  · obtain ⟨c, ho', hc⟩ := enq_owner hn hr hR k' _ he
    have e := inv.ownU _ _ _ ho ho'
    rcases hc with ⟨⟨w', rfl, _, hin'⟩, _⟩ | ⟨⟨b, rfl⟩, _⟩
    · exact hR.oneHand k' k w hin' hin
    · exact absurd e (seatT_ne_o b k' w)

/-- P3, from R's `Holds` clauses, `Inv.ownU`, `Inv.movO`,
`QOK.ownNQ`. -/
theorem p3_held (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (inv : RunQueue3.Inv S)
    (mem5 : ∀ τ, L.mem τ → 5 ≤ τ) (jw : JW x.p L) (hR : R (WkOf x L) x S)
    (hQ : RunQueue3.QOK S Q) : HeldApart x Q L := by
  intro k τ h
  obtain ⟨c, hc, hrun⟩ := held_owner hR k τ h
  have ho := runs_own hrun h.1
  have hpc := hrun.1
  refine ⟨fun i => hQ.ownNQ _ _ i ho (fun hi => by unfold RunQueue3.insDone at hi; omega),
    fun hW => ?_, fun k' h' => ?_, fun k' => ⟨fun hp => ?_, fun hh => ?_⟩, fun k' he => ?_,
    fun j hm => inv.movO _ _ _ (lender_seat_moving hR j _ hm) ho⟩
  · obtain ⟨w, hw, _, hP⟩ := wake_owner mem5 jw hR τ hW
    subst hw
    have e := inv.ownU _ _ _ (parked_own hP) ho
    subst e
    exact seatT_not_loop hc
  · obtain ⟨c', hc', hrun'⟩ := held_owner hR k' τ h'
    have e := inv.ownU _ _ _ ho (runs_own hrun' h'.1)
    subst e
    exact seats_same hc hc'
  · obtain ⟨b, ho', p1, _⟩ := pop_owner hR k' τ hp
    have e := inv.ownU _ _ _ ho ho'
    subst e; omega
  · obtain ⟨w, hw, _, ho', _⟩ := hand_owner hn hr hR k' τ hh
    subst hw
    have e := inv.ownU _ _ _ ho' ho
    subst e
    exact seatT_not_loop hc
  · obtain ⟨c', ho', hc'⟩ := enq_owner hn hr hR k' τ he
    have e := inv.ownU _ _ _ ho ho'
    subst e
    rcases hc' with ⟨⟨w', e', _, _⟩, _⟩ | ⟨⟨b', e'⟩, q⟩
    · subst e'; exact (seatT_not_loop hc).elim
    · have hk : k' = k := seats_same hc ⟨b', Or.inr e'⟩
      subst hk
      rcases q with ⟨_, q1, q2⟩ | ⟨q1, _, _⟩
      · exact ⟨rfl, q1, q2⟩
      · omega

/-- P4, from `RoleOK`'s `run` clause: a seat running a thread has
its state word RUNNING in the related state, and the related
state reads every idle thread's state word as BLOCKED. So no seat
runs an idle thread, and R's `Holds` then says the slot's thread
is the CPU's own. -/
theorem p4_idle (inv : RunQueue3.Inv S) (hR : R (WkOf x L) x S) : IdleOwn x := by
  intro k τ hs h1 h2
  obtain ⟨c, _, hH⟩ := slot_seat hR k τ hs
  refine Classical.byContradiction fun hne => ?_
  have hrun := holds_runs (by omega) hne hH
  have hst := (inv.roles c).2.2.1 τ ⟨hrun.2, by omega,
    Or.inl ⟨by have := hrun.1; omega, by have := hrun.1; omega⟩⟩
  rw [rel_state_idle hR ⟨h1, h2⟩] at hst
  exact absurd hst (by decide)

end three

/-- A corollary of the statements alone: a thread the wake lists
hold, one in a wake's hand and one a CPU holds are not RUNNABLE
(S5 would put a RUNNABLE thread on a list, in a pick's hand or in
a lender's, and P1 to P3 exclude each). -/
theorem apart_not_runnable {x : Joint n m} {Q : Nat → List Nat} {L : Lists n}
    (h5 : RunnableOK x Q) (h1 : WakeApart x Q L) (h2 : HandApart x Q L) (h3 : HeldApart x Q L)
    (τ : Nat)
    (hpl : onWake x L τ ∨ (∃ k, wakeHand (x.p.cpu k) τ) ∨ ∃ k, cpuHolds x.p.g (x.p.cpu k) τ) :
    x.p.g "state" τ ≠ Threads.RUNNABLE := by
  intro hs
  rcases h5.1 τ hs with ⟨i, hi⟩ | ⟨k', hp⟩ | ⟨j, hm⟩ <;>
    rcases hpl with a | ⟨k, a⟩ | ⟨k, a⟩
  · exact (h1 τ a).1 i hi
  · exact (h2 k τ a).1 i hi
  · exact (h3 k τ a).1 i hi
  · exact ((h1 τ a).2.1 k').2.1 hp
  · exact ((h2 k τ a).2.2.2.1 k').1 hp
  · exact ((h3 k τ a).2.2.2.1 k').1 hp
  · exact (h1 τ a).2.2 j hm
  · exact (h2 k τ a).2.2.2.2.2 j hm
  · exact (h3 k τ a).2.2.2.2.2 j hm

/-- **NO THREAD IN TWO PLACES, OF EVERY REACHABLE STATE.** At most
NCPU = 4 CPUs, NWORK = 8 worker threads, NPRIO = 4 levels a queue,
any number of lenders: every state the loop reaches with the
lenders beside it has a witness of its run queues' lists and one of
its wake words for which scheduler/whole4_lq.lean's six statements
and scheduler/whole4_lu.lean's four hold: no thread is in two
places. (Not: every thread is in one.) -/
theorem one_place_all (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    OnePlaceAll x := by
  obtain ⟨L, S, jw, mem5, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  exact ⟨Q, L, ⟨s1_lists hR hQ, s2_words hR hQ, s3_lender inv hR hQ, s4_fresh hn hr inv hR hQ,
    s5_runnable hn hr hR hQ, s6_one hn hr inv hR hQ⟩, jw, p1_wake hn hr inv mem5 jw hR hQ,
    p2_hand hn hr inv hR hQ, p3_held hn hr inv mem5 jw hR hQ, p4_idle inv hR⟩

/-- info: 'Scheduler.Whole4.one_place_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_place_all

end Scheduler.Whole4
