-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_ll

/-!
# scheduler/whole4_lc.lean

The loop's four stretches as cases of "every step keeps R" (Linear
PEB-1171): the pick (pcs 168 to 197), the yield's enqueue (252 to
285), the arrival's (40 to 73) and the drain's (100 to 133), each
with its release: 132 pcs. The boundary pcs and the wake lists are
not here, and NO REACHABLE-STATE THEOREM OF THE LISTS FOLLOWS FROM
THIS FILE.

WHAT THESE EIGHT THEOREMS NEED BESIDE THEM. R's clause for a
stretch asks corresponding locals over the stretch's whole
vocabulary, and a seat's dead locals are its own history's; so no
state satisfies the clause until a step that ENTERS the stretch is
proved to establish it. The entries are scheduler/whole4_le.lean's,
by scheduler/whole4_lx.lean's re-seating lemma, against this same
R. By stretch:

    stretch    entry                      body      release
    pick       R_pick_enter   (167)       R_pick    R_pick_rel
    yield      R_yield_enter  (250, 251)  R_yield   R_yield_rel
    arrival    R_arrive_enter (38, 39)    R_arrive  R_arrive_rel
    drain      R_drain_enter  (98, 99)    R_drain   R_drain_rel

All twelve are against R as scheduler/whole4_lr.lean now writes
it (the arrival's and the drain's four were re-proved when the
enqueue moved from the worker's seat to the CPU's own; the pick's
and the yield's four re-checked, their proofs unchanged but for the
two new clauses, empty at their pcs).

The clauses the entries start FROM: the arrival's starts from a
worker's seat parked with the thread (`WakeHand.hand`), which the
wake's compare-and-swap at 25 and then 30, 31 establish: PROVED,
scheduler/whole4_lk.lean. The drain's starts from `WakeHand.drain`,
which the drain's take at 91 establishes: PROVED,
scheduler/whole4_lg.lean. So all four stretches are proved entry,
body and release from clauses that proved steps establish.

In a stretch the loop's instruction IS runqueue3's
(scheduler/whole4_ls.lean, `pick_ok`, `siteC_ok`), and R has a seat
of the related state at runqueue3's matching pc with corresponding
locals. So the related state takes the same step at that seat
(`lockstep`, of the viewed store, scheduler/whole4_lv.lean), has
runqueue3's invariant after it by `RunQueue3.inv_step`, and R holds
again with the seat one instruction on:

    R_pick        168..196: the picking seat, 149 below
    R_yield       252..284: the seat that held the thread, 99 below
    R_pick_rel    197: the release, then the seat WALKS runqueue3's
                  test on: 49, 50 and, with no thread found, 62,
                  63, 151, 189, 190 to rest (`walk49_rest`); with one
                  found it stops at the `running` label holding it
                  (`walk49_run`)
    R_yield_rel   285: the release, then 187, 188, 189, 190 to
                  rest (`walk187`)
    R_arrive      40..72 and R_arrive_rel 73: the arrival's
                  enqueue, the CPU's other seat 113 above (the
                  worker's seat handed it the thread at the entry;
                  scheduler/whole4_lr.lean says why)
    R_drain       100..132 and R_drain_rel 133: the drain's, the
                  CPU's other seat 53 above

A walk is steps of runqueue3's own program at the seat; the
invariant follows it by `inv_stepsK`. None of these steps is at pc
72.

At the pick's release with a thread found, R's clause for the pick's
hand (`Holds`) puts the seat at rest for the CPU's own idle thread
and at `running` for any other; that the thread found is no idle
thread is scheduler/whole4_lz.lean's `no_idle_listed`, used here of
the state after the step.

That an enqueue's `et` is a worker's id, so that there is a seat to
take the step, is scheduler/whole4_lo.lean's for the arrival (its
`et` is the woken `t`, 5 to 12) and scheduler/whole4_lz.lean's
`workers_listed` for the drain (its `et` came off a wake list: NONE
or a worker's id by the typing, and not NONE by whole4_lo.lean).

`R_of_tseat` is what the two worker's-seat cases share: R after a
step of a CPU that has worker `w`'s thread in a wake hand, the
related state changed at `w`'s seat alone. It is here that R's
clauses `oneHand` and `offHand` are used: no other CPU's clause and
no wake list's speaks of that seat.

`R_of_seats` is the part the pick's and the yield's cases share and
the boundary cases will: R after a step of CPU `k`, given what the
step did to `k`'s own clauses, the related state changed at `k`'s
two seats at most.
Every other CPU's clauses, every lender's and every worker seat's
read what they read, because no CPU writes another's words
(scheduler/whole4_lw.lean, `own_frame`) and the seats are distinct
CPUs of the related state.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The seats are distinct -/

/-- Closes a goal that two seats differ, by their indices. -/
local macro "seat_ne" : tactic => `(tactic|
  (intro h
   have hv := congrArg Fin.val h
   simp only [seatA, seatB, seatL, seatT] at hv
   omega))

theorem seatA_ne_B (k k' : Fin n) : (seatA k : Fin (Seats n m)) ≠ seatB k' := by
  have := k.isLt; seat_ne
theorem seatA_ne_T (k : Fin n) (w : Fin Scheduler.Loop.NWORK) :
    (seatA k : Fin (Seats n m)) ≠ seatT w := by
  have := k.isLt; seat_ne
theorem seatB_ne_T (k : Fin n) (w : Fin Scheduler.Loop.NWORK) :
    (seatB k : Fin (Seats n m)) ≠ seatT w := by
  have := k.isLt; seat_ne
theorem seatA_ne {k k' : Fin n} (h : k' ≠ k) : (seatA k' : Fin (Seats n m)) ≠ seatA k := by
  intro e
  have hv := congrArg Fin.val e
  simp only [seatA] at hv
  exact h (Fin.ext hv)
theorem seatB_ne {k k' : Fin n} (h : k' ≠ k) : (seatB k' : Fin (Seats n m)) ≠ seatB k := by
  intro e
  have hv := congrArg Fin.val e
  simp only [seatB] at hv
  exact h (Fin.ext (by omega))

/-- The seat of CPU `k` that holds its thread, and the other. -/
def nSeat (b : Bool) (k : Fin n) : Fin (Seats n m) := if b then seatA k else seatB k
def oSeat (b : Bool) (k : Fin n) : Fin (Seats n m) := if b then seatB k else seatA k

theorem nSeat_ne_o (b : Bool) (k : Fin n) : (nSeat b k : Fin (Seats n m)) ≠ oSeat b k := by
  cases b
  · exact (seatA_ne_B k k).symm
  · exact seatA_ne_B k k
theorem oSeat_ne_L (b : Bool) (k : Fin n) (j : Fin m) :
    (oSeat b k : Fin (Seats n m)) ≠ seatL j := by
  cases b
  · exact seatA_ne_L k j
  · exact seatB_ne_L k j
theorem seatL_ne_o (b : Bool) (k : Fin n) (j : Fin m) :
    (seatL j : Fin (Seats n m)) ≠ oSeat b k := (oSeat_ne_L b k j).symm
theorem seatT_ne_o (b : Bool) (k : Fin n) (w : Fin Scheduler.Loop.NWORK) :
    (seatT w : Fin (Seats n m)) ≠ oSeat b k := by
  cases b
  · exact (seatA_ne_T k w).symm
  · exact (seatB_ne_T k w).symm
/-- Another CPU's two seats are not this CPU's picking seat. -/
theorem seats_ne_o {k k' : Fin n} (h : k' ≠ k) (b b' : Bool) :
    (nSeat b' k' : Fin (Seats n m)) ≠ oSeat b k ∧ (oSeat b' k' : Fin (Seats n m)) ≠ oSeat b k := by
  cases b <;> cases b' <;>
    exact ⟨by first | exact seatA_ne h | exact seatB_ne h | exact seatA_ne_B _ _ |
                exact (seatA_ne_B _ _).symm,
           by first | exact seatA_ne h | exact seatB_ne h | exact seatA_ne_B _ _ |
                exact (seatA_ne_B _ _).symm⟩

theorem nSeat_ne_L (b : Bool) (k : Fin n) (j : Fin m) :
    (nSeat b k : Fin (Seats n m)) ≠ seatL j := by
  cases b
  · exact seatB_ne_L k j
  · exact seatA_ne_L k j
theorem seatT_ne_n (b : Bool) (k : Fin n) (w : Fin Scheduler.Loop.NWORK) :
    (seatT w : Fin (Seats n m)) ≠ nSeat b k := by
  cases b
  · exact (seatB_ne_T k w).symm
  · exact (seatA_ne_T k w).symm
/-- Another CPU's two seats are not this CPU's holding seat. -/
theorem seats_ne_n {k k' : Fin n} (h : k' ≠ k) (b b' : Bool) :
    (nSeat b' k' : Fin (Seats n m)) ≠ nSeat b k ∧ (oSeat b' k' : Fin (Seats n m)) ≠ nSeat b k := by
  cases b <;> cases b' <;>
    exact ⟨by first | exact seatA_ne h | exact seatB_ne h | exact seatA_ne_B _ _ |
                exact (seatA_ne_B _ _).symm,
           by first | exact seatA_ne h | exact seatB_ne h | exact seatA_ne_B _ _ |
                exact (seatA_ne_B _ _).symm⟩

/-! ## A step of the loop that moves only its own CPU's seats -/

/-- **R after a step of CPU `k` of the loop, given what the step did
to `k`'s own clauses.** The related state `S'` differs from `S` at
`k`'s two seats at most and holds the view of the new store; the
caller supplies `k`'s seat clause, its wake-hand clauses and that no
hand of `k` was dropped. Every other CPU, every lender and every
worker's seat reads what it read: no CPU writes another's words
(scheduler/whole4_lw.lean). -/
theorem R_of_seats {Wk : Nat → Prop} {x : Joint n m} {S S' : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (k : Fin n) (v : Nat) (b : Bool)
    (hstore : S'.g = viewG (step prog x.p k v).g)
    (hother : ∀ c : Fin (Seats n m), c ≠ nSeat b k → c ≠ oSeat b k → S'.cpu c = S.cpu c)
    (hseat : ∃ b', LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k)
      (S'.cpu (nSeat b' k)) (S'.cpu (oSeat b' k)))
    (hhand : ∀ w, WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S.cpu (seatT w)))
    (hkeep : ∀ τ, inWakeHand (x.p.cpu k) τ → inWakeHand ((step prog x.p k v).cpu k) τ)
    (hback : ∀ τ, inWakeHand ((step prog x.p k v).cpu k) τ → inWakeHand (x.p.cpu k) τ) :
    R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  have own := own_jreach hr
  have eT : ∀ w, S'.cpu (seatT w) = S.cpu (seatT w) := fun w =>
    hother _ (seatT_ne_n b k w) (seatT_ne_o b k w)
  have lift : ∀ k' τ, inWakeHand ((step prog x.p k v).cpu k') τ → inWakeHand (x.p.cpu k') τ :=
    fun k' τ hk' => by
      by_cases e : k' = k
      · subst e; exact hback τ hk'
      · rw [step_cpu_other prog x.p k k' v e] at hk'; exact hk'
  refine ⟨hstore, fun j => ?_, fun k' => ?_, fun k' w => ?_, fun w hW => ?_, fun w hne => ?_,
    fun k1 k2 w h1 h2 => h.oneHand k1 k2 w (lift _ _ h1) (lift _ _ h2),
    fun w hW k1 hk1 => h.offHand w hW k1 (lift _ _ hk1)⟩
  · rw [hother _ (nSeat_ne_L b k j).symm (seatL_ne_o b k j)]; exact h.lend j
  · by_cases hk' : k' = k
    · subst hk'; exact hseat
    · obtain ⟨b', hb'⟩ := h.loop k'
      refine ⟨b', ?_⟩
      show LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k') (S'.cpu (nSeat b' k'))
        (S'.cpu (oSeat b' k'))
      rw [hother _ (seats_ne_n hk' b b').1 (seats_ne_o hk' b b').1,
        hother _ (seats_ne_n hk' b b').2 (seats_ne_o hk' b b').2,
        step_cpu_other prog x.p k k' v hk']
      have ne : (x.p.cpu k').id ≠ k.val := by
        rw [ids k']; exact fun e => hk' (Fin.ext e)
      exact hb'.of_g (own_frame ids own k v rfl ne) (own_frame ids own k v rfl ne)
        (own_frame ids own k v rfl ne)
  · rw [eT w]
    by_cases hk' : k' = k
    · subst hk'; exact hhand w
    · show WakeHand ((step prog x.p k v).cpu k') _ _
      rw [step_cpu_other prog x.p k k' v hk']; exact h.hands k' w
  · rw [eT w]; exact h.listed w hW
  · rw [eT w] at hne
    rcases h.idleT w hne with ⟨k', hk'⟩ | hW
    · refine Or.inl ⟨k', ?_⟩
      by_cases e : k' = k
      · subst e; exact hkeep _ hk'
      · show inWakeHand ((step prog x.p k v).cpu k') _
        rw [step_cpu_other prog x.p k k' v e]; exact hk'
    · exact Or.inr hW

/-! ## The pick, in step -/

/-- Inside the pick short of its release: the instruction is plain,
stays in the pick and writes none of the CPU's own words. -/
private theorem pick_tbl :
    allPcs prog 299 (fun p => !(168 ≤ p && p ≤ 196))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        (i.succs p).all (fun q => 169 ≤ q && q ≤ 197)) = true := by decide +kernel

/-- **A step of the pick short of its release keeps R**: the picking
seat takes runqueue3's step at its own pc, 134 below. -/
theorem R_pick (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : 168 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 196) :
    ∃ c : Fin (Seats n m), (S.cpu c).pc + 149 = (x.p.cpu k).pc ∧
      Corr Scheduler.Whole.renP PV (x.p.cpu k) (S.cpu c) ∧
      RunQueue3.InvL (step RunQueue3.prog S c v) ∧
      R Wk { x with p := step prog x.p k v } (step RunQueue3.prog S c v) := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oPick ⟨hp.1, by omega⟩
  refine ⟨oSeat b k, hpc, hcorr, RunQueue3.invl_step S _ v inv, ?_⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get pick_tbl (by omega : (x.p.cpu k).pc < 299)
    (by simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq := hsucc _ (step_pc_succs (v := v) hi pl)
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hin : inStep (x.p.cpu k).pc = true := by
    simp only [inStep, inStretch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hv := loop_view_reach hn hr k v hin
  obtain ⟨l1, l2, l3⟩ := lockstep pick_ok renP_inj (fun p _ _ => rfl) (viewed x.p) S k
    (oSeat b k) v h.store (by show 19 ≤ (S.cpu (if b then seatB k else seatA k)).pc; omega)
    (by show (S.cpu (if b then seatB k else seatA k)).pc < 19 + 31; omega)
    (by show (x.p.cpu k).pc = (S.cpu (if b then seatB k else seatA k)).pc + 149; omega) hcorr
  rw [hv] at l1 l2 l3
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine R_of_seats hr h k v b l1 (fun c _ hc => other c hc) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by show _ + 149 = _; exact l3.symm, l2⟩
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- info: 'Scheduler.Whole4.R_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_pick

/-! ## The yield's enqueue, in step -/

private theorem yield_tbl :
    allPcs prog 299 (fun p => !(252 ≤ p && p ≤ 284))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        (i.succs p).all (fun q => 253 ≤ q && q ≤ 285)) = true := by decide +kernel

/-- **A step of the yield's enqueue short of its release keeps R**:
the seat that held the thread takes runqueue3's step at its own pc,
84 below. -/
theorem R_yield (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : 252 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 284) :
    ∃ c : Fin (Seats n m), (S.cpu c).pc + 99 = (x.p.cpu k).pc ∧
      Corr enqueueLocal EV (x.p.cpu k) (S.cpu c) ∧
      RunQueue3.InvL (step RunQueue3.prog S c v) ∧
      R Wk { x with p := step prog x.p k v } (step RunQueue3.prog S c v) := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oEnq ⟨hp.1, by omega⟩
  refine ⟨oSeat b k, hpc, hcorr, RunQueue3.invl_step S _ v inv, ?_⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get yield_tbl (by omega : (x.p.cpu k).pc < 299)
    (by simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq := hsucc _ (step_pc_succs (v := v) hi pl)
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hin : inStep (x.p.cpu k).pc = true := by
    simp only [inStep, inStretch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hv := loop_view_reach hn hr k v hin
  obtain ⟨l1, l2, l3⟩ := lockstep siteC_ok enqueueLocal_inj (fun p _ _ => rfl) (viewed x.p) S k
    (oSeat b k) v h.store (by show 153 ≤ (S.cpu (if b then seatB k else seatA k)).pc; omega)
    (by show (S.cpu (if b then seatB k else seatA k)).pc < 153 + 35; omega)
    (by show (x.p.cpu k).pc = (S.cpu (if b then seatB k else seatA k)).pc + 99; omega) hcorr
  rw [hv] at l1 l2 l3
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine R_of_seats hr h k v b l1 (fun c _ hc => other c hc) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by show _ + 99 = _; exact l3.symm, l2⟩
    · intro hq'; omega
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-! ## The seats' walks from a release -/

/-- From the pick's release with a thread: runqueue3's 49 and 50, to
the `running` label, holding it. -/
theorem walk49_run {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 49)
    (ht : (S.cpu i).l "t" ≠ 0) :
    stepsK RunQueue3.prog i S [0, 0] =
      { S with cpu := (upd S.cpu i (walkC (S.cpu i) 51 (S.cpu i).l)) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 50 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 50 (S.cpu i).l) 0
      (ins := .prim "preempt_enable") (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 50 (S.cpu i).l) (walkC (S.cpu i) 51 (S.cpu i).l) 0
    (ins := .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 62)
    (by rw [RunQueue3.prog_eq]; rfl) rfl
    (by simp [execInstr, Cond.eval, Expr.eval, walkC, ht])
  simp only [stepsK_cons, stepsK_nil, h1, h2]

/-- From the pick's release with none: 49, 50, 62, 63, 151, 189 (the
test's choice of a pick's limit, here 0), 190, to rest. -/
theorem walk49_rest {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 49)
    (ht : (S.cpu i).l "t" = 0) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0, 0, 0, 0] =
      { S with
        cpu := (upd S.cpu i (walkC (S.cpu i) 0 (upd (upd (S.cpu i).l "mode" 0) "lw" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 50 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 50 (S.cpu i).l) 0
      (ins := .prim "preempt_enable") (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 50 (S.cpu i).l) (walkC (S.cpu i) 62 (S.cpu i).l) 0
    (ins := .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 62)
    (by rw [RunQueue3.prog_eq]; rfl) rfl
    (by simp [execInstr, Cond.eval, Expr.eval, walkC, ht])
  have h3 := seated_step S i (walkC (S.cpu i) 62 (S.cpu i).l)
    (walkC (S.cpu i) 63 (upd (S.cpu i).l "mode" 0)) 0 (ins := .assign "mode" (.lit 0))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 63 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 0)) 0
    (ins := .br (.lt (.lit 1) (.var "mode")) 151)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h5 := seated_step S i (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 189 (upd (S.cpu i).l "mode" 0)) 0
    (ins := .br (.eq (.var "mode") (.lit 1)) 189)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h6 := seated_step S i (walkC (S.cpu i) 189 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 190 (upd (upd (S.cpu i).l "mode" 0) "lw" 0)) 0
    (ins := .choose "lw" (.lit 4))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h7 := seated_step S i (walkC (S.cpu i) 190 (upd (upd (S.cpu i).l "mode" 0) "lw" 0))
    (walkC (S.cpu i) 0 (upd (upd (S.cpu i).l "mode" 0) "lw" 0)) 0 (ins := .jmp 0)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h5, h6, h7]

/-- From an enqueue's release: 187, 188, 189 (the test's choice of a
pick's limit, here 0), 190, to rest. -/
theorem walk187 {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 187) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0] =
      { S with cpu := (upd S.cpu i (walkC (S.cpu i) 0 (upd (S.cpu i).l "lw" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 188 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 188 (S.cpu i).l) 0
      (ins := .prim "preempt_enable") (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 188 (S.cpu i).l) (walkC (S.cpu i) 189 (S.cpu i).l) 0
    (ins := .jmp 189) (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 189 (S.cpu i).l)
    (walkC (S.cpu i) 190 (upd (S.cpu i).l "lw" 0)) 0 (ins := .choose "lw" (.lit 4))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 190 (upd (S.cpu i).l "lw" 0))
    (walkC (S.cpu i) 0 (upd (S.cpu i).l "lw" 0)) 0 (ins := .jmp 0)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4]

/-! ## The releases -/

private theorem rel_tbl :
    allPcs prog 299 (fun p => !(p == 73 || p == 133 || p == 197 || p == 285))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        (i.succs p).all (fun q => q == p + 1)) = true := by decide +kernel

/-- **The pick's release keeps R**: the picking seat takes
runqueue3's release and walks on, to rest if it found no thread, to
the `running` label holding the thread if it found one. -/
theorem R_pick_rel (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 197) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oPick ⟨by omega, by omega⟩
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  obtain ⟨i, hi, chk⟩ := allPcs_get rel_tbl (by omega : (x.p.cpu k).pc < 299) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 198 := by
    rw [hsucc _ (step_pc_succs (v := v) hi pl), hp]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  obtain ⟨l1, l2, l3⟩ := lockstep pick_ok renP_inj (fun p _ _ => rfl) (viewed x.p) S k
    (oSeat b k) v h.store (by show 19 ≤ (S.cpu (if b then seatB k else seatA k)).pc; omega)
    (by show (S.cpu (if b then seatB k else seatA k)).pc < 19 + 31; omega)
    (by show (x.p.cpu k).pc = (S.cpu (if b then seatB k else seatA k)).pc + 149; omega) hcorr
  rw [hv] at l1 l2 l3
  have l3' : (step prog x.p k v).cpu k = (viewed (step prog x.p k v)).cpu k := rfl
  have hc1 : ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc = 49 := by
    have : ((step prog x.p k v).cpu k).pc =
        ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc + 149 := l3
    omega
  have hnext : ((step prog x.p k v).cpu k).l "next" =
      ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).l "t" := l2 "t" (by decide)
  have inv1 := RunQueue3.invl_step S (oSeat b k) v inv
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  have hhand : ∀ w, WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S.cpu (seatT w)) :=
    fun w => by constructor <;> intro hq' <;> omega
  have hkeep : ∀ τ, inWakeHand (x.p.cpu k) τ → inWakeHand ((step prog x.p k v).cpu k) τ :=
    fun τ hτ => by unfold inWakeHand at hτ; omega
  have hback : ∀ τ, inWakeHand ((step prog x.p k v).cpu k) τ → inWakeHand (x.p.cpu k) τ :=
    fun τ hτ => by unfold inWakeHand at hτ; omega
  by_cases ht : ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).l "t" = 0
  · refine ⟨stepsK RunQueue3.prog (oSeat b k) (step RunQueue3.prog S (oSeat b k) v)
      [0, 0, 0, 0, 0, 0, 0], inv_stepsK _ _ _ inv1, ?_⟩
    rw [walk49_rest _ _ hc1 ht]
    refine R_of_seats hr h k v b l1 (fun c _ hc => ?_) ⟨b, ?_⟩ hhand hkeep hback
    · simp only [upd_ne _ _ _ _ hc]; exact other c hc
    · simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
      rw [other _ (nSeat_ne_o b k)]
      constructor
      · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro _; rw [hnext, ht]; simp [Holds, Rest, walkC]
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
  · refine ⟨stepsK RunQueue3.prog (oSeat b k) (step RunQueue3.prog S (oSeat b k) v) [0, 0],
      inv_stepsK _ _ _ inv1, ?_⟩
    rw [walk49_run _ _ hc1 ht]
    -- the thread picked is no idle thread, so not this CPU's
    have hreach : JReach { x with p := step prog x.p k v } := JReach.step hr (JStep.prog k v)
    have hni := (no_idle_listed hn hreach).2.2.2.1 k
      (by show 163 ≤ ((step prog x.p k v).cpu k).pc ∧ ((step prog x.p k v).cpu k).pc ≤ 221
          omega)
    have hne : ((step prog x.p k v).cpu k).l "next" ≠ ((step prog x.p k v).cpu k).id + 1 := by
      intro e
      apply hni
      show Idle (((step prog x.p k v).cpu k).l "next")
      rw [e, hid, ids k]
      have := k.isLt
      exact ⟨by omega, by unfold Scheduler.Loop.NCPU at hn ⊢; omega⟩
    refine R_of_seats hr h k v b l1 (fun c _ hc => ?_) ⟨b, ?_⟩ hhand hkeep hback
    · simp only [upd_ne _ _ _ _ hc]; exact other c hc
    · simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
      rw [other _ (nSeat_ne_o b k)]
      constructor
      · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro _
        have h0 : ((step prog x.p k v).cpu k).l "next" ≠ 0 := by rw [hnext]; exact ht
        have hH : ∀ c : Cpu, Runs (((step prog x.p k v).cpu k).l "next") c →
            Holds ((step prog x.p k v).cpu k).id (((step prog x.p k v).cpu k).l "next") c :=
          fun c hc => by unfold Holds; simp [h0, hne]; exact hc
        exact hH _ ⟨rfl, hnext.symm⟩
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega
      · intro hq'; omega

/-- **The yield's release keeps R**: the seat that held the thread
takes runqueue3's release and walks to rest. -/
theorem R_yield_rel (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 285) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oEnq ⟨by omega, by omega⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get rel_tbl (by omega : (x.p.cpu k).pc < 299) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 286 := by
    rw [hsucc _ (step_pc_succs (v := v) hi pl), hp]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  obtain ⟨l1, l2, l3⟩ := lockstep siteC_ok enqueueLocal_inj (fun p _ _ => rfl) (viewed x.p) S k
    (oSeat b k) v h.store (by show 153 ≤ (S.cpu (if b then seatB k else seatA k)).pc; omega)
    (by show (S.cpu (if b then seatB k else seatA k)).pc < 153 + 35; omega)
    (by show (x.p.cpu k).pc = (S.cpu (if b then seatB k else seatA k)).pc + 99; omega) hcorr
  rw [hv] at l1 l2 l3
  have hc1 : ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc = 187 := by
    have : ((step prog x.p k v).cpu k).pc =
        ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc + 99 := l3
    omega
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine ⟨stepsK RunQueue3.prog (oSeat b k) (step RunQueue3.prog S (oSeat b k) v) [0, 0, 0, 0],
    inv_stepsK _ _ _ (RunQueue3.invl_step S (oSeat b k) v inv), ?_⟩
  rw [walk187 _ _ hc1]
  refine R_of_seats hr h k v b l1 (fun c _ hc => ?_) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · simp only [upd_ne _ _ _ _ hc]; exact other c hc
  · simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
    rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro _; simp [Rest, walkC]
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- info: 'Scheduler.Whole4.R_pick_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_pick_rel

/-- info: 'Scheduler.Whole4.R_yield_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_yield_rel

/-! ## A step of the loop that concerns a worker's seat -/

theorem seatT_ne {w w' : Fin Scheduler.Loop.NWORK} (h : w' ≠ w) :
    (seatT w' : Fin (Seats n m)) ≠ seatT w := by
  intro e
  have hv := congrArg Fin.val e
  simp only [seatT] at hv
  exact h (Fin.ext (by omega))

theorem workerOf_inj {w w' : Fin Scheduler.Loop.NWORK} (h : workerOf w' = workerOf w) : w' = w :=
  Fin.ext (by unfold workerOf at h; omega)

/-- A CPU has at most one thread in a wake hand. -/
theorem inWakeHand_unique {lc : Cpu} {τ τ' : Nat} (h : inWakeHand lc τ) (h' : inWakeHand lc τ') :
    τ = τ' := by
  rcases h with ⟨a1, a2, ha, _⟩ | ⟨a1, a2, ha⟩ | ⟨a1, ha⟩ | ⟨a1, a2, ha⟩ <;>
  rcases h' with ⟨b1, b2, hb, _⟩ | ⟨b1, b2, hb⟩ | ⟨b1, hb⟩ | ⟨b1, b2, hb⟩ <;>
  first
  | exact ha.symm.trans hb
  | omega

/-- A CPU with no wake hand on `τ` asks nothing of `τ`'s seat. -/
theorem WakeHand.vac {lc : Cpu} {τ : Nat} (hno : ¬ inWakeHand lc τ) (T : Cpu) : WakeHand lc τ T := by
  constructor
  · rintro ⟨h1, h2, ht, ho⟩; exact absurd (Or.inl ⟨h1, by omega, ht, ho⟩) hno
  · rintro ⟨h1, ht⟩; exact absurd (Or.inl ⟨by omega, by omega, ht, fun e => by omega⟩) hno
  · rintro ⟨h1 | h1, ht⟩
    · exact absurd (Or.inl ⟨by omega, by omega, ht, fun e => by omega⟩) hno
    · exact absurd (Or.inr (Or.inl ⟨h1.1, h1.2, ht⟩)) hno
  · rintro (⟨h1, ht⟩ | ⟨h1, h2, ht⟩)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨h1, ht⟩))) hno
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨h1, h2, ht⟩))) hno

/-- **R after a step of CPU `k` that concerns worker `w`'s thread**:
the related state changed at `w`'s seat and at `k`'s own two seats
alone. No other CPU has that thread in a wake hand and the wake
lists do not hold it (the caller says why: `k` had it in hand, or
`w`'s seat was at rest). The caller supplies `k`'s clauses after
the step; every other CPU's and every other worker's are as they
were. -/
theorem R_of_hand {Wk : Nat → Prop} {x : Joint n m} {S S' : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (k : Fin n) (v : Nat) (w : Fin Scheduler.Loop.NWORK) (b : Bool)
    (hstore : S'.g = viewG (step prog x.p k v).g)
    (hother : ∀ c : Fin (Seats n m), c ≠ seatT w → c ≠ nSeat b k → c ≠ oSeat b k →
      S'.cpu c = S.cpu c)
    (hsolo : ∀ k', k' ≠ k → ¬ inWakeHand (x.p.cpu k') (workerOf w))
    (hnW : ¬ Wk (workerOf w))
    (hseat : LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k)
      (S'.cpu (nSeat b k)) (S'.cpu (oSeat b k)))
    (hhandw : WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S'.cpu (seatT w)))
    (hrest : ¬ Rest (S'.cpu (seatT w)) → inWakeHand ((step prog x.p k v).cpu k) (workerOf w))
    (hkeepO : ∀ w', w' ≠ w → (inWakeHand (x.p.cpu k) (workerOf w') ↔
      inWakeHand ((step prog x.p k v).cpu k) (workerOf w')))
    (hhandO : ∀ w', w' ≠ w →
      WakeHand ((step prog x.p k v).cpu k) (workerOf w') (S.cpu (seatT w'))) :
    R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨ids, _, _⟩ := boot_jreach hr
  have own := own_jreach hr
  have eT : ∀ w', w' ≠ w → S'.cpu (seatT w') = S.cpu (seatT w') := fun w' hw' =>
    hother _ (seatT_ne hw') (seatT_ne_n b k w') (seatT_ne_o b k w')
  -- another worker's hand after the step was held before it
  have lift : ∀ k' w', w' ≠ w → inWakeHand ((step prog x.p k v).cpu k') (workerOf w') →
      inWakeHand (x.p.cpu k') (workerOf w') := fun k' w' hw' hk' => by
    by_cases e : k' = k
    · subst e; exact (hkeepO w' hw').2 hk'
    · rw [step_cpu_other prog x.p k k' v e] at hk'; exact hk'
  -- only `k` can have `w`'s after it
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
    · subst hw'; exact absurd hW hnW
    · rw [eT w' hw']; exact h.listed w' hW
  · by_cases hw' : w' = w
    · subst hw'; exact Or.inl ⟨k, hrest hne⟩
    · rw [eT w' hw'] at hne
      rcases h.idleT w' hne with ⟨k', hk'⟩ | hW
      · refine Or.inl ⟨k', ?_⟩
        by_cases e : k' = k
        · subst e; exact (hkeepO w' hw').1 hk'
        · show inWakeHand ((step prog x.p k v).cpu k') _
          rw [step_cpu_other prog x.p k k' v e]; exact hk'
      · exact Or.inr hW
  · by_cases hw' : w' = w
    · subst hw'; rw [only k1 h1, only k2 h2]
    · exact h.oneHand k1 k2 w' (lift _ _ hw' h1) (lift _ _ hw' h2)
  · by_cases hw' : w' = w
    · subst hw'; exact absurd hW hnW
    · exact h.offHand w' hW k1 (lift _ _ hw' hk1)

/-! ## The arrival's enqueue and the drain's, in step -/

private theorem arrA_tbl :
    allPcs prog 299 (fun p => !(40 ≤ p && p ≤ 72))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        (i.succs p).all (fun q => 41 ≤ q && q ≤ 73)) = true := by
  decide +kernel

private theorem arrB_tbl :
    allPcs prog 299 (fun p => !(100 ≤ p && p ≤ 132))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        (i.succs p).all (fun q => 101 ≤ q && q ≤ 133)) = true := by
  decide +kernel

/-- **A step of the arrival's enqueue short of its release keeps R**: the
CPU's other seat takes runqueue3's step at its own pc, 113 above. -/
theorem R_arrive (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : 40 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 72) :
    ∃ c : Fin (Seats n m), (S.cpu c).pc = (x.p.cpu k).pc + 113 ∧
      Corr enqueueLocal EV (x.p.cpu k) (S.cpu c) ∧
      RunQueue3.InvL (step RunQueue3.prog S c v) ∧
      R Wk { x with p := step prog x.p k v } (step RunQueue3.prog S c v) := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oArr ⟨hp.1, by omega⟩
  refine ⟨oSeat b k, hpc, hcorr, RunQueue3.invl_step S _ v inv, ?_⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get arrA_tbl (by omega : (x.p.cpu k).pc < 299)
    (by simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq := hsucc _ (step_pc_succs (v := v) hi pl)
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hin : inStep (x.p.cpu k).pc = true := by
    simp only [inStep, inStretch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hv := loop_view_reach hn hr k v hin
  have hpcO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 113 := hpc
  obtain ⟨l1, l2, l3⟩ := lockstep siteA_ok enqueueLocal_inj (fun p h1 _ => by omega) (viewed x.p) S
    k (oSeat b k) v h.store (by omega) (by omega)
    (by show (x.p.cpu k).pc = (S.cpu (oSeat b k)).pc - 113; omega) hcorr
  rw [hv] at l1 l2 l3
  have l3' : ((step prog x.p k v).cpu k).pc =
      ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc - 113 := l3
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine R_of_seats hr h k v b l1 (fun c _ hc => other c hc) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by omega, l2⟩
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- **The release of the arrival's enqueue keeps R**: the seat takes
runqueue3's release and walks to rest. -/
theorem R_arrive_rel (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 73) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oArr ⟨by omega, by omega⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get rel_tbl (by omega : (x.p.cpu k).pc < 299) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 73 + 1 := by
    rw [hsucc _ (step_pc_succs (v := v) hi pl), hp]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  have hpcO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 113 := hpc
  obtain ⟨l1, l2, l3⟩ := lockstep siteA_ok enqueueLocal_inj (fun p h1 _ => by omega) (viewed x.p) S
    k (oSeat b k) v h.store (by omega) (by omega)
    (by show (x.p.cpu k).pc = (S.cpu (oSeat b k)).pc - 113; omega) hcorr
  rw [hv] at l1 l2 l3
  have hc1 : ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc = 187 := by
    have : ((step prog x.p k v).cpu k).pc =
        ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc - 113 := l3
    omega
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine ⟨stepsK RunQueue3.prog (oSeat b k) (step RunQueue3.prog S (oSeat b k) v) [0, 0, 0, 0],
    inv_stepsK _ _ _ (RunQueue3.invl_step S (oSeat b k) v inv), ?_⟩
  rw [walk187 _ _ hc1]
  refine R_of_seats hr h k v b l1 (fun c _ hc => ?_) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · simp only [upd_ne _ _ _ _ hc]; exact other c hc
  · simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
    rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro _; simp [Rest, walkC]
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- **A step of the drain's enqueue short of its release keeps R**: the
CPU's other seat takes runqueue3's step at its own pc, 53 above. -/
theorem R_drain (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : 100 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 132) :
    ∃ c : Fin (Seats n m), (S.cpu c).pc = (x.p.cpu k).pc + 53 ∧
      Corr enqueueLocal EV (x.p.cpu k) (S.cpu c) ∧
      RunQueue3.InvL (step RunQueue3.prog S c v) ∧
      R Wk { x with p := step prog x.p k v } (step RunQueue3.prog S c v) := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oDrn ⟨hp.1, by omega⟩
  refine ⟨oSeat b k, hpc, hcorr, RunQueue3.invl_step S _ v inv, ?_⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get arrB_tbl (by omega : (x.p.cpu k).pc < 299)
    (by simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq := hsucc _ (step_pc_succs (v := v) hi pl)
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hin : inStep (x.p.cpu k).pc = true := by
    simp only [inStep, inStretch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hv := loop_view_reach hn hr k v hin
  have hpcO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 53 := hpc
  obtain ⟨l1, l2, l3⟩ := lockstep siteB_ok enqueueLocal_inj (fun p h1 _ => by omega) (viewed x.p) S
    k (oSeat b k) v h.store (by omega) (by omega)
    (by show (x.p.cpu k).pc = (S.cpu (oSeat b k)).pc - 53; omega) hcorr
  rw [hv] at l1 l2 l3
  have l3' : ((step prog x.p k v).cpu k).pc =
      ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc - 53 := l3
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine R_of_seats hr h k v b l1 (fun c _ hc => other c hc) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by omega, l2⟩
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- **The release of the drain's enqueue keeps R**: the seat takes
runqueue3's release and walks to rest. -/
theorem R_drain_rel (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.InvL S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 133) :
    ∃ S', RunQueue3.InvL S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  obtain ⟨hpc, hcorr⟩ := hb.oDrn ⟨by omega, by omega⟩
  obtain ⟨i, hi, chk⟩ := allPcs_get rel_tbl (by omega : (x.p.cpu k).pc < 299) (by simp [hp])
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at chk
  obtain ⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 133 + 1 := by
    rw [hsucc _ (step_pc_succs (v := v) hi pl), hp]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have hv := loop_view_reach hn hr k v (by rw [hp]; decide)
  have hpcO : (S.cpu (oSeat b k)).pc = (x.p.cpu k).pc + 53 := hpc
  obtain ⟨l1, l2, l3⟩ := lockstep siteB_ok enqueueLocal_inj (fun p h1 _ => by omega) (viewed x.p) S
    k (oSeat b k) v h.store (by omega) (by omega)
    (by show (x.p.cpu k).pc = (S.cpu (oSeat b k)).pc - 53; omega) hcorr
  rw [hv] at l1 l2 l3
  have hc1 : ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc = 187 := by
    have : ((step prog x.p k v).cpu k).pc =
        ((step RunQueue3.prog S (oSeat b k) v).cpu (oSeat b k)).pc - 53 := l3
    omega
  have other : ∀ c : Fin (Seats n m), c ≠ oSeat b k →
      (step RunQueue3.prog S (oSeat b k) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (oSeat b k) c v hc
  refine ⟨stepsK RunQueue3.prog (oSeat b k) (step RunQueue3.prog S (oSeat b k) v) [0, 0, 0, 0],
    inv_stepsK _ _ _ (RunQueue3.invl_step S (oSeat b k) v inv), ?_⟩
  rw [walk187 _ _ hc1]
  refine R_of_seats hr h k v b l1 (fun c _ hc => ?_) ⟨b, ?_⟩ (fun w => ?_) (fun τ hτ => ?_)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  · simp only [upd_ne _ _ _ _ hc]; exact other c hc
  · simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
    rw [other _ (nSeat_ne_o b k)]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro _; simp [Rest, walkC]
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
  · constructor <;> intro hq' <;> omega
  · unfold inWakeHand at hτ; omega

/-- info: 'Scheduler.Whole4.R_arrive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_arrive

/-- info: 'Scheduler.Whole4.R_arrive_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_arrive_rel

/-- info: 'Scheduler.Whole4.R_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_drain

/-- info: 'Scheduler.Whole4.R_drain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_drain_rel

end Scheduler.Whole4
