-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jd
import scheduler.whole4_ju

/-!
# scheduler/whole4_je.lean

THE STATE WORD OF A THREAD IN A WAKE'S HAND, ON THE WAKE LISTS OR
IN AN ENQUEUE'S HAND, WITH LENDERS BESIDE THE LOOP: THE THEOREMS
(Linear PEB-1178). scheduler/whole4_jc.lean's statements, of every
state scheduler/whole4_la.lean's joined system reaches at no more
than NCPU = 4 CPUs, NWORK = 8 worker threads, NPRIO = 4 levels a
queue, any number of lenders, under sequential consistency:

    wake_waking      P8: a thread in a wake's hand or on the wake
                     lists is WAKING
    enq_state        P9: a thread in an enqueue's hand is WAKING
                     in a woken thread's enqueue, RUNNING in a
                     yielded thread's
    somewhere_tight  P5 with P8 and P9 is P5 with no slack
    stated_all       scheduler/whole4_lm.lean's `placed_all` and
                     the three, of the same two witnesses
    idle_running     P10: a booted CPU's idle thread is RUNNING
    slot_running     every thread in a booted CPU's slot is
                     RUNNING (`held_running` and P10)
    pop_running      P11: a thread in a pick's hand past its claim
                     is RUNNING, at 196 and at 197

## How

By induction over the joined system's steps, and not through the
relation to runqueue3's program that `placed_all` is read across:
that program's invariant says of a thread about to be enqueued
only that it is WAKING or RUNNING. What is carried is P8 and P9
(`StW`), of the wake words' witness, which the state determines
(scheduler/whole4_w.lean, `JW.unique`).

A step of a lender writes no state word and moves no CPU of the
loop (scheduler/whole4_lh.lean, `lender_state`). A step of the loop
(`stw_prog`) is read with scheduler/whole4_jd.lean's four lemmas:
where a hand was one step before (`wake_back`, `enq_back`), that a
drain stays at its thread (`drain_fwd`), and what the seven
instructions that write a state word write (`state_step`). A
thread in a place after the step was in one before it, or was just
taken by the wake's compare-and-swap, which stores WAKING; and a
state word a step writes is the stepping CPU's own hand's:

    3     its own idle thread's, and a hand's thread is a worker
    25    only over BLOCKED, and a thread in a place is not
    72, 132, 284   its enqueue's thread; no second hand has it
          (`one_place_all`'s P1, P2, S6), and the CPU leaves the
          hand with the store
    195   only over RUNNABLE, and a thread in a hand is not
    289   the thread it switched from, which it holds; no hand
          has a held thread (P3)

The apartness is `one_place_all`'s, of the state BEFORE the step;
that the yielded thread is RUNNING when its enqueue takes it is
`held_running`. Nothing is assumed of the schedule.

P10 is its own induction (`idle_running`) with the same
`state_step`: of the seven, only the boot's store at 3 names an
idle thread, and the pick's compare-and-swap stores RUNNING.

P11 at 196 is scheduler/whole4_ju.lean's `joint_claimed_running`;
at 197 it is one more induction (`pop_running`): the step from 196
writes no state word, and no other party's write is to a thread in
a pick's hand (`one_place_all`'s S6 and P3).

## What is not here

A CPU that has not booted. More than NCPU = 4 CPUs (Linear
PEB-1177); x86-TSO (PEB-1182).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model Scheduler.Whole4W

variable {n m : Nat}

/-- What the induction carries: P8 and P9. -/
def StW (x : Joint n m) (L : Lists n) : Prop := WakeWaking x L ∧ EnqState x

set_option maxHeartbeats 1600000 in
/-- A step of the loop keeps it. -/
theorem stw_prog (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) {L : Lists n}
    (jw : JW x.p L) (ih : StW x L) (k : Fin n) (v : Nat) {L' : Lists n}
    (jw' : JW (step prog x.p k v) L') : StW { x with p := step prog x.p k v } L' := by
  obtain ⟨L0, S, jw0, mem5, inv, hR⟩ := rel_jreach hn hr
  obtain rfl : L0 = L := jw0.unique jw
  obtain ⟨Q, hQ⟩ := inv.q
  have P1 := p1_wake hn hr inv mem5 jw hR hQ
  have P2 := p2_hand hn hr inv hR hQ
  have P3 := p3_held hn hr inv mem5 jw hR hQ
  have S6 := s6_one hn hr inv hR hQ
  have HR := held_running hn hr
  obtain ⟨ids, boot, saved⟩ := boot_jreach hr
  have more := more_jreach hn hr
  have wk := wk_jreach hn hr
  have ent := ent_jreach hr
  have own := own_jreach hr
  obtain ⟨L1, jw1, rel, -⟩ := JW_stepL jw (fresh_of_R hn hr inv hR) k v
  obtain rfl : L1 = L' := jw1.unique jw'
  -- a thread in a wake's hand, or a woken thread's enqueue, is a worker
  have w5 : ∀ k' τ, wakeHand (x.p.cpu k') τ → 5 ≤ τ := by
    intro k' τ h
    unfold wakeHand at h
    rcases h with ⟨a, b, c, _⟩ | ⟨a, b, c⟩ | ⟨a, c⟩ | ⟨a, b, c⟩
    · have := ((more k').t25 (by simp only [rT25, Bool.and_eq_true, decide_eq_true_eq]; omega)).1
      omega
    · have := ((wk k').tP (by simp only [wT, Bool.and_eq_true, decide_eq_true_eq]; omega)).1
      omega
    · exact c ▸ mem5 _ (Or.inr ⟨k', jw.wc_mem k' (by omega)⟩)
    · have e := (wk k').eW (by simp only [wE, Bool.and_eq_true, decide_eq_true_eq]; omega)
      rw [← c, e]
      exact mem5 _ (Or.inr ⟨k', jw.wc_mem k' (by omega)⟩)
  have e5 : ∀ k' τ, enqHand (x.p.cpu k') τ → enqWoken (x.p.cpu k') → 5 ≤ τ := by
    intro k' τ h w
    rcases w with w | w
    · have := ((more k').etA (by simp only [rEtA, Bool.and_eq_true, decide_eq_true_eq]; omega)).1
      rw [← h.1]; exact this
    · have e := (wk k').eW (by simp only [wE, Bool.and_eq_true, decide_eq_true_eq]; omega)
      rw [← h.1, e]
      exact mem5 _ (Or.inr ⟨k', jw.wc_mem k' (by omega)⟩)
  -- the thread the stepping CPU switched from is held by it
  have hold : ∀ τ, ((244 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 251) ∨ (x.p.cpu k).pc = 288 ∨
      (x.p.cpu k).pc = 289) → (x.p.cpu k).l "p" = τ → cpuHolds x.p.g (x.p.cpu k) τ := by
    intro τ hp e
    have h1 := (own k).p (by simp only [pR, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have h2 := (more k).prev (by simp only [rPrev, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have h3 := (ent k).pn (by simp only [eN, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have h4 := (own k).idl (by
      simp only [idlR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
    rw [h4] at h3
    exact ⟨by rw [← e, h1]; exact h2, by rw [← e]; exact h3,
      Or.inr (Or.inl ⟨by rw [← e, h1], by omega⟩)⟩
  -- a thread in a wake's place before the step is WAKING after it
  have keepW : ∀ τ, ((∃ k', wakeHand (x.p.cpu k') τ) ∨ onWake x L0 τ) →
      (step prog x.p k v).g "state" τ = 3 := by
    intro τ hpl
    have h3 : x.p.g "state" τ = 3 := ih.1 τ hpl
    have h5 : 5 ≤ τ := by
      rcases hpl with ⟨k', hw⟩ | ho
      · exact w5 k' τ hw
      · exact mem5 τ ho.1
    rcases state_step x.p k v τ with e | ⟨hp, e, _⟩ | ⟨_, _, e0⟩ | ⟨hp, e⟩ | ⟨_, _, e2, _⟩ |
      ⟨hp, e⟩
    · rw [e]; exact h3
    · have := (boot k).1 (Or.inr hp)
      have := ids k
      have := k.isLt
      unfold Scheduler.Loop.NCPU at hn; omega
    · omega
    · have he : enqHand (x.p.cpu k) τ := ⟨e.symm, by omega⟩
      rcases hpl with ⟨k', hw⟩ | ho
      · have := (P2 k' τ hw).2.2.2.2.1 k he
        subst this
        unfold wakeHand at hw; omega
      · exact absurd he ((P1 τ ho).2.1 k).1
    · omega
    · have hc := hold τ (by omega) e.symm
      rcases hpl with ⟨k', hw⟩ | ho
      · exact absurd hw ((P3 k τ hc).2.2.2.1 k').2
      · exact absurd ho (P3 k τ hc).2.1
  -- a thread in an enqueue's hand before the step keeps its state
  have keepE : ∀ k' τ, enqHand (x.p.cpu k') τ →
      (k' ≠ k ∨ ((x.p.cpu k).pc ≠ 72 ∧ (x.p.cpu k).pc ≠ 132 ∧ (x.p.cpu k).pc ≠ 284)) →
      (enqWoken (x.p.cpu k') → (step prog x.p k v).g "state" τ = 3) ∧
      (enqYield (x.p.cpu k') → (step prog x.p k v).g "state" τ = 1) := by
    intro k' τ he hk
    have hw : enqWoken (x.p.cpu k') → x.p.g "state" τ = 3 := (ih.2 k' τ he).1
    have hy : enqYield (x.p.cpu k') → x.p.g "state" τ = 1 := (ih.2 k' τ he).2
    have hst : x.p.g "state" τ = 3 ∨ x.p.g "state" τ = 1 := by
      rcases ((enq_sites _ _).1 he).2 with a | a
      · exact Or.inl (hw a)
      · exact Or.inr (hy a)
    rcases state_step x.p k v τ with e | ⟨hp, e, e1⟩ | ⟨_, _, e0⟩ | ⟨hp, e⟩ | ⟨_, _, e2, _⟩ |
      ⟨hp, e⟩
    · rw [e]; exact ⟨hw, hy⟩
    · refine ⟨fun a => ?_, fun _ => e1⟩
      have := e5 k' τ he a
      have := (boot k).1 (Or.inr hp)
      have := ids k
      have := k.isLt
      unfold Scheduler.Loop.NCPU at hn; omega
    · omega
    · have he' : enqHand (x.p.cpu k) τ := ⟨e.symm, by omega⟩
      have := S6.2.2.2.2.2.1 k k' τ he' he
      rcases hk with hk | hk
      · exact absurd this.symm hk
      · omega
    · omega
    · have hc := hold τ (by omega) e.symm
      have := (P3 k τ hc).2.2.2.2.1 k' he
      omega
  refine ⟨fun τ hpl => ?_, fun k' τ he => ?_⟩
  · show (step prog x.p k v).g "state" τ = 3
    rcases hpl with ⟨k', hw⟩ | ho
    · have hw' : wakeHand ((step prog x.p k v).cpu k') τ := hw
      by_cases hk : k' = k
      · subst hk
        rcases wake_back saved k' v τ hw' with h | ⟨hp, ht, h0⟩ | ⟨hp, hwc⟩
        · exact keepW τ (Or.inl ⟨k', h⟩)
        · subst ht; exact state_cas25 x.p k' v hp h0
        · have hm := jw.wc_mem k' (by omega)
          rw [hwc] at hm
          refine keepW τ (Or.inr ⟨Or.inr ⟨k', hm⟩, fun k'' hd => ?_⟩)
          unfold drainAt at hd
          have hm' := jw.wc_mem k'' (by omega)
          rw [hd.2.2] at hm'
          have := jw.DD k'' k' τ hm' hm
          subst this; omega
      · rw [step_cpu_other prog x.p k k' v hk] at hw'
        exact keepW τ (Or.inl ⟨k', hw'⟩)
    · have hm' : L1.mem τ := ho.1
      have hnd : ∀ k', ¬ drainAt ((step prog x.p k v).cpu k') τ := ho.2
      have hmem : L0.mem τ ∨ ((x.p.cpu k).pc = 78 ∧ τ = (x.p.cpu k).l "t") := by
        unfold Lrel at rel
        split at rel
        · rename_i h78
          rcases (rel τ).1 hm' with a | a
          · exact Or.inl a
          · exact Or.inr ⟨h78, a⟩
        · split at rel
          · exact Or.inl ((rel τ).1 hm').1
          · exact Or.inl ((rel τ).1 hm')
      have h132 : (x.p.cpu k).pc = 132 → τ ≠ (x.p.cpu k).l "wc" := by
        intro hp
        unfold Lrel at rel
        split at rel
        · omega
        · exact ((rel τ).1 hm').2
      rcases hmem with hm | ⟨h78, e⟩
      · by_cases hd : ∃ k'', drainAt (x.p.cpu k'') τ
        · obtain ⟨k'', hd⟩ := hd
          by_cases hk : k'' = k
          · subst hk
            exact absurd (drain_fwd k'' v τ hd (fun hp => h132 hp hd.2.2.symm)) (hnd k'')
          · exact absurd (by rw [step_cpu_other prog x.p k k'' v hk]; exact hd) (hnd k'')
        · exact keepW τ (Or.inr ⟨hm, fun k'' h => hd ⟨k'', h⟩⟩)
      · exact keepW τ (Or.inl ⟨k, Or.inr (Or.inl ⟨by omega, by omega, e.symm⟩)⟩)
  · show (enqWoken ((step prog x.p k v).cpu k') → (step prog x.p k v).g "state" τ = 3) ∧
      (enqYield ((step prog x.p k v).cpu k') → (step prog x.p k v).g "state" τ = 1)
    have he' : enqHand ((step prog x.p k v).cpu k') τ := he
    by_cases hk : k' = k
    · subst hk
      rcases enq_back saved k' v τ he' with ⟨h, n1, n2, n3, sw, sy⟩ | ⟨hp, ht, hy⟩ |
        ⟨hp, hwc, hy⟩ | ⟨hp, hpp, hy⟩
      · obtain ⟨a, b⟩ := keepE k' τ h (Or.inr ⟨n1, n2, n3⟩)
        exact ⟨fun w => a (sw w), fun w => b (sy w)⟩
      · have h3 : x.p.g "state" τ = 3 :=
          ih.1 τ (Or.inl ⟨k', Or.inl ⟨by omega, by omega, ht, fun h => by omega⟩⟩)
        have hs := state_same x.p k' v τ (by
          simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false]; omega)
        refine ⟨fun _ => by rw [hs]; exact h3, fun w => ?_⟩
        unfold enqYield at w; omega
      · have h3 : x.p.g "state" τ = 3 := ih.1 τ (Or.inl ⟨k', Or.inr (Or.inr (Or.inl ⟨hp, hwc⟩))⟩)
        have hs := state_same x.p k' v τ (by
          simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false]; omega)
        refine ⟨fun _ => by rw [hs]; exact h3, fun w => ?_⟩
        unfold enqYield at w; omega
      · have h1 : x.p.g "state" τ = 1 := HR k' τ (hold τ (by omega) hpp)
        have hs := state_same x.p k' v τ (by
          simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false]; omega)
        refine ⟨fun w => ?_, fun _ => by rw [hs]; exact h1⟩
        unfold enqWoken at w; omega
    · rw [step_cpu_other prog x.p k k' v hk] at he' ⊢
      exact keepE k' τ he' (Or.inl hk)

/-- **Of every state the joined system reaches**, and of the wake
words' witness, which the state determines (`JW.unique`). -/
theorem stw_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    ∀ L, JW x.p L → StW x L := by
  induction hr with
  | init =>
    intro L jw
    obtain rfl := jw.unique (JW_init (n := n))
    refine ⟨fun τ hpl => ?_, fun k τ he => ?_⟩
    · rcases hpl with ⟨k, hw⟩ | ho
      · simp [jinit, init, wakeHand] at hw
      · rcases ho.1 with ⟨d, hd⟩ | ⟨c, hc⟩
        · simp at hd
        · simp at hc
    · simp [jinit, init, enqHand] at he
  | @step x0 y0 hr hs ih =>
    intro L' jw'
    obtain ⟨L, S, jw, _, _, _⟩ := rel_jreach hn hr
    have ih := ih L jw
    cases hs with
    | prog k v => exact stw_prog hn hr jw ih k v jw'
    | lender j v _ =>
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_wake (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      simp only [Bool.and_eq_true] at chk
      have keep : ∀ w, i.keepsW w = true → ∀ y, (lstep x0 j v).p.g w y = x0.p.g w y :=
        fun w hw y => step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi] at h3; cases h3; exact hw) y
      obtain rfl : L' = L := jw'.unique (JW_of_g jw _ (keep _ chk.1) (keep _ chk.2))
      obtain ⟨i', hi', chk'⟩ :=
        allPcs_get lender_state (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      have hst : ∀ τ, (lstep x0 j v).p.g "state" τ = x0.p.g "state" τ := fun τ =>
        step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi'] at h3; cases h3; exact chk') τ
      refine ⟨fun τ hpl => ?_, fun k τ he => ?_⟩
      · show (lstep x0 j v).p.g "state" τ = 3
        rw [hst τ]; exact ih.1 τ hpl
      · show (enqWoken (x0.p.cpu k) → (lstep x0 j v).p.g "state" τ = 3) ∧
          (enqYield (x0.p.cpu k) → (lstep x0 j v).p.g "state" τ = 1)
        rw [hst τ]; exact ih.2 k τ he
    | call j hp =>
      obtain rfl : L' = L := jw'.unique jw
      exact ih

/-- info: 'Scheduler.Whole4.stw_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stw_reach

/-- **P8, OF EVERY REACHABLE STATE**: a thread in a wake's hand or
on the wake lists is WAKING. At most NCPU = 4 CPUs, NWORK = 8
worker threads, NPRIO = 4 levels a queue, any number of lenders,
under sequential consistency. -/
theorem wake_waking (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    {L : Lists n} (jw : JW x.p L) : WakeWaking x L := (stw_reach hn hr L jw).1

/-- **P9, OF EVERY REACHABLE STATE**: a thread in an enqueue's hand
is WAKING in a woken thread's enqueue and RUNNING in a yielded
thread's. The same numbers. -/
theorem enq_state (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    EnqState x := by
  obtain ⟨L, S, jw, _, _, _⟩ := rel_jreach hn hr
  exact (stw_reach hn hr L jw).2

/-- P5 with P8 and P9 is P5 with no slack. -/
theorem somewhere_tight {x : Joint n m} {L : Lists n} (h5 : Somewhere x L)
    (h8 : WakeWaking x L) (h9 : EnqState x) : SomewhereTight x L := by
  intro τ hτ
  obtain ⟨a, b⟩ := h5 τ hτ
  refine ⟨fun hw => ?_, fun hrn => ?_⟩
  · rcases a hw with c | c | ⟨k, c⟩
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · rcases ((enq_sites _ _).1 c).2 with w | y
      · exact Or.inr (Or.inr ⟨k, c, w⟩)
      · have := (h9 k τ c).2 y
        rw [hw] at this; exact absurd this (by decide)
  · rcases b hrn with c | c | ⟨k, c⟩ | ⟨k, c, _⟩ | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · rcases ((enq_sites _ _).1 c).2 with w | y
      · have := (h9 k τ c).1 w
        rw [hrn] at this; exact absurd this (by decide)
      · exact Or.inr (Or.inr ⟨k, c, y⟩)
    · have := h8 τ (Or.inl ⟨k, c⟩)
      rw [hrn] at this; exact absurd this (by decide)
    · have := h8 τ (Or.inr c)
      rw [hrn] at this; exact absurd this (by decide)

/-- **EVERY THREAD'S STATE WORD AND ITS PLACE, OF EVERY REACHABLE
STATE.** At most NCPU = 4 CPUs, NWORK = 8 worker threads, NPRIO = 4
levels a queue, any number of lenders, under sequential
consistency: scheduler/whole4_lm.lean's `placed_all`, and of the
same two witnesses a thread in a wake's hand or on the wake lists
is WAKING, a thread in an enqueue's hand is WAKING or RUNNING by
whose enqueue it is, and a WAKING or RUNNING thread that is not an
idle thread is in one of the places the machine uses for it. -/
theorem stated_all (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    StatedAll x := by
  obtain ⟨L, S, jw, mem5, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  obtain ⟨h8, h9⟩ := stw_reach hn hr L jw
  have h5 := p5_somewhere hr inv hR
  exact ⟨Q, L, ⟨s1_lists hR hQ, s2_words hR hQ, s3_lender inv hR hQ, s4_fresh hn hr inv hR hQ,
    s5_runnable hn hr hR hQ, s6_one hn hr inv hR hQ⟩, jw, p1_wake hn hr inv mem5 jw hR hQ,
    p2_hand hn hr inv hR hQ, p3_held hn hr inv mem5 jw hR hQ, p4_idle inv hR,
    h5, p6_blocked hn hr inv mem5 jw hR (s5_runnable hn hr hR hQ), h8, h9,
    somewhere_tight h5 h8 h9⟩

/-- info: 'Scheduler.Whole4.stated_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stated_all

/-! ## An idle thread -/

/-- The boot's first three instructions stay before its fourth. -/
private theorem boot_tbl : allPcs prog 3 (fun _ => false)
    (fun p i => i.plain && (i.succs p).all (fun q => q < 4)) = true := by decide +kernel

/-- **P10, OF EVERY REACHABLE STATE**: a booted CPU's idle thread is
RUNNING. The loop writes an idle thread's state word at pc 3 and at
no other of its seven: a wake's, an enqueue's and a blocking
switch's thread is not an idle thread (scheduler/whole4_lz.lean,
`no_idle_listed`), and the pick's compare-and-swap stores RUNNING.
No lender writes a state word. -/
theorem idle_running (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    IdleRunning x := by
  induction hr with
  | init => intro k h; simp [jinit, init] at h
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v =>
      intro k' h4
      obtain ⟨ids, boot, _⟩ := boot_jreach hr
      obtain ⟨ids', _, _⟩ := boot_jreach (hr.step (.prog k v))
      obtain ⟨_, _, het, _, hpp, _⟩ := no_idle_listed hn hr
      have hid : ((step prog x0.p k v).cpu k').id = (x0.p.cpu k').id := (ids' k').trans (ids k').symm
      have hI : Idle ((x0.p.cpu k').id + 1) := ⟨by omega, by rw [ids k']; have := k'.isLt; omega⟩
      have h4' : 4 ≤ ((step prog x0.p k v).cpu k').pc := h4
      show (step prog x0.p k v).g "state" (((step prog x0.p k v).cpu k').id + 1) = 1
      rw [hid]
      rcases state_step x0.p k v ((x0.p.cpu k').id + 1) with e | ⟨_, _, e1⟩ | ⟨hp, e, _⟩ |
        ⟨hp, e⟩ | ⟨_, _, _, e1⟩ | ⟨hp, e⟩
      · by_cases hk : k' = k
        · subst hk
          by_cases h3 : 4 ≤ (x0.p.cpu k').pc
          · rw [e]; exact ih k' h3
          · by_cases hp3 : (x0.p.cpu k').pc = 3
            · have hi : prog[(x0.p.cpu k').pc]? =
                  some (.store { name := "state", idx := some (.var "self") } (.lit 1)) := by
                rw [hp3, prog_eq]; rfl
              rw [← (boot k').1 (Or.inr hp3), step_plain hi rfl]
              simp [execInstr, Ref.eval, Expr.eval, Store.set_def]
            · obtain ⟨i, hi, chk⟩ := allPcs_get boot_tbl (show (x0.p.cpu k').pc < 3 by omega) rfl
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
              have := chk.2 _ (step_pc_succs (v := v) hi chk.1)
              omega
        · rw [step_cpu_other prog x0.p k k' v hk] at h4'
          rw [e]; exact ih k' h4'
      · exact e1
      · have := (boot k).2 hp
        have := hI.2
        unfold Scheduler.Loop.NCPU at this; omega
      · exact absurd (e ▸ hI) (het k (by omega))
      · exact e1
      · exact absurd (e ▸ hI) (hpp k ⟨by omega, by omega⟩)
    | lender j v _ =>
      intro k h4
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_state (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      show (lstep x0 j v).p.g "state" ((x0.p.cpu k).id + 1) = 1
      rw [show (lstep x0 j v).p.g "state" ((x0.p.cpu k).id + 1) =
          x0.p.g "state" ((x0.p.cpu k).id + 1) from
        step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi] at h3; cases h3; exact chk) _]
      exact ih k h4
    | call j hp => exact ih

/-- info: 'Scheduler.Whole4.idle_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle_running

/-- **EVERY THREAD IN A BOOTED CPU'S SLOT IS RUNNING**, of every
reachable state: scheduler/whole4_lm.lean's `held_running` for a
thread that is not the CPU's own idle thread, and P10 for the one
that is. -/
theorem slot_running (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    SlotRunning x := by
  intro k τ hs h0 h4
  by_cases e : τ = (x.p.cpu k).id + 1
  · rw [e]; exact idle_running hn hr k h4
  · exact held_running hn hr k τ ⟨h0, e, hs⟩

/-- info: 'Scheduler.Whole4.slot_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slot_running

/-! ## A pick's hand past its claim -/

/-- Only the steps from 194 and 196 land on 197; the one from 196
leaves `next`, and the one from 194 lands there with `next` NONE. -/
private theorem pop_tbl : allPcs prog 299 (fun p => p == 28 || p == 194 || p == 196 || p == 231)
    (fun p i => i.plain && (i.succs p).all (fun q => q != 197)) = true := by decide +kernel

private theorem pop_196 : (match prog[196]? with
    | some i => i.plain && i.def? != some "next" && (i.succs 196).all (fun q => q == 197)
    | none => false) = true := by decide +kernel

/-- **P11, OF EVERY REACHABLE STATE**: a thread in a pick's hand
past its claim is RUNNING, at both pcs. At most NCPU = 4 CPUs,
NWORK = 8 worker threads, NPRIO = 4 levels a queue, any number of
lenders, under sequential consistency. 197 is also reached from
194, when the pick found nothing: `next` is NONE and there is no
hand there. -/
theorem pop_running (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) :
    PopRunning x := by
  induction hr with
  | init => intro k τ hp; simp [jinit, init, popHand] at hp
  | @step x0 y0 hr hs ih =>
    intro k' τ hp h196
    by_cases e196 : (y0.p.cpu k').pc = 196
    · have := joint_claimed_running hn k' y0 (hr.step hs) ⟨e196, hp.1 ▸ hp.2.1⟩
      rw [hp.1] at this; exact this
    have e197 : (y0.p.cpu k').pc = 197 := by have := hp.2.2.2; omega
    cases hs with
    | prog k v =>
      have hp' : popHand ((step prog x0.p k v).cpu k') τ := hp
      have e197' : ((step prog x0.p k v).cpu k').pc = 197 := e197
      show (step prog x0.p k v).g "state" τ = 1
      by_cases hk : k' = k
      · subst hk
        obtain ⟨_, _, saved⟩ := boot_jreach hr
        have hx : (x0.p.cpu k').pc = 196 := by
          refine Classical.byContradiction fun hne => ?_
          by_cases bound : (x0.p.cpu k').pc < 299
          · by_cases h28 : (x0.p.cpu k').pc = 28
            · have hc : (step prog x0.p k' v).cpu k' = walkC (x0.p.cpu k') 29 (x0.p.cpu k').l := by
                simp [step, h28, entry_is.2, walkC]
              rw [hc] at e197'; simp [walkC] at e197'
            by_cases h231 : (x0.p.cpu k').pc = 231
            · have hsw : prog[(x0.p.cpu k').pc]? = some (.switch (.var "cur") (.var "next")) := by
                rw [h231]; exact entry_is.1
              have hl : ((step prog x0.p k' v).cpu k').pc = 0 ∨
                  ((step prog x0.p k' v).cpu k').pc = ENTRY := by
                have := savedAt_step saved k' v ((x0.p.cpu k').l "next")
                simpa [step, hsw, Expr.eval] using this
              rcases hl with e | e <;> rw [e] at e197' <;> simp [ENTRY] at e197'
            by_cases h194 : (x0.p.cpu k').pc = 194
            · have hi : prog[(x0.p.cpu k').pc]? =
                  some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 197) := by
                rw [h194, prog_eq]; rfl
              have hc := step_cpu (v := v) hi rfl
              rw [hc] at e197' hp'
              unfold popHand at hp'
              by_cases e : (x0.p.cpu k').l "next" = 0 <;>
                simp [execInstr, Cond.eval, Expr.eval, e, h194] at e197' hp'
              first | exact hp'.2 hp'.1.symm | exact hp'.2 hp'.1
            obtain ⟨i, hi, chk⟩ := allPcs_get pop_tbl bound (by simp [h28, hne, h231, h194])
            simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at chk
            exact chk.2 _ (step_pc_succs (v := v) hi chk.1) e197'
          · have endPC : prog[(x0.p.cpu k').pc]? = none :=
              List.getElem?_eq_none (by rw [prog_length]; omega)
            rw [step_none endPC] at e197'; omega
        have h196 := pop_196
        obtain ⟨i, hi⟩ : ∃ i, prog[(x0.p.cpu k').pc]? = some i := by
          rw [hx]; revert h196; cases prog[196]? <;> simp
        rw [← hx, hi] at h196
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h196
        have hl := step_keeps_local prog x0.p k' v hi
          (fun a b e => by subst e; simp [Instr.plain] at h196) h196.1.2
        have hn0 : (x0.p.cpu k').l "next" ≠ 0 := by rw [← hl, hp'.1]; exact hp'.2.1
        have := joint_claimed_running hn k' x0 hr ⟨hx, hn0⟩
        rw [← hl, hp'.1] at this
        rw [state_same x0.p k' v τ (by
          simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false]; omega)]
        exact this
      · rw [step_cpu_other prog x0.p k k' v hk] at hp' e197'
        have h1 : x0.p.g "state" τ = 1 := ih k' τ hp' (by omega)
        obtain ⟨L, S, jw, mem5, inv, hR⟩ := rel_jreach hn hr
        obtain ⟨Q, hQ⟩ := inv.q
        have P3 := p3_held hn hr inv mem5 jw hR hQ
        have S6 := s6_one hn hr inv hR hQ
        have more := more_jreach hn hr
        have ent := ent_jreach hr
        have own := own_jreach hr
        rcases state_step x0.p k v τ with e | ⟨_, _, e1⟩ | ⟨_, _, e0⟩ | ⟨hpc, e⟩ | ⟨_, _, e2, _⟩ |
          ⟨hpc, e⟩
        · rw [e]; exact h1
        · exact e1
        · omega
        · exact absurd hp' (S6.2.2.2.2.2.2.2 k k' τ ⟨e.symm, by omega⟩)
        · omega
        · have a1 := (own k).p (by simp only [pR, Bool.and_eq_true, decide_eq_true_eq]; omega)
          have a2 := (more k).prev (by
            simp only [rPrev, Bool.and_eq_true, decide_eq_true_eq]; omega)
          have a3 := (ent k).pn (by simp only [eN, Bool.and_eq_true, decide_eq_true_eq]; omega)
          have a4 := (own k).idl (by
            simp only [idlR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
          rw [a4] at a3
          have hc : cpuHolds x0.p.g (x0.p.cpu k) τ :=
            ⟨by rw [e, a1]; exact a2, by rw [e]; exact a3,
              Or.inr (Or.inl ⟨by rw [e, a1], by omega⟩)⟩
          exact absurd hp' ((P3 k τ hc).2.2.2.1 k').1
    | lender j v _ =>
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_state (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      show (lstep x0 j v).p.g "state" τ = 1
      rw [show (lstep x0 j v).p.g "state" τ = x0.p.g "state" τ from
        step_keepsW (s := x0.sa) (fun ins h'' => by
          have h3 : RunQueue3.prog[(x0.ag j).pc]? = some ins := h''
          rw [hi] at h3; cases h3; exact chk) τ]
      exact ih k' τ hp h196
    | call j hpc => exact ih k' τ hp h196

/-- info: 'Scheduler.Whole4.pop_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pop_running

end Scheduler.Whole4
