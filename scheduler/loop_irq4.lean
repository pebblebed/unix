-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_fair
import model.Pace

/-!
# scheduler/loop_irq4.lean

What brings a CPU to `schedule`, of the program the kernel runs
(PLAN.md, G8p, Part 2, L3): scheduler/loop_irq3.lean's statements and
proofs over scheduler/whole4.lean's program, the loop whose enqueue
reads the thread's level under the queue's lock, at that program's
pcs, in `Scheduler.Whole4`. That module's account holds with the pcs
this program's; in short:

Nothing in the program brings a CPU to its drain: before it the test
has the thread's own work (the arrivals, pcs 21 to 82: threads made
runnable here, or pushed to another CPU's wake list as a stub's wake
is), and a choice, `more`, that keeps the CPU at it for as long as
the schedule likes. What ends a thread's run in the kernel is the
timer, and here the interrupt is a discipline on that choice with a
clock beside the system (model/Pace.lean): `tick TS`.

* The clock of CPU `c` counts the steps of the CPU `c` waits on
  (`Aw c`), from the last reset of its slice (the stores of
  SLICE_TICKS in `schedule`, pcs 202 and 215). It may run faster,
  never slower.
* Once the clock has reached `TS`, the choice of `more` (pcs 21 and
  81) is 0: the CPU goes to its drain.

Proved, of every schedule the discipline allows:

* `enter_bounded`: from any state, CPU `d` is at its drain's exchange
  before the CPUs it waits on have taken `ENTER_MAX n TS = SCHED_MAX n
  + TS + WORK n + 1` steps: the rest of a pass it is in, the slice,
  and the arrival the tick finds it in, which it finishes (`WORK n =
  27 + LKE`, 14 + 53 n: an arrival with its enqueue's lock and the
  waits for it; whole3's was 47 + 53 n, a tenure more, as its pass
  was).
* `arrival_bounded` (loop_irq3's `work_bounded`): from a state
  outside `schedule`, within `TS + WORK n + 1`.
* `enter_fair`: under a scheduler that moves every CPU in every `F`
  steps, within `F * ENTER_MAX n TS` steps of all CPUs.
* `lax_runs_on`: without the discipline there is no bound.

The ranking. In `schedule`, whole4_live's `mu` and the slice and the
work still to come. Outside it, with the clock short of `TS`, what
the clock has left and a whole arrival; with the clock run out,
`wrk`: the steps left to the drain with no new arrival begun, the
enqueue of the one in progress as whole4_live ranks one enqueue
(`muW`).

All in the model's own steps, as loop_irq3's are: the lock-order
checker's work inside an arrival's enqueue is whole4_live's
`work_bounded` with the build's costs, and is not in `WORK n` here.
What is read, not proved, is what loop_irq3.lean lists: that the
kernel's tick is this discipline.
-/

set_option warningAsError true
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n}

/-! ## The discipline -/

/-- Each CPU's clock: steps of the CPU it waits on since its slice
was reset. -/
abbrev Clock (n : Nat) := Fin n → Nat

/-- The choice that keeps a CPU at its thread's work. -/
def atMore (p : Nat) : Prop := p = 21 ∨ p = 81
/-- The stores that reset the slice. -/
def atReset (p : Nat) : Prop := p = 202 ∨ p = 215

/-- The pcs the discipline names, against the program text. -/
theorem tick_landmarks :
    prog[21]? = some (.choose "more" (.lit 2)) ∧ prog[81]? = some (.choose "more" (.lit 2)) ∧
    prog[22]? = some (.br (.eq (.var "more") (.lit 1)) 83) ∧
    prog[202]? = some (.store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5)) ∧
    prog[215]? = some (.store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5)) := by
  rw [prog_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tick, with timeslice `TS`: a clock that runs at least as fast
as the CPU waited on steps, reset with the slice, and the choice of
`more` forced to 0 once it has reached `TS`. -/
def tick (TS : Nat) : Pace n (Clock n) where
  ok m s k v := atMore (s.cpu k).pc → TS ≤ m k → v ≠ 1
  next m s k _ m' :=
    ∀ c, (c = k ∧ atReset (s.cpu k).pc) ∨ (m c ≤ m' c ∧ (Aw c s k → m c < m' c))

/-- The discipline stops no CPU: every CPU has an allowed step in
every state. -/
theorem tick_total (TS : Nat) (m : Clock n) (s : Sys n) (k : Fin n) :
    ∃ m', (tick TS : Pace n (Clock n)).ok m s k 0 ∧ (tick TS : Pace n (Clock n)).next m s k 0 m' :=
  ⟨fun c => m c + 1, fun _ _ => by decide, fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-- `d` is not at its drain's exchange: the goal pending. -/
def Out (d : Fin n) (s : Sys n) : Prop := (s.cpu d).pc ≠ 83

/-- The pass's ranking never exceeds its value at the drain's
exchange. -/
theorem mu_le (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n) :
    inSched (s.cpu d).pc → mu PLAIN s d ≤ SCHED_MAX n := by
  induction h with
  | refl => intro h; simp [init, inSched] at h
  | @next s j v hr ih =>
    intro hP'
    have hL := link_reach hn hr
    by_cases hjd : j = d
    · subst hjd
      have hf := flow hL j v (pc_lt hn hr j)
      by_cases h82 : (s.cpu j).pc ≤ 82
      · have h83 : ((step prog s j v).cpu j).pc = 83 := by
          have := hf.1 h82; unfold inSched at hP'; omega
        rw [mu_entry (K := PLAIN) j h83]; exact Nat.le_refl _
      · have hP : inSched (s.cpu j).pc := by
          unfold inSched; have := pc_lt hn hr j; omega
        have := (mu_own plain_ok hr hL j v (local_reach hn hr j) hP hP').2.1
        exact Nat.le_trans this (ih hP)
    · have hc := step_cpu_other prog s j d v (Ne.symm hjd)
      rw [hc] at hP'
      exact Nat.le_trans (mu_other plain_ok hr hL d j hjd v).1 (ih hP')

/-! ## The ranking outside `schedule` -/

/-- A thread's work that a tick does not cut short: one arrival, its
enqueue's lock and the waits for it included, and the way to the
drain. -/
def WORK (n : Nat) : Nat := 27 + LKE PLAIN n

/-- The bound: the rest of a pass, the slice, the work the tick finds. -/
def ENTER_MAX (n TS : Nat) : Nat := SCHED_MAX n + TS + WORK n + 1

/-- Steps left to the drain, by pc, with no new arrival begun; in the
arrival's enqueue, whole4_live's count of one enqueue and the five
steps after it. A wait at the enqueue's lock is `lockPart`'s. -/
def wbase (n : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 21 then 23 - c.pc
  else if c.pc = 22 then 1 + (if c.l "more" = 1 then 25 + LKE PLAIN n else 0)
  else if c.pc ≤ 33 then (48 - c.pc) + LKE PLAIN n
  else if c.pc ≤ 74 then restW PLAIN n c + 5
  else if c.pc = 75 then 5
  else if c.pc ≤ 80 then 84 - c.pc
  else if c.pc = 81 then 3
  else 2 + (if c.l "more" = 1 then 25 + LKE PLAIN n else 0)

/-- The ranking once the clock has run out. -/
def wrk (s : Sys n) (c : Cpu) : Nat := wbase n c + lockPart PLAIN s c

theorem plain_adm : PLAIN.adm = 0 := rfl

private theorem ite_le {p : Prop} [Decidable p] {a b x : Nat} (h1 : p → a ≤ x)
    (h2 : ¬ p → b ≤ x) : (if p then a else b) ≤ x := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem pos_ite {p : Prop} [Decidable p] {a b : Nat} (h1 : p → 0 < a)
    (h2 : ¬ p → 0 < b) : 0 < if p then a else b := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

theorem wbase_le (c : Cpu) : wbase n c ≤ 27 + LKE PLAIN n := by
  unfold wbase restW
  rw [plain_adm]
  repeat' (refine ite_le (fun _ => ?_) (fun _ => ?_))
  all_goals first
    | omega
    | ((repeat' split) <;> omega)

theorem wbase_pos (c : Cpu) : 0 < wbase n c := by
  unfold wbase restW
  repeat' (refine pos_ite (fun _ => ?_) (fun _ => ?_))
  all_goals omega

theorem wbase_work {c : Cpu} (h : 34 ≤ c.pc ∧ c.pc ≤ 74) : wbase n c = restW PLAIN n c + 5 := by
  unfold wbase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem wrk_le (hr : Reach prog (init n) s) (d : Fin n) (h : (s.cpu d).pc ≤ 82) :
    wrk s (s.cpu d) ≤ WORK n := by
  unfold wrk WORK
  by_cases ht : inTenure (s.cpu d).pc
  · have hb : wbase n (s.cpu d) = 6 := by
      rw [wbase_work (by unfold inTenure at ht; omega)]
      unfold restW; unfold inTenure at ht
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hC : Whole3.CORE = 53 := rfl
    have := lockPart_bound hr d
    rw [hC] at this
    have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
    have hL : LKE PLAIN n = 40 + (n - 1) * 53 := by
      unfold LKE WAIT Costs.tenure PLAIN; simp [hC]
    have hmul : n * 53 = (n - 1) * 53 + 53 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.succ_mul]
    omega
  · have hl : lockPart PLAIN s (s.cpu d) = 0 := lockPart_out ht
    have := wbase_le (n := n) (s.cpu d)
    omega

theorem wrk_pos (c : Cpu) : 0 < wrk s c := by
  have := wbase_pos (n := n) c
  unfold wrk; omega

theorem lt_both {a b : Nat} {p : Prop} (h : a < b) : a ≤ b ∧ (p → a < b) :=
  ⟨Nat.le_of_lt h, fun _ => h⟩

set_option hygiene false in
/-- One step of `d` outside the enqueue lowers `wrk`. -/
macro "w4_k " hp:ident : tactic =>
  `(tactic| (refine lt_both ?_
             step_simp $hp prog_eq with [progL]
             first
               | (simp [wrk, wbase, restW, plain_adm, lockPart, inTenure, $hp:ident, upd_apply, *]
                  done)
               | (simp [wrk, wbase, restW, plain_adm, lockPart, inTenure, $hp:ident, upd_apply, *]
                  omega)
               | (simp [wrk, wbase, restW, plain_adm, lockPart, inTenure, $hp:ident, upd_apply, *] <;>
                  split <;> omega)))

/-- `d`'s own steps before an arrival's enqueue. -/
theorem wrk_own_a (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 33)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 83) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 34 with hp
  · w4_k hp   -- 0
  · w4_k hp   -- 1
  · w4_k hp   -- 2
  · w4_k hp   -- 3
  · w4_k hp   -- 4
  · w4_k hp   -- 5
  · w4_k hp   -- 6
  · w4_k hp   -- 7
  · w4_k hp   -- 8
  · by_cases hc : (s.cpu d).l "op" = 1   -- 9
    · w4_k hp
    · w4_k hp
  · w4_k hp   -- 10
  · by_cases hc : (s.cpu d).l "self" = (s.cpu d).l "idl"   -- 11
    · w4_k hp
    · w4_k hp
  · w4_k hp   -- 12
  · w4_k hp   -- 13
  · w4_k hp   -- 14
  · w4_k hp   -- 15
  · w4_k hp   -- 16
  · w4_k hp   -- 17
  · w4_k hp   -- 18
  · w4_k hp   -- 19
  · w4_k hp   -- 20
  · have hv1 := hv (Or.inl hp)   -- 21
    by_cases hv2 : v < 2
    · w4_k hp
    · w4_k hp
  · by_cases hc : (s.cpu d).l "more" = 1   -- 22
    · w4_k hp
    · exfalso; apply hP'
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hc]
  · w4_k hp   -- 23
  · w4_k hp   -- 24
  · w4_k hp   -- 25
  · by_cases hc : (s.cpu d).l "old" = 0   -- 26
    · w4_k hp
    · w4_k hp
  · w4_k hp   -- 27
  · w4_k hp   -- 28
  · w4_k hp   -- 29
  · w4_k hp   -- 30
  · w4_k hp   -- 31
  · w4_k hp   -- 32
  · by_cases hc : (s.cpu d).l "kind" = 0   -- 33
    · w4_k hp
    · w4_k hp
  · omega

/-- `d`'s own steps after an arrival's enqueue, and the push. -/
theorem wrk_own_c (d : Fin n) (v : Nat) (hr : 75 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 82)
    (hv : atMore (s.cpu d).pc → v ≠ 1) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 75 .. 83 with hp
  · omega
  · w4_k hp   -- 75
  · w4_k hp   -- 76
  · w4_k hp   -- 77
  · w4_k hp   -- 78
  · w4_k hp   -- 79
  · w4_k hp   -- 80
  · have hv1 := hv (Or.inr hp)   -- 81
    by_cases hv2 : v < 2
    · w4_k hp
    · w4_k hp
  · w4_k hp   -- 82
  · omega

/-- Outside the drain's walk the pass's awaited CPU is the enqueue's. -/
theorem aw_work (d k : Fin n) (h : ¬ (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93)) :
    Aw d s k ↔ AwW d s k := by
  unfold Aw AwW
  by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
  · rw [ite_eq_left c1, ite_eq_left c1]
  · rw [ite_eq_right c1, ite_eq_right (fun c2 => h c2.1), ite_eq_right c1]

private def workStays (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (34 ≤ q) && decide (q ≤ 74))

private theorem work_stays_tbl : allPcs prog 284
    (fun p => !(decide (34 ≤ p) && decide (p ≤ 73))) workStays = true := by decide +kernel

/-- `d`'s own steps in an arrival's enqueue: whole4_live's ranking of
one enqueue, and the step out of it. -/
theorem wrk_own_b (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (hw : 34 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 74) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  have hm := muW_own plain_ok hr d v (show inWork (s.cpu d).pc from hw)
  have hch : charge PLAIN (s.cpu d) = 0 := charge_plain _
  have e0 : wrk s (s.cpu d) = muW PLAIN s d + 5 := by
    unfold wrk muW; rw [wbase_work hw]; omega
  by_cases h74 : (s.cpu d).pc = 74
  · have hpc : ((step prog s d v).cpu d).pc = 75 := by
      step_simp h74 prog_eq with [progL]; simp [upd_apply, h74]
    have h2 := hm.2 (by unfold inWork; omega)
    have e1 : wrk (step prog s d v) ((step prog s d v).cpu d) = 5 := by
      unfold wrk
      rw [lockPart_out (by unfold inTenure; omega)]
      unfold wbase
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left hpc]
    refine lt_both ?_
    omega
  · obtain ⟨i, hi, chk⟩ := allPcs_get work_stays_tbl (show (s.cpu d).pc < 284 by omega) (by
      simp; omega)
    simp only [workStays, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    obtain ⟨h1, h2⟩ := hm.1 (show inWork ((step prog s d v).cpu d).pc from hpc)
    have e1 : wrk (step prog s d v) ((step prog s d v).cpu d) = muW PLAIN (step prog s d v) d + 5 := by
      unfold wrk muW; rw [wbase_work hpc]; omega
    rw [e0, e1]
    exact ⟨by omega, fun ha => by
      have := h2 ((aw_work d d (by omega)).1 ha); omega⟩

/-- No step of `d` outside `schedule` raises `wrk`, and a step it
takes while it waits on no other CPU lowers it; the discipline's
choice is what makes this so at 21 and 81. -/
theorem wrk_own (hr : Reach prog (init n) s) (d : Fin n) (v : Nat) (h82 : (s.cpu d).pc ≤ 82)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 83) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  by_cases h1 : (s.cpu d).pc ≤ 33
  · exact wrk_own_a d v h1 hv hP'
  · by_cases h2 : (s.cpu d).pc ≤ 74
    · exact wrk_own_b hr d v ⟨by omega, h2⟩
    · exact wrk_own_c d v ⟨by omega, h82⟩ hv

/-- No step of another CPU raises `wrk`, and a step of the CPU `d`
waits on lowers it. -/
theorem wrk_other (hr : Reach prog (init n) s) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (h82 : (s.cpu d).pc ≤ 82) :
    wrk (step prog s k v) (s.cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s k → wrk (step prog s k v) (s.cpu d) < wrk s (s.cpu d)) := by
  obtain ⟨h1, h2⟩ := lockPart_other plain_ok hr d k hkd v
  unfold wrk
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
  · rw [ite_eq_left c1] at ha
    have := h2 c1.1 c1.2 ha
    omega
  · rw [ite_eq_right c1, ite_eq_right (fun c2 => by have := c2.1; omega)] at ha
    exact absurd ha hkd

/-! ## The ranking -/

/-- `r` is `d`'s ranking for reaching its drain against a clock that
reads `cl` and forces the choice at `B`: in `schedule`, the pass's
ranking and the clock's whole run and the work to come; outside, what
the clock has left and a whole arrival, or, the clock run out, `wrk`.
The tick's clock is one such; the reschedule interrupt's
(scheduler/loop_ipi4.lean) another. -/
def EMeas (B : Nat) (d : Fin n) (cl : Nat) (s : Sys n) (r : Nat) : Prop :=
  (inSched (s.cpu d).pc → ∃ r0, Meas d s r0 ∧ r = r0 + (B + WORK n + 1)) ∧
  (¬ inSched (s.cpu d).pc →
    r = if cl < B then B - cl + (WORK n + 1) else wrk s (s.cpu d))

theorem emeas_pos {B : Nat} {d : Fin n} {cl r : Nat} (hm : EMeas B d cl s r) : 0 < r := by
  by_cases hS : inSched (s.cpu d).pc
  · obtain ⟨r0, -, e⟩ := hm.1 hS
    omega
  · have e := hm.2 hS
    have := wrk_pos (s := s) (s.cpu d)
    rw [e]; split <;> omega

/-- **One step and the ranking**, whatever the clock: given that
outside `schedule` the clock does not run back and advances with the
CPU waited on, and that `d`'s choice of `more` is 0 once it has
reached `B`, no step raises the ranking and a step of the CPU waited
on lowers it. -/
theorem emeas_step (hn : n ≤ Scheduler.Loop.NCPU) (hR : Reach prog (init n) s) {B : Nat}
    {d : Fin n} {cl cl' r : Nat} (k : Fin n) (v : Nat) (hP : Out d s)
    (hP' : Out d (step prog s k v)) (hm : EMeas B d cl s r)
    (hclk : ¬ inSched (s.cpu d).pc → cl ≤ cl' ∧ (Aw d s k → cl < cl'))
    (hv : k = d → atMore (s.cpu d).pc → B ≤ cl → v ≠ 1) :
    ∃ r', EMeas B d cl' (step prog s k v) r' ∧ r' ≤ r ∧ (Aw d s k → r' < r) := by
  have hL := link_reach hn hR
  have hlt := pc_lt hn hR d
  have hP0 : (s.cpu d).pc ≠ 83 := hP
  have hP1 : ((step prog s k v).cpu d).pc ≠ 83 := hP'
  have hR' := hR.next k v
  by_cases hS : inSched (s.cpu d).pc
  · -- in `schedule`: whole4_live's ranking, until the return
    obtain ⟨r0, hM, e⟩ := hm.1 hS
    by_cases hS' : inSched ((step prog s k v).cpu d).pc
    · obtain ⟨r1, hM1, hle, hlt1⟩ := (ranked hn d).step k v hR hS hM hS'
      exact ⟨r1 + (B + WORK n + 1), ⟨fun _ => ⟨r1, hM1, rfl⟩, fun h => absurd hS' h⟩, by omega,
        fun ha => by have := hlt1 ha; omega⟩
    · have hkd : k = d := by
        apply Classical.byContradiction
        intro hne
        rw [step_cpu_other prog s k d v (Ne.symm hne)] at hS'
        exact hS' hS
      subst hkd
      have h82' : ((step prog s k v).cpu k).pc ≤ 82 := by
        rcases (flow hL k v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
        · exact absurd h1 hS'
        · omega
      have hpos := (ranked hn k).pos hR hS hM
      have hw := wrk_le hR' k h82'
      refine ⟨_, ⟨fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      refine lt_both ?_
      split <;> omega
  · -- outside it: the clock, then `wrk`
    have h82 : (s.cpu d).pc ≤ 82 := by unfold inSched at hS; omega
    have e := hm.2 hS
    have hclk := hclk hS
    by_cases hkd : k = d
    · subst hkd
      have h82' : ((step prog s k v).cpu k).pc ≤ 82 := by
        have := (flow hL k v hlt).1 h82; omega
      have hS' : ¬ inSched ((step prog s k v).cpu k).pc := by unfold inSched; omega
      have hw := wrk_le hR' k h82'
      refine ⟨_, ⟨fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      rw [e]
      by_cases hm1 : cl < B
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : cl' < B
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega⟩
      · have hm2 : ¬ cl' < B := by omega
        simp only [hm1, hm2, ↓reduceIte]
        exact wrk_own hR k v h82 (fun ha => hv rfl ha (by omega)) hP1
    · have hc := step_cpu_other prog s k d v (Ne.symm hkd)
      have hS' : ¬ inSched ((step prog s k v).cpu d).pc := by rw [hc]; exact hS
      have hw : wrk (step prog s k v) (s.cpu d) ≤ WORK n := by
        have := wrk_le hR' d (by rw [hc]; exact h82)
        rwa [hc] at this
      refine ⟨_, ⟨fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      rw [e, hc]
      by_cases hm1 : cl < B
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : cl' < B
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega⟩
      · have hm2 : ¬ cl' < B := by omega
        simp only [hm1, hm2, ↓reduceIte]
        exact wrk_other hR d k hkd v h82

/-- Every reachable state has a ranking, within the bound. -/
theorem emeas_any (hn : n ≤ Scheduler.Loop.NCPU) (hR : Reach prog (init n) s) (B : Nat)
    (d : Fin n) (cl : Nat) :
    ∃ r, EMeas B d cl s r ∧ r ≤ SCHED_MAX n + B + WORK n + 1 ∧
      (¬ inSched (s.cpu d).pc → r ≤ B + WORK n + 1) := by
  by_cases hS : inSched (s.cpu d).pc
  · have hle := mu_le hn hR d hS
    exact ⟨_, ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => absurd hS h⟩, by omega, fun h => absurd hS h⟩
  · have h82 : (s.cpu d).pc ≤ 82 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le hR d h82
    have hb : (if cl < B then B - cl + (WORK n + 1) else wrk s (s.cpu d)) ≤ B + WORK n + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h hS, fun _ => rfl⟩, by omega, fun _ => hb⟩

/-- The ranking is one, on the schedules the tick allows. -/
theorem enter_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n) (d : Fin n) :
    PRanked prog (tick TS) m0 (init n) (Out d) (Aw d) (fun m s r => EMeas TS d (m d) s r) where
  pos := fun _ _ hm => emeas_pos hm
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    refine emeas_step hn hr.reach k v hP hP' hm (fun hS => ?_) (fun hkd ha hb => ?_)
    · rcases hnx d with ⟨hdk, hrs⟩ | h
      · rw [← hdk] at hrs; unfold atReset at hrs; unfold inSched at hS; omega
      · exact h
    · subst hkd; exact hok ha hb

/-! ## The theorems -/

/-- **The tick brings a CPU to its drain.** On every schedule the
tick's discipline allows, from any state it reaches, CPU `d` is at
the exchange that begins its drain before the CPUs it waits on have
taken `ENTER_MAX n TS` steps between them: the rest of the pass it is
in, its slice, and the arrival the tick finds it in. -/
theorem enter_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {m0 m : Clock n}
    (hr : PReach prog (tick TS) m0 (init n) m s) {σ : Trace n} {c : Nat}
    (hd : Paced prog (tick TS) m s σ) (ha : Awaited prog (Out d) (Aw d) s σ c) :
    c ≤ ENTER_MAX n TS := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach TS d (m d)
  exact Nat.le_trans ((enter_ranked hn TS m0 d).bound hr hm hd ha) hle

/-- **From a thread's own work**, outside `schedule`: within the slice
and one arrival (loop_irq3's `work_bounded`). -/
theorem arrival_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {m0 m : Clock n}
    (hr : PReach prog (tick TS) m0 (init n) m s) (hS : ¬ inSched (s.cpu d).pc) {σ : Trace n}
    {c : Nat} (hd : Paced prog (tick TS) m s σ) (ha : Awaited prog (Out d) (Aw d) s σ c) :
    c ≤ TS + WORK n + 1 := by
  obtain ⟨r, hm, -, hle⟩ := emeas_any hn hr.reach TS d (m d)
  exact Nat.le_trans ((enter_ranked hn TS m0 d).bound hr hm hd ha) (hle hS)

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps of a schedule the tick allows, `d` is at its drain within
`F * ENTER_MAX n TS` steps. -/
theorem enter_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS F : Nat} {m0 m : Clock n}
    (hr : PReach prog (tick TS) m0 (init n) m s) (hP : Out d s) {σ : Trace n}
    (hd : Paced prog (tick TS) m s σ) (hF : Fair F σ) (hlen : F * ENTER_MAX n TS ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ Out d (runTrace prog s τ) := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach TS d (m d)
  exact (enter_ranked hn TS m0 d).fair_exit (waits_of hn d _) r m s σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-! ## Without the discipline, no bound

One CPU, and the schedule on which every choice is 1: the thread
blocks (idle does not, and goes on), wakes thread 6 onto CPU 1's wake
list, which nothing drains, and from then on chooses another arrival,
finds thread 6 not BLOCKED, and chooses another. It never reaches its
drain, and every step is its own. -/

/-- The loop the schedule settles into: thread 6 is WAKING for good. -/
def Spin (s : Sys 1) : Prop :=
  s.g "state" 6 = 3 ∧
  ((s.cpu 0).pc = 81 ∨ ((s.cpu 0).pc = 82 ∧ (s.cpu 0).l "more" = 1) ∨
   ((s.cpu 0).pc = 22 ∧ (s.cpu 0).l "more" = 1) ∨ (s.cpu 0).pc = 23 ∨
   ((s.cpu 0).pc = 24 ∧ (s.cpu 0).l "t" = 1) ∨ ((s.cpu 0).pc = 25 ∧ (s.cpu 0).l "t" = 6) ∨
   ((s.cpu 0).pc = 26 ∧ (s.cpu 0).l "old" = 3))

theorem spin_step {s : Sys 1} (h : Spin s) : Spin (step prog s 0 1) := by
  obtain ⟨hs, hp | ⟨hp, hm⟩ | ⟨hp, hm⟩ | hp | ⟨hp, ht⟩ | ⟨hp, ht⟩ | ⟨hp, ho⟩⟩ := h <;>
  · step_simp hp prog_eq with [progL]
    simp [Spin, upd_apply, Store.set_def, *]

/-- The schedule: `j` steps of CPU 0, every choice 1. -/
def laxTrace (j : Nat) : Trace 1 := List.replicate j (0, 1)

theorem laxTrace_succ (j : Nat) : laxTrace (j + 1) = laxTrace j ++ [(0, 1)] := by
  unfold laxTrace
  rw [List.replicate_succ']

/-- Where CPU 0 is on the way into the loop: never in `schedule`,
never at a lock. -/
def laxAt (p : Nat) : Bool := decide (p ≤ 33) || (decide (76 ≤ p) && decide (p ≤ 82))

set_option maxRecDepth 100000 in
theorem lax_prefix : ∀ j, j < 37 →
    laxAt ((runTrace prog (init 1) (laxTrace j)).cpu 0).pc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lax_spin : Spin (runTrace prog (init 1) (laxTrace 36)) := by
  unfold Spin; decide +kernel

theorem lax_at (j : Nat) : laxAt ((runTrace prog (init 1) (laxTrace j)).cpu 0).pc = true := by
  by_cases hj : j < 37
  · exact lax_prefix j hj
  · have hs : ∀ i, Spin (runTrace prog (init 1) (laxTrace (36 + i))) := by
      intro i
      induction i with
      | zero => exact lax_spin
      | succ i ih =>
        rw [← Nat.add_assoc, laxTrace_succ, runTrace_append]
        exact spin_step ih
    have := hs (j - 36)
    rw [show 36 + (j - 36) = j from by omega] at this
    obtain ⟨-, hp⟩ := this
    simp only [laxAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **Without the discipline there is no bound.** On one CPU, along
the schedule that always chooses 1, the CPU is never at its drain and
every step is a step of the CPU waited on: `j` awaited steps with the
goal still pending, for every `j`. The schedule is not one the tick
allows once the clock has reached `TS`. -/
theorem lax_runs_on (j : Nat) :
    ∀ i, i ≤ j → Awaited prog (Out 0) (Aw 0)
      (runTrace prog (init 1) (laxTrace (j - i))) (laxTrace i) i := by
  intro i
  induction i with
  | zero => intro _; exact .nil _
  | succ i ih =>
    intro hi
    have hat := lax_at (j - (i + 1))
    simp only [laxAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hat
    have hnext : runTrace prog (init 1) (laxTrace (j - i)) =
        step prog (runTrace prog (init 1) (laxTrace (j - (i + 1)))) 0 1 := by
      rw [show j - i = (j - (i + 1)) + 1 from by omega, laxTrace_succ, runTrace_append]
      rfl
    have hrest := ih (by omega)
    rw [hnext] at hrest
    refine .hit (by unfold Out; omega) ?_ hrest
    unfold Aw
    rw [ite_eq_right (fun h => by have := h.1; unfold inTenure at this; omega),
      ite_eq_right (fun h => by have := h.1; omega)]

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_bounded

/-- info: 'Scheduler.Whole4.arrival_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrival_bounded

/-- info: 'Scheduler.Whole4.enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_fair

/-- info: 'Scheduler.Whole4.lax_runs_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lax_runs_on

end Scheduler.Whole4
