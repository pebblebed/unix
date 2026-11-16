-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_ql
import scheduler.loop_irq3

/-!
# scheduler/whole3_qt.lean

The third family's twin of scheduler/whole2_qt.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/loop_irq3.lean's tick, of the loop with requeues beside it
(PLAN.md, row B1b, G7): what brings a CPU to `schedule`, on the joined
system of scheduler/whole3_qa.lean.

The discipline is that module's, read of the joined system
(`Whole3Q.tick TS`): each CPU has a clock, which counts the steps of
whoever that CPU waits on from the last reset of its slice and may run
faster; once it has reached `TS` the choice that keeps the CPU at its
thread's work (`more`, pcs 21 and 68) is 0. Whoever a CPU waits on is
scheduler/whole3_ql.lean's `AwJ`: a CPU, or the agent whose requeue
holds the ticket being served at the lock the CPU spins for. So an
agent's steps inside its tenure are counted, by the clock and by the
bound, exactly where a CPU's would be; an agent has no slice and no
clock of its own, and the discipline constrains no choice of its.

* `Whole3Q.enter_bounded`: from any state the discipline reaches, CPU
  `d` is at its drain's exchange before those it waits on have taken
  `ENTER_MAX (n + m) TS = SCHED_MAX (n + m) + TS + WORK (n + m) + 1`
  steps: loop_irq3's bound, an agent one more party at each lock.
* `Whole3Q.work_bounded`: from outside `schedule`, within `TS + WORK
  (n + m) + 1`.
* `Whole3Q.enter_fair`: where every CPU and every agent moves in every
  `F` steps, within `F * ENTER_MAX (n + m) TS` steps of all of them.

The proofs of a CPU's own steps and of another CPU's are loop_irq3's
(generated from its text, the agents a parameter); an agent's step
moves no CPU and can change of a CPU's ranking only its wait at a lock
(`wrk_agent`, by whole3_ql's `lockPart_agent`). That there is no bound
without the discipline is loop_irq3's `lax_runs_on`, of the loop
alone; scheduler/whole3_rq_sim.py `--lax` is the same of the joined
system, on executions.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3Q
open Model Scheduler.Whole3

variable {n m : Nat} {s : Sys n} {ag : Fin m → Cpu}
variable {x y : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-! ## The discipline -/

/-- The tick, with timeslice `TS`, of the joined system: a clock for
each CPU that runs at least as fast as whoever that CPU waits on
steps, a CPU or an agent, reset with the slice, and a CPU's choice of
`more` forced to 0 once its clock has reached `TS`. -/
def tick (TS : Nat) : Actors.Pace (Joint n m) (Actor n m) (Clock n) where
  ok c x b v := ∀ k, b = .inl k → atMore (x.p.cpu k).pc → TS ≤ c k → v ≠ 1
  next c x b _ c' :=
    ∀ d, (b = .inl d ∧ atReset (x.p.cpu d).pc) ∨ (c d ≤ c' d ∧ (AwJ d x b → c d < c' d))

/-- The discipline stops no CPU and no agent. -/
theorem tick_total (TS : Nat) (c : Clock n) (x : Joint n m) (b : Actor n m) :
    ∃ c', (tick TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).ok c x b 0 ∧
      (tick TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).next c x b 0 c' :=
  ⟨fun d => c d + 1, fun _ _ _ _ => by decide,
    fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-- `d` is not at its drain's exchange: the goal pending. -/
def OutJ (d : Fin n) (x : Joint n m) : Prop := (x.p.cpu d).pc ≠ 70

/-! ## Where a step leads -/
theorem flow {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) :
    ((s.cpu k).pc ≤ 69 → ((step prog s k v).cpu k).pc ≤ 70) ∧
    (70 ≤ (s.cpu k).pc → inSched ((step prog s k v).cpu k).pc ∨
      ((s.cpu k).pc = 248 ∧ ((step prog s k v).cpu k).pc = 6)) := by
  rcases coverFlow _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblFlow hm
    simp only [chkFlow, Bool.and_eq_true, List.all_eq_true] at hchk
    have hpc := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [h] using hpc
    · have h' : ¬ (s.cpu k).pc ≤ 69 := by omega
      simp only [h', ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hpc
      unfold inSched
      omega
  · have : ((step prog s k v).cpu k).pc = 7 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun _ => by omega, fun h => by omega⟩
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun _ => by omega, fun h => by omega⟩
  · have := hG.land k v hp
    exact ⟨fun h => by omega, fun _ => Or.inl (by unfold inSched; omega)⟩

/-- No CPU runs off the end of the program. -/
theorem pc_lt (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x) (k : Fin n) :
    (x.p.cpu k).pc < 249 := by
  induction h with
  | refl => simp [jinit, init]
  | @next x b v hr ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    cases b with
    | inl j =>
      show ((step prog x.p j v).cpu k).pc < 249
      by_cases hjk : k = j
      · subst hjk
        have hf := flow hG k v ih
        by_cases h65 : (x.p.cpu k).pc ≤ 69
        · have := hf.1 h65; omega
        · rcases hf.2 (by omega) with h1 | h1
          · unfold inSched at h1; omega
          · omega
      · rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | inr j => rw [(agent_step hq j v).cpu]; exact ih

/-- The round count's bound, of every reachable state. -/
theorem local_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x)
    (d : Fin n) : LocalInv (x.p.cpu d) := by
  induction h with
  | refl =>
    exact ⟨fun h => by simp [jinit, init] at h, fun h => by simp [jinit, init] at h,
      fun h => by simp [jinit, init] at h⟩
  | @next x b v hr ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    cases b with
    | inl j =>
      show LocalInv ((step prog x.p j v).cpu d)
      by_cases hjd : d = j
      · subst hjd
        have hf := flow hG d v (pc_lt hn hr d)
        by_cases h65 : (x.p.cpu d).pc ≤ 69
        · have := hf.1 h65
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
        · rcases hf.2 (by omega) with h1 | h1
          · exact (mu_own hG d v ih (by unfold inSched; have := pc_lt hn hr d; omega) h1).1
          · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
      · rw [step_cpu_other prog x.p j d v hjd]; exact ih
    | inr j => rw [(agent_step hq j v).cpu]; exact ih

/-- The pass's ranking never exceeds its value at the drain's
exchange. -/
theorem mu_le (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x) (d : Fin n) :
    inSched (x.p.cpu d).pc → ∀ L, JW x.p L → mu x.ag x.p d (L.LD d).length ≤ SCHED_MAX (n + m) := by
  induction h with
  | refl => intro h; simp [jinit, init, inSched] at h
  | @next x b v hr ih =>
    intro hP' L' hW'
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    cases b with
    | inl j =>
      have hP1 : inSched ((step prog x.p j v).cpu d).pc := hP'
      have hW1 : JW (step prog x.p j v) L' := hW'
      have hL : Lstep x.p j L = L' := (JW_step_fn hG.jw hG.fw j v).unique hW1
      subst hL
      show mu x.ag (step prog x.p j v) d ((Lstep x.p j L).LD d).length ≤ SCHED_MAX (n + m)
      by_cases hjd : j = d
      · subst hjd
        have hf := flow hG j v (pc_lt hn hr j)
        by_cases h65 : (x.p.cpu j).pc ≤ 69
        · have h66 : ((step prog x.p j v).cpu j).pc = 70 := by
            have := hf.1 h65; unfold inSched at hP1; omega
          rw [mu_entry j _ h66]; exact Nat.le_refl _
        · have hP : inSched (x.p.cpu j).pc := by
            unfold inSched; have := pc_lt hn hr j; omega
          have := (mu_own hG j v (local_reach hn hr j) hP hP1).2.1
          exact Nat.le_trans this (ih hP L hG.jw)
      · have hc := step_cpu_other prog x.p j d v (Ne.symm hjd)
        rw [hc] at hP1
        exact Nat.le_trans (mu_other hG d j hjd v).1 (ih hP1 L hG.jw)
    | inr j =>
      have hA := agent_step hq j v
      obtain ⟨a', Q', L1, hq', hL1⟩ := qi_jstep hn hq (.inr j) v
      have e1 := hL1 j rfl
      subst e1
      have hL : L1 = L' := hq'.jw.unique hW'
      subst hL
      have hP : inSched (x.p.cpu d).pc := by rw [← hA.cpu]; exact hP'
      exact Nat.le_trans (mu_agent hG hA d _).1 (ih hP L1 hG.jw)

/-- The ranking once the clock has run out. -/
def wrk (ag : Fin m → Cpu) (s : Sys n) (c : Cpu) : Nat := wbase (n + m) c + lockPart ag s c

theorem lockPart_pos {c : Cpu} (h : holding c) : 0 < lockPart ag s c := by
  unfold lockPart
  simp only [h, ↓reduceIte]
  split
  · exact rkOwner_pos c
  · omega

theorem lockPart_41 (hr : ∀ j, (ag j).pc ≤ 62) {c : Cpu} (h : c.pc = 41) :
    lockPart ag s c ≤ 21 + (n + m) * CORE := by
  have h1 := lockPart_le hr s (c := c) (by simp [inCrit, h])
  have h2 : SEC c = 15 := by simp [SEC, h]
  omega

theorem lockPart_cr (hr : ∀ j, (ag j).pc ≤ 62) {c : Cpu} (h1 : 41 ≤ c.pc) (h2 : c.pc ≤ 60) :
    lockPart ag s c ≤ 21 + (n + m) * CORE := by
  by_cases hc : inCrit c
  · have hs : SEC c = 15 := by
      unfold SEC; simp only [show ¬ (129 ≤ c.pc ∧ c.pc ≤ 160) from by omega, ↓reduceIte]
    have hr' : rkOwner c ≤ 15 := by
      unfold rkOwner rkSec; simp only [hc, h2, ↓reduceIte]
      unfold inCrit at hc; omega
    have hw := wait_le hr s c
    unfold lockPart
    (repeat' split) <;> omega
  · have := lockPart_le hr s hc
    have hs : SEC c = 15 := by
      unfold SEC; simp only [show ¬ (129 ≤ c.pc ∧ c.pc ≤ 160) from by omega, ↓reduceIte]
    omega

theorem wrk_le (hr : ∀ j, (ag j).pc ≤ 62) {c : Cpu} (h : c.pc ≤ 69) :
    wrk ag s c ≤ WORK (n + m) := by
  unfold wrk WORK
  by_cases h1 : 41 ≤ c.pc ∧ c.pc ≤ 60
  · have := lockPart_cr (s := s) hr h1.1 h1.2
    have : wbase (n + m) c = 6 := by
      unfold wbase
      simp only [show ¬ c.pc ≤ 21 from by omega, show ¬ c.pc = 22 from by omega,
        show ¬ c.pc ≤ 40 from by omega, h1.2, ↓reduceIte]
    omega
  · have hl : lockPart ag s c = 0 := lockPart_out (by unfold holding; omega)
    have := (wbase_bd (n := n + m) h).2
    omega

theorem wrk_pos {c : Cpu} (h : c.pc ≤ 69) : 0 < wrk ag s c := by
  have := (wbase_bd (n := n + m) h).1
  unfold wrk; omega

set_option hygiene false in
/-- One step of `d` outside a lock lowers `wrk`. -/
macro "w2q_k " hp:ident : tactic =>
  `(tactic| (refine lt_both ?_
             step_simp $hp prog_eq with [progL]
             first
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *]; done)
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *]; omega)
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *] <;> split <;> omega)))

/-- `d`'s own steps before the lock of an arrival. -/
theorem wrk_own_a (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 39)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 70) :
    wrk ag (step prog s d v) ((step prog s d v).cpu d) ≤ wrk ag s (s.cpu d) ∧
    (Aw d s d → wrk ag (step prog s d v) ((step prog s d v).cpu d) < wrk ag s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 40 with hp
  · w2q_k hp   -- 0
  · w2q_k hp   -- 1
  · w2q_k hp   -- 2
  · w2q_k hp   -- 3
  · w2q_k hp   -- 4
  · w2q_k hp   -- 5
  · w2q_k hp   -- 6
  · w2q_k hp   -- 7
  · w2q_k hp   -- 8
  · by_cases hc : (s.cpu d).l "op" = 1   -- 9
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 10
  · by_cases hc : (s.cpu d).l "self" = (s.cpu d).l "idl"   -- 11
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 12
  · w2q_k hp   -- 13
  · w2q_k hp   -- 14
  · w2q_k hp   -- 15
  · w2q_k hp   -- 16
  · w2q_k hp   -- 17
  · w2q_k hp   -- 18
  · w2q_k hp   -- 19
  · w2q_k hp   -- 20
  · have hv1 := hv (Or.inl hp)   -- 21
    by_cases hv2 : v < 2
    · w2q_k hp
    · w2q_k hp
  · by_cases hc : (s.cpu d).l "more" = 1   -- 22
    · w2q_k hp
    · exfalso; apply hP'
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hc]
  · w2q_k hp   -- 23
  · w2q_k hp   -- 24
  · w2q_k hp   -- 25
  · by_cases hc : (s.cpu d).l "old" = 0   -- 26
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 27
  · w2q_k hp   -- 28
  · w2q_k hp   -- 29
  · w2q_k hp   -- 30
  · by_cases hc : (s.cpu d).l "kind" = 0   -- 31
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 32
  · w2q_k hp   -- 33
  · w2q_k hp   -- 34
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 35
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 36
  · w2q_k hp   -- 37
  · w2q_k hp   -- 38
  · w2q_k hp   -- 39
  · omega

/-- `d`'s own steps after the lock of an arrival. -/
theorem wrk_own_c (d : Fin n) (v : Nat) (hr : 61 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 69)
    (hv : atMore (s.cpu d).pc → v ≠ 1) :
    wrk ag (step prog s d v) ((step prog s d v).cpu d) ≤ wrk ag s (s.cpu d) ∧
    (Aw d s d → wrk ag (step prog s d v) ((step prog s d v).cpu d) < wrk ag s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 61 .. 70 with hp
  · omega
  · w2q_k hp   -- 61
  · w2q_k hp   -- 62
  · w2q_k hp   -- 63
  · w2q_k hp   -- 64
  · w2q_k hp   -- 65
  · w2q_k hp   -- 66
  · w2q_k hp   -- 67
  · have hv1 := hv (Or.inr hp)   -- 68
    by_cases hv2 : v < 2
    · w2q_k hp
    · w2q_k hp
  · w2q_k hp   -- 69
  · omega

/-- `d`'s own steps at the lock of an arrival: the take, the tenure,
the release. -/
theorem wrk_own_b {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag))
    (hrng : ∀ j, (ag j).pc ≤ 62) (d : Fin n) (v : Nat)
    (hr : 40 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 60) :
    wrk ag (step prog s d v) ((step prog s d v).cpu d) ≤ wrk ag s (s.cpu d) ∧
    (Aw d s d → wrk ag (step prog s d v) ((step prog s d v).cpu d) < wrk ag s (s.cpu d)) := by
  by_cases h40 : (s.cpu d).pc = 40
  · have hpc : ((step prog s d v).cpu d).pc = 41 := by
      step_simp h40 prog_eq with [progL]; simp [upd_apply, h40]
    have h1 := lockPart_41 hrng (s := step prog s d v) hpc
    have h2 : wbase (n + m) ((step prog s d v).cpu d) = 6 := wbase_lock (by omega) (by omega)
    have h3 : wrk ag s (s.cpu d) = 28 + (n + m) * CORE := by
      have hl : lockPart ag s (s.cpu d) = 0 := lockPart_out (by simp [holding, h40])
      simp [wrk, wbase, h40, hl]
    refine lt_both ?_
    rw [h3]; unfold wrk; omega
  · have hh : holding (s.cpu d) := Or.inl ⟨by omega, hr.2⟩
    have hb := wbase_lock (n := n + m) (c := s.cpu d) (by omega) hr.2
    rcases lock_cases hJ d v with hS | hT | hV
    · have hl := lockPart_own hJ d v hS hh
      have hs := (hS.site hh).1
      rw [siteB_one.2 ⟨by omega, hr.2⟩] at hs
      have hb' := wbase_lock (n := n + m) (siteB_one.1 hs).1 (siteB_one.1 hs).2
      unfold wrk
      rw [hb, hb']
      exact ⟨by omega, fun ha => by have := hl.2 (aw_self_turn hh ha); omega⟩
    · exact absurd hh hT.nh
    · have h56 : (s.cpu d).pc = 60 := by have := hV.pcs; omega
      have hpc : ((step prog s d v).cpu d).pc = 61 := by
        step_simp h56 prog_eq with [progL]; simp [upd_apply, h56]
      have hl' : lockPart ag (step prog s d v) ((step prog s d v).cpu d) = 0 := lockPart_out hV.nh'
      have hpos := lockPart_pos (s := s) (ag := ag) hh
      refine lt_both ?_
      unfold wrk
      rw [hb, hl']
      simp [wbase, hpc]
      omega

/-- No step of `d` outside `schedule` raises `wrk`, and a step it
takes while it waits on no other CPU lowers it; the discipline's
choice is what makes this so at 21 and 68. -/
theorem wrk_own {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag))
    (hrng : ∀ j, (ag j).pc ≤ 62) (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 69)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 70) :
    wrk ag (step prog s d v) ((step prog s d v).cpu d) ≤ wrk ag s (s.cpu d) ∧
    (Aw d s d → wrk ag (step prog s d v) ((step prog s d v).cpu d) < wrk ag s (s.cpu d)) := by
  by_cases h1 : (s.cpu d).pc ≤ 39
  · exact wrk_own_a d v h1 hv hP'
  · by_cases h2 : (s.cpu d).pc ≤ 60
    · exact wrk_own_b hJ hrng d v ⟨by omega, h2⟩
    · exact wrk_own_c d v ⟨by omega, hr⟩ hv

/-- No step of another CPU raises `wrk`, and a step of the CPU `d`
waits on lowers it. -/
theorem wrk_other {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag))
    (hrng : ∀ j, (ag j).pc ≤ 62) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (hr : (s.cpu d).pc ≤ 69) :
    wrk ag (step prog s k v) (s.cpu d) ≤ wrk ag s (s.cpu d) ∧
    (Aw d s k → wrk ag (step prog s k v) (s.cpu d) < wrk ag s (s.cpu d)) := by
  have h1 := lockPart_other_le hJ hrng d k hkd v
  unfold wrk
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := lockPart_other_lt hJ hrng d k hkd v c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c2; omega
    · exact absurd ha hkd

/-- An agent's step raises no CPU's `wrk`, and lowers it if the agent
is the one waited on. -/
theorem wrk_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) (d : Fin n) :
    wrk y.ag y.p (x.p.cpu d) ≤ wrk x.ag x.p (x.p.cpu d) ∧
    (AwJ d x (.inr j) → wrk y.ag y.p (x.p.cpu d) < wrk x.ag x.p (x.p.cpu d)) := by
  obtain ⟨h1, h2⟩ := lockPart_agent hG hA d
  unfold wrk
  exact ⟨by omega, fun ha => by have := h2 ha; omega⟩

/-! ## The ranking -/

/-- `r` is `d`'s ranking for reaching its drain against a clock that
reads `cl` and forces the choice at `B`: in `schedule`, the pass's
ranking and the clock's whole run and the work to come; outside, what
the clock has left and a whole arrival, or, the clock run out, `wrk`. -/
def EMeas (B : Nat) (d : Fin n) (cl : Nat) (x : Joint n m) (r : Nat) : Prop :=
  (inSched (x.p.cpu d).pc → ∃ r0, Meas d x r0 ∧ r = r0 + (B + WORK (n + m) + 1)) ∧
  (¬ inSched (x.p.cpu d).pc →
    r = if cl < B then B - cl + (WORK (n + m) + 1) else wrk x.ag x.p (x.p.cpu d))

theorem emeas_pos (hn : n ≤ Scheduler.Loop.NCPU) (hR : Actors.Reach jstep (jinit n m) x) {B : Nat}
    {d : Fin n} {cl r : Nat} (hm : EMeas B d cl x r) : 0 < r := by
  by_cases hS : inSched (x.p.cpu d).pc
  · obtain ⟨r0, -, e⟩ := hm.1 hS
    omega
  · have e := hm.2 hS
    have hlt := pc_lt hn hR d
    have h65 : (x.p.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have := wrk_pos (s := x.p) (ag := x.ag) h65
    rw [e]; split <;> omega

/-- **One step and the ranking**, whatever the clock: given that
outside `schedule` the clock does not run back and advances with
whoever is waited on, and that `d`'s choice of `more` is 0 once it has
reached `B`, no step of a CPU or an agent raises the ranking and a
step of whoever is waited on lowers it. -/
theorem emeas_step (hn : n ≤ Scheduler.Loop.NCPU) (hR : Actors.Reach jstep (jinit n m) x)
    {B : Nat} {d : Fin n} {cl cl' r : Nat} (b : Actor n m) (v : Nat) (hP : OutJ d x)
    (hP' : OutJ d (jstep x b v)) (hm : EMeas B d cl x r)
    (hclk : ¬ inSched (x.p.cpu d).pc → cl ≤ cl' ∧ (AwJ d x b → cl < cl'))
    (hv : b = .inl d → atMore (x.p.cpu d).pc → B ≤ cl → v ≠ 1) :
    ∃ r', EMeas B d cl' (jstep x b v) r' ∧ r' ≤ r ∧ (AwJ d x b → r' < r) := by
  obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hR
  have hrng : ∀ j, (x.ag j).pc ≤ 62 := fun j => (hG.rng j).2
  have hlt := pc_lt hn hR d
  have hP0 : (x.p.cpu d).pc ≠ 70 := hP
  by_cases hS : inSched (x.p.cpu d).pc
  · -- in `schedule`: the pass's ranking, until the return
    obtain ⟨r0, hM, e⟩ := hm.1 hS
    by_cases hS' : inSched ((jstep x b v).p.cpu d).pc
    · obtain ⟨r1, hM1, hle, hlt1⟩ := meas_step hn d hR b v hS hM hS'
      exact ⟨r1 + (B + WORK (n + m) + 1), ⟨fun _ => ⟨r1, hM1, rfl⟩, fun h => absurd hS' h⟩,
        by omega, fun ha => by have := hlt1 ha; omega⟩
    · -- the return: `d`'s own step
      cases b with
      | inr j => exact absurd (by rw [(agent_step hq j v).cpu]; exact hS) hS'
      | inl k =>
        have hS1 : ¬ inSched ((step prog x.p k v).cpu d).pc := hS'
        have hkd : k = d := by
          apply Classical.byContradiction
          intro hne
          rw [step_cpu_other prog x.p k d v (Ne.symm hne)] at hS1
          exact hS1 hS
        subst hkd
        have h65' : ((step prog x.p k v).cpu k).pc ≤ 69 := by
          rcases (flow hG k v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
          · exact absurd h1 hS1
          · omega
        have hpos := (ranked hn k).pos (Actors.Reach.free hR) hS hM
        have hrng' : ∀ j, ((jstep x (.inl k) v).ag j).pc ≤ 62 := hrng
        have hw : wrk (jstep x (.inl k) v).ag (jstep x (.inl k) v).p ((jstep x (.inl k) v).p.cpu k) ≤
            WORK (n + m) := wrk_le (s := (jstep x (.inl k) v).p) hrng' h65'
        refine ⟨_, ⟨fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both ?_
        split <;> omega
  · -- outside it: the clock, then `wrk`
    have h65 : (x.p.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have e := hm.2 hS
    have hclk := hclk hS
    -- the ranking after, given that `d` is still outside and what `wrk` did
    have fin : ¬ inSched ((jstep x b v).p.cpu d).pc →
        (jstep x b v).p.cpu d = (jstep x b v).p.cpu d →
        (¬ cl < B → wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) ≤
            wrk x.ag x.p (x.p.cpu d) ∧
          (AwJ d x b → wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) <
            wrk x.ag x.p (x.p.cpu d))) →
        wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) ≤ WORK (n + m) →
        ∃ r', EMeas B d cl' (jstep x b v) r' ∧ r' ≤ r ∧ (AwJ d x b → r' < r) := by
      intro hS' _ hwk hw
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
        exact hwk hm1
    cases b with
    | inl k =>
      have hP1 : ((step prog x.p k v).cpu d).pc ≠ 70 := hP'
      have hrng' : ∀ j, ((jstep x (.inl k) v).ag j).pc ≤ 62 := hrng
      by_cases hkd : k = d
      · subst hkd
        have h65' : ((step prog x.p k v).cpu k).pc ≤ 69 := by
          have := (flow hG k v hlt).1 h65; omega
        have hS' : ¬ inSched ((step prog x.p k v).cpu k).pc := by unfold inSched; omega
        exact fin hS' rfl
          (fun hm1 => wrk_own hG.jq hrng k v h65 (fun ha => hv rfl ha (by omega)) hP1)
          (wrk_le (s := (jstep x (.inl k) v).p) hrng' h65')
      · have hc : (step prog x.p k v).cpu d = x.p.cpu d :=
          step_cpu_other prog x.p k d v (Ne.symm hkd)
        have hS' : ¬ inSched ((step prog x.p k v).cpu d).pc := by rw [hc]; exact hS
        have h65' : ((step prog x.p k v).cpu d).pc ≤ 69 := by rw [hc]; exact h65
        refine fin hS' rfl (fun _ => ?_) (wrk_le (s := (jstep x (.inl k) v).p) hrng' h65')
        show wrk x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) ≤ _ ∧
          (Aw d x.p k → wrk x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) < _)
        rw [hc]
        exact wrk_other hG.jq hrng d k hkd v h65
    | inr j =>
      have hA := agent_step hq j v
      obtain ⟨a', Q', L', hq', -⟩ := qi_jstep hn hq (.inr j) v
      have hc : (jstep x (.inr j) v).p.cpu d = x.p.cpu d := by rw [hA.cpu]
      have hS' : ¬ inSched ((jstep x (.inr j) v).p.cpu d).pc := by rw [hc]; exact hS
      have h65' : ((jstep x (.inr j) v).p.cpu d).pc ≤ 69 := by rw [hc]; exact h65
      refine fin hS' rfl (fun _ => ?_)
        (wrk_le (s := (jstep x (.inr j) v).p) (fun j' => (hq'.rng j').2) h65')
      rw [hc]
      exact wrk_agent hG hA d

/-- Every reachable state has a ranking, within the bound. -/
theorem emeas_any (hn : n ≤ Scheduler.Loop.NCPU) (hR : Actors.Reach jstep (jinit n m) x) (B : Nat)
    (d : Fin n) (cl : Nat) :
    ∃ r, EMeas B d cl x r ∧ r ≤ SCHED_MAX (n + m) + B + WORK (n + m) + 1 ∧
      (¬ inSched (x.p.cpu d).pc → r ≤ B + WORK (n + m) + 1) := by
  obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hR
  by_cases hS : inSched (x.p.cpu d).pc
  · have hle := mu_le hn hR d hS L hG.jw
    exact ⟨_, ⟨fun _ => ⟨_, ⟨L, hG.jw, local_reach hn hR d, rfl⟩, rfl⟩, fun h => absurd hS h⟩,
      by omega, fun h => absurd hS h⟩
  · have h65 : (x.p.cpu d).pc ≤ 69 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le (s := x.p) (fun j => (hG.rng j).2) h65
    have hb : (if cl < B then B - cl + (WORK (n + m) + 1) else wrk x.ag x.p (x.p.cpu d)) ≤
        B + WORK (n + m) + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h hS, fun _ => rfl⟩, by omega, fun _ => hb⟩

/-- The ranking is one, on the schedules the tick allows. -/
theorem enter_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n) (d : Fin n) :
    Actors.PRanked jstep (tick TS) c0 (jinit n m) (OutJ d) (AwJ d)
      (fun c x r => EMeas TS d (c d) x r) where
  pos := fun hr _ hm => emeas_pos hn hr.reach hm
  step := by
    intro c c' x r b v hr hP hm hok hnx hP'
    refine emeas_step hn hr.reach b v hP hP' hm (fun hS => ?_) (fun hb ha hB => ?_)
    · rcases hnx d with ⟨hdk, hrs⟩ | h
      · unfold atReset at hrs; unfold inSched at hS; omega
      · exact h
    · exact hok d hb ha hB

/-! ## The theorems -/

/-- **The tick brings a CPU to its drain, requeues beside it.** On
every schedule of the joined system the tick's discipline allows, from
any state it reaches, CPU `d` is at the exchange that begins its drain
before those it waits on, CPUs and agents, have taken `ENTER_MAX (n +
m) TS` steps between them. -/
theorem enter_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (tick TS) c0 (jinit n m) c x) {σ : Actors.Trace (Actor n m)}
    {k : Nat} (hd : Actors.Paced jstep (tick TS) c x σ)
    (ha : Actors.Awaited jstep (OutJ d) (AwJ d) x σ k) : k ≤ ENTER_MAX (n + m) TS := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach TS d (c d)
  exact Nat.le_trans ((enter_ranked hn TS c0 d).bound hr hm hd ha) hle

/-- **From a thread's own work**, outside `schedule`: within the slice
and one arrival. -/
theorem work_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (tick TS) c0 (jinit n m) c x) (hS : ¬ inSched (x.p.cpu d).pc)
    {σ : Actors.Trace (Actor n m)} {k : Nat} (hd : Actors.Paced jstep (tick TS) c x σ)
    (ha : Actors.Awaited jstep (OutJ d) (AwJ d) x σ k) : k ≤ TS + WORK (n + m) + 1 := by
  obtain ⟨r, hm, -, hle⟩ := emeas_any hn hr.reach TS d (c d)
  exact Nat.le_trans ((enter_ranked hn TS c0 d).bound hr hm hd ha) (hle hS)

/-- **Under a scheduler.** If every CPU and every agent moves in every
`F` consecutive steps of a schedule the tick allows, `d` is at its
drain within `F * ENTER_MAX (n + m) TS` steps. -/
theorem enter_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS F : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (tick TS) c0 (jinit n m) c x) (hP : OutJ d x)
    {σ : Actors.Trace (Actor n m)} (hd : Actors.Paced jstep (tick TS) c x σ)
    (hF : Actors.Fair F σ) (hlen : F * ENTER_MAX (n + m) TS ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ OutJ d (Actors.runTrace jstep x τ) := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach TS d (c d)
  exact (enter_ranked hn TS c0 d).fair_exit (waits_of hn d _) r c x σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3Q.enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_bounded

/-- info: 'Scheduler.Whole3Q.work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms work_bounded

/-- info: 'Scheduler.Whole3Q.enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_fair

end Scheduler.Whole3Q
