-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_live
import model.Pace

/-!
# scheduler/loop_irq3.lean

The third family's twin of scheduler/loop_irq2.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

the first loop_irq.lean over the second family's program
(scheduler/whole3.lean, the loop over the doubly linked run queue;
PLAN.md, "In flight"): its statements and proofs at this program's
pcs, in `Scheduler.Whole3`.
An arrival's enqueue is four instructions longer here, so `WORK n` is
47 + n * CORE where it was 43 + n * CORE.
What follows is that module's account, the pcs this program's.

What brings a CPU to `schedule`: the tick, as a discipline on the
schedules of the scheduler loop (`prog`, scheduler/whole3.lean).

scheduler/whole3_live.lean bounds a pass through `schedule` from the
drain's exchange. Nothing in the program brings a CPU there: before
the drain the test has the thread's own work (the arrivals, pcs 21 to
69: threads made runnable here, or pushed to another CPU's wake list
as a stub's wake is), and a choice, `more`, that keeps the CPU at it
for as long as the schedule likes, as a thread may run for ever. What
ends a thread's run in the kernel is the timer: its stub counts the
slice down (scheduler/sched.c, `sched_tick`) and sets need-resched,
and the return from the interrupt, or the `preempt_enable` that ends
a section the interrupt found, enters `schedule` (`sched_irq_exit`).

Why not `n + n` agents (HACKING.md, recipe 12). In
concurrency/xcall_irq.lean and scheduler/wakelist_irq.lean the stub's
work is code of the program, and an agent of its own runs it. Here
the stub's work on the modelled state is already the thread level's:
a stub's wake is one of the test's arrivals (scheduler/whole3.lean),
and what the tick and the reschedule interrupt write, need-resched
and the slice, no proof reads. What they do to this program is one
thing: they end the CPU's stay in its thread's work. So the interrupt
is a discipline on a choice the program already has, with a clock
beside the system (model/Pace.lean): `tick TS`.

* The clock of CPU `c` counts the steps of the CPU `c` waits on
  (`Aw c`: itself; the holder of the ticket being served while it
  spins; the pusher of a link it reads as pending), from the last
  reset of its slice (the stores of SLICE_TICKS in `schedule`, pcs 178
  and 191). It may run faster, never slower.
* Once the clock has reached `TS`, the choice of `more` (pcs 21 and
  68) is 0: the CPU goes to its drain.

`TS` is the timeslice of scheduler/INVARIANTS.md, a symbolic constant:
the bound on the steps, of the CPUs waited on, from a slice's reset to
need-resched being set. It is not the tick's period `T`: the stub
sets need-resched when SLICE_TICKS ticks have found the thread
running, so `TS` is SLICE_TICKS periods (and one period for the idle
thread, whose loop enters `schedule` after every interrupt). That the
kernel's tick is this discipline is read, not proved (below).

What is proved, of every schedule the discipline allows:

* `enter_bounded`: from any state, CPU `d` is at its drain's exchange
  before the CPUs it waits on have taken `ENTER_MAX n TS = SCHED_MAX n
  + TS + WORK n + 1` steps: the rest of a pass it is in, the slice, and
  the arrival the tick finds it in, which it finishes (`WORK n = 47 +
  n * CORE`: the model's value for the longest stretch a thread keeps
  a tick from preempting it, a run queue's lock and the waits for it
  included).
* `work_bounded`: from a state outside `schedule`, within `T + WORK n
  + 1`.
* `enter_fair`: under a scheduler that moves every CPU in every `F`
  steps, within `F * ENTER_MAX n TS` steps of all CPUs.
* `lax_runs_on`: without the discipline there is no bound. On one
  CPU, the schedule that always chooses 1 never reaches the drain,
  and every step of it is a step of the CPU waited on.

The ranking. In `schedule`, whole_live's `mu` and the slice and the
work still to come. Outside it, with the clock short of `TS`, what the
clock has left and a whole arrival; with the clock run out, `wrk`:
the steps left to the drain with no new arrival begun, the lock of
the one in progress as whole_live ranks a tenure (`lockPart`).
scheduler/loop_irq3_sim.py checks the ranking on executions, and that
it fails without the discipline; it was tried there first.

What is read, not proved. That the timer's interrupt arrives at
least once in every period while interrupts are enabled, that
`sched_tick` sets need-resched when SLICE_TICKS of them have found
the same thread running, that the idle loop enters `schedule` after
every interrupt, and that the return from an interrupt and
`preempt_enable` honour need-resched (time/INVARIANTS.md,
arch/x86_64/INVARIANTS.md, scheduler/sched.c): together, that the
kernel's schedules are `tick TS`'s for `TS` SLICE_TICKS periods; a
tick the timer raises while its CPU is masked is taken when the mask
ends, and the stretch that delays it is the arrival the clock's end
finds the CPU in, which `WORK n` counts (no masked stretch outlasting
a period: a tick raised while one is latched is lost, and the slice
is a period longer for each). That a period is at most so
many steps of the CPUs waited on: at any instant a CPU waits on one
CPU, and no CPU executes more than a bounded number of instructions
in a period. And that the arrivals stand for a thread's
work: in the program they come after `schedule` has stored the
preemption count and loaded `cur` and `idl` (pcs 17 to 20), so the
place a tick can end the work is the choice between two arrivals,
and an arrival, masked in the C where it enqueues here and
preemption-off where it pushes, is the model's window for both
INTR_OFF_MAX and CORE_MAX.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3
open Model

variable {n : Nat} {s : Sys n}

/-! ## The discipline -/

/-- Each CPU's clock: steps of the CPU it waits on since its slice
was reset. -/
abbrev Clock (n : Nat) := Fin n → Nat

/-- The choice that keeps a CPU at its thread's work. -/
def atMore (p : Nat) : Prop := p = 21 ∨ p = 68
/-- The stores that reset the slice. -/
def atReset (p : Nat) : Prop := p = 178 ∨ p = 191

/-- The pcs the discipline names, against the program text. -/
theorem tick_landmarks :
    prog[21]? = some (.choose "more" (.lit 2)) ∧ prog[68]? = some (.choose "more" (.lit 2)) ∧
    prog[22]? = some (.br (.eq (.var "more") (.lit 1)) 70) ∧
    prog[178]? = some (.store (Scheduler.Loop.sliceOf (.var "me")) Scheduler.Loop.cSLICE) ∧
    prog[191]? = some (.store (Scheduler.Loop.sliceOf (.var "me")) Scheduler.Loop.cSLICE) := by
  rw [prog_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tick, with timeslice `TS`: a clock that runs at least as fast
as the CPU waited on steps, reset with the slice, and the choice of
`more` forced to 0 once it has reached `TS`. -/
def tick (TS : Nat) : Pace n (Clock n) where
  ok m s k v := atMore (s.cpu k).pc → TS ≤ m k → v ≠ 1
  next m s k _ m' :=
    ∀ c, (c = k ∧ atReset (s.cpu k).pc) ∨ (m c ≤ m' c ∧ (Aw c s k → m c < m' c))

/-- The discipline stops no CPU: every CPU has an allowed step in
every state, so the schedules it allows are not few. -/
theorem tick_total (TS : Nat) (m : Clock n) (s : Sys n) (k : Fin n) :
    ∃ m', (tick TS : Pace n (Clock n)).ok m s k 0 ∧ (tick TS : Pace n (Clock n)).next m s k 0 m' :=
  ⟨fun c => m c + 1, fun _ _ => by decide, fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-- `d` is not at its drain's exchange: the goal pending. -/
def Out (d : Fin n) (s : Sys n) : Prop := (s.cpu d).pc ≠ 70

/-! ## Where a step leads -/

/-- Before the drain a step stays before it or reaches its exchange;
in `schedule` a step stays in it, but for the return. -/
def chkFlow (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q =>
    if p ≤ 69 then decide (q ≤ 70)
    else (decide (70 ≤ q) && decide (q ≤ 248)) || (p == 248 && q == 6))

def flowPcs : List Nat := (List.range 249).filter (fun p => p != 6 && p != 28 && p != 192)

set_option maxRecDepth 100000 in
theorem tblFlow : allAt chkFlow flowPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverFlow : ∀ p, p < 249 → p ∈ flowPcs ∨ p = 6 ∨ p = 28 ∨ p = 192 := by decide +kernel

theorem flow {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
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
theorem pc_lt (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).pc < 249 := by
  induction h with
  | refl => simp [init]
  | @next s j v hr ih =>
    by_cases hjk : k = j
    · subst hjk
      obtain ⟨Q, L, hG⟩ := good_reach hn hr
      have hf := flow hG k v ih
      by_cases h65 : (s.cpu k).pc ≤ 69
      · have := hf.1 h65; omega
      · rcases hf.2 (by omega) with h1 | h1
        · unfold inSched at h1; omega
        · omega
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-- The round count's bound, of every reachable state. -/
theorem local_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n) :
    LocalInv (s.cpu d) := by
  induction h with
  | refl =>
    exact ⟨fun h => by simp [init] at h, fun h => by simp [init] at h, fun h => by simp [init] at h⟩
  | @next s j v hr ih =>
    by_cases hjd : d = j
    · subst hjd
      obtain ⟨Q, L, hG⟩ := good_reach hn hr
      have hf := flow hG d v (pc_lt hn hr d)
      by_cases h65 : (s.cpu d).pc ≤ 69
      · have := hf.1 h65
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
      · rcases hf.2 (by omega) with h1 | h1
        · exact (mu_own hG d v ih (by unfold inSched; have := pc_lt hn hr d; omega) h1).1
        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    · rw [step_cpu_other prog s j d v hjd]; exact ih

/-- The pass's ranking never exceeds its value at the drain's
exchange. -/
theorem mu_le (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n) :
    inSched (s.cpu d).pc → ∀ L, JW s L → mu s d (L.LD d).length ≤ SCHED_MAX n := by
  induction h with
  | refl => intro h; simp [init, inSched] at h
  | @next s j v hr ih =>
    intro hP' L' hW'
    obtain ⟨Q, L, hG⟩ := good_reach hn hr
    have hL : Lstep s j L = L' := (JW_step_fn hG.jw hG.fw j v).unique hW'
    subst hL
    by_cases hjd : j = d
    · subst hjd
      have hf := flow hG j v (pc_lt hn hr j)
      by_cases h65 : (s.cpu j).pc ≤ 69
      · have h66 : ((step prog s j v).cpu j).pc = 70 := by
          have := hf.1 h65; unfold inSched at hP'; omega
        rw [mu_entry j _ h66]; exact Nat.le_refl _
      · have hP : inSched (s.cpu j).pc := by
          unfold inSched; have := pc_lt hn hr j; omega
        have := (mu_own hG j v (local_reach hn hr j) hP hP').2.1
        exact Nat.le_trans this (ih hP L hG.jw)
    · have hc := step_cpu_other prog s j d v (Ne.symm hjd)
      rw [hc] at hP'
      exact Nat.le_trans (mu_other hG d j hjd v).1 (ih hP' L hG.jw)

/-! ## The ranking outside `schedule` -/

/-- A thread's work that a tick does not cut short: one arrival, a run
queue's lock and the waits for it included, and the way to the drain. -/
def WORK (n : Nat) : Nat := 47 + n * CORE

/-- The bound: the rest of a pass, the slice, the work the tick finds. -/
def ENTER_MAX (n TS : Nat) : Nat := SCHED_MAX n + TS + WORK n + 1

/-- Steps left to the drain, by pc, with no new arrival begun; a wait
at the arrival's lock is `lockPart`'s. -/
def wbase (n : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 21 then 23 - c.pc
  else if c.pc = 22 then 1 + (if c.l "more" = 1 then 45 + n * CORE else 0)
  else if c.pc ≤ 40 then 68 - c.pc + n * CORE
  else if c.pc ≤ 60 then 6
  else if c.pc = 61 then 6
  else if c.pc = 62 then 5
  else if c.pc = 63 then 8
  else if c.pc = 64 then 7
  else if c.pc = 65 then 6
  else if c.pc = 66 then 5
  else if c.pc = 67 then 4
  else if c.pc = 68 then 3
  else 2 + (if c.l "more" = 1 then 45 + n * CORE else 0)

/-- The ranking once the clock has run out. -/
def wrk (s : Sys n) (c : Cpu) : Nat := wbase n c + lockPart s c

theorem lockPart_pos {c : Cpu} (h : holding c) : 0 < lockPart s c := by
  unfold lockPart
  simp only [h, ↓reduceIte]
  split
  · exact rkOwner_pos c
  · omega

theorem lockPart_41 {c : Cpu} (h : c.pc = 41) : lockPart s c ≤ 21 + n * CORE := by
  have h1 := lockPart_le s (c := c) (by simp [inCrit, h])
  have h2 : SEC c = 15 := by simp [SEC, h]
  omega

theorem lockPart_cr {c : Cpu} (h1 : 41 ≤ c.pc) (h2 : c.pc ≤ 60) : lockPart s c ≤ 21 + n * CORE := by
  by_cases hc : inCrit c
  · have hs : SEC c = 15 := by
      unfold SEC; simp only [show ¬ (129 ≤ c.pc ∧ c.pc ≤ 160) from by omega, ↓reduceIte]
    have hr : rkOwner c ≤ 15 := by
      unfold rkOwner rkSec; simp only [hc, h2, ↓reduceIte]
      unfold inCrit at hc; omega
    have hw := wait_le s c
    unfold lockPart
    (repeat' split) <;> omega
  · have := lockPart_le s hc
    have hs : SEC c = 15 := by
      unfold SEC; simp only [show ¬ (129 ≤ c.pc ∧ c.pc ≤ 160) from by omega, ↓reduceIte]
    omega

theorem wbase_bd {c : Cpu} (h : c.pc ≤ 69) : 0 < wbase n c ∧ wbase n c ≤ 47 + n * CORE := by
  pc_cases c.pc : 70 with hp
  all_goals first
    | omega
    | (simp [wbase, hp]; done)
    | (simp [wbase, hp]; omega)
    | (simp [wbase, hp]; split <;> omega)

theorem wrk_le {c : Cpu} (h : c.pc ≤ 69) : wrk s c ≤ WORK n := by
  unfold wrk WORK
  by_cases h1 : 41 ≤ c.pc ∧ c.pc ≤ 60
  · have := lockPart_cr (s := s) h1.1 h1.2
    have : wbase n c = 6 := by
      unfold wbase
      simp only [show ¬ c.pc ≤ 21 from by omega, show ¬ c.pc = 22 from by omega,
        show ¬ c.pc ≤ 40 from by omega, h1.2, ↓reduceIte]
    omega
  · have hl : lockPart s c = 0 := lockPart_out (by unfold holding; omega)
    have := (wbase_bd (n := n) h).2
    omega

theorem wrk_pos {c : Cpu} (h : c.pc ≤ 69) : 0 < wrk s c := by
  have := (wbase_bd (n := n) h).1
  unfold wrk; omega

theorem lt_both {a b : Nat} {p : Prop} (h : a < b) : a ≤ b ∧ (p → a < b) :=
  ⟨Nat.le_of_lt h, fun _ => h⟩

set_option hygiene false in
/-- One step of `d` outside a lock lowers `wrk`. -/
macro "w2_k " hp:ident : tactic =>
  `(tactic| (refine lt_both ?_
             step_simp $hp prog_eq with [progL]
             first
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *]; done)
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *]; omega)
               | (simp [wrk, wbase, lockPart, holding, $hp:ident, upd_apply, *] <;> split <;> omega)))

/-- `d`'s own steps before the lock of an arrival. -/
theorem wrk_own_a (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 39)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 70) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 40 with hp
  · w2_k hp   -- 0
  · w2_k hp   -- 1
  · w2_k hp   -- 2
  · w2_k hp   -- 3
  · w2_k hp   -- 4
  · w2_k hp   -- 5
  · w2_k hp   -- 6
  · w2_k hp   -- 7
  · w2_k hp   -- 8
  · by_cases hc : (s.cpu d).l "op" = 1   -- 9
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 10
  · by_cases hc : (s.cpu d).l "self" = (s.cpu d).l "idl"   -- 11
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 12
  · w2_k hp   -- 13
  · w2_k hp   -- 14
  · w2_k hp   -- 15
  · w2_k hp   -- 16
  · w2_k hp   -- 17
  · w2_k hp   -- 18
  · w2_k hp   -- 19
  · w2_k hp   -- 20
  · have hv1 := hv (Or.inl hp)   -- 21
    by_cases hv2 : v < 2
    · w2_k hp
    · w2_k hp
  · by_cases hc : (s.cpu d).l "more" = 1   -- 22
    · w2_k hp
    · exfalso; apply hP'
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hc]
  · w2_k hp   -- 23
  · w2_k hp   -- 24
  · w2_k hp   -- 25
  · by_cases hc : (s.cpu d).l "old" = 0   -- 26
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 27
  · w2_k hp   -- 28
  · w2_k hp   -- 29
  · w2_k hp   -- 30
  · by_cases hc : (s.cpu d).l "kind" = 0   -- 31
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 32
  · w2_k hp   -- 33
  · w2_k hp   -- 34
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 35
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 36
  · w2_k hp   -- 37
  · w2_k hp   -- 38
  · w2_k hp   -- 39
  · omega

/-- `d`'s own steps after the lock of an arrival. -/
theorem wrk_own_c (d : Fin n) (v : Nat) (hr : 61 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 69)
    (hv : atMore (s.cpu d).pc → v ≠ 1) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  pc_cases (s.cpu d).pc : 61 .. 70 with hp
  · omega
  · w2_k hp   -- 61
  · w2_k hp   -- 62
  · w2_k hp   -- 63
  · w2_k hp   -- 64
  · w2_k hp   -- 65
  · w2_k hp   -- 66
  · w2_k hp   -- 67
  · have hv1 := hv (Or.inr hp)   -- 68
    by_cases hv2 : v < 2
    · w2_k hp
    · w2_k hp
  · w2_k hp   -- 69
  · omega

theorem wbase_lock {c : Cpu} (h1 : 41 ≤ c.pc) (h2 : c.pc ≤ 60) : wbase n c = 6 := by
  unfold wbase
  simp only [show ¬ c.pc ≤ 21 from by omega, show ¬ c.pc = 22 from by omega,
    show ¬ c.pc ≤ 40 from by omega, h2, ↓reduceIte]

theorem siteB_one {p : Nat} : siteB p = 1 ↔ (41 ≤ p ∧ p ≤ 60) := by
  unfold siteB
  (repeat' split) <;> omega

/-- `d`'s own steps at the lock of an arrival: the take, the tenure,
the release. -/
theorem wrk_own_b {Q : Nat → List Nat} (hJ : JQ s Q) (d : Fin n) (v : Nat)
    (hr : 40 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 60) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  by_cases h40 : (s.cpu d).pc = 40
  · have hpc : ((step prog s d v).cpu d).pc = 41 := by
      step_simp h40 prog_eq with [progL]; simp [upd_apply, h40]
    have h1 := lockPart_41 (s := step prog s d v) hpc
    have h2 : wbase n ((step prog s d v).cpu d) = 6 := wbase_lock (by omega) (by omega)
    have h3 : wrk s (s.cpu d) = 28 + n * CORE := by
      have hl : lockPart s (s.cpu d) = 0 := lockPart_out (by simp [holding, h40])
      simp [wrk, wbase, h40, hl]
    refine lt_both ?_
    rw [h3]; unfold wrk; omega
  · have hh : holding (s.cpu d) := Or.inl ⟨by omega, hr.2⟩
    have hb := wbase_lock (n := n) (c := s.cpu d) (by omega) hr.2
    rcases lock_cases hJ d v with hS | hT | hV
    · have hl := lockPart_own hJ d v hS hh
      have hs := (hS.site hh).1
      rw [siteB_one.2 ⟨by omega, hr.2⟩] at hs
      have hb' := wbase_lock (n := n) (siteB_one.1 hs).1 (siteB_one.1 hs).2
      unfold wrk
      rw [hb, hb']
      exact ⟨by omega, fun ha => by have := hl.2 (aw_self_turn hh ha); omega⟩
    · exact absurd hh hT.nh
    · have h56 : (s.cpu d).pc = 60 := by have := hV.pcs; omega
      have hpc : ((step prog s d v).cpu d).pc = 61 := by
        step_simp h56 prog_eq with [progL]; simp [upd_apply, h56]
      have hl' : lockPart (step prog s d v) ((step prog s d v).cpu d) = 0 := lockPart_out hV.nh'
      have hpos := lockPart_pos (s := s) hh
      refine lt_both ?_
      unfold wrk
      rw [hb, hl']
      simp [wbase, hpc]
      omega

/-- No step of `d` outside `schedule` raises `wrk`, and a step it
takes while it waits on no other CPU lowers it; the discipline's
choice is what makes this so at 21 and 68. -/
theorem wrk_own {Q : Nat → List Nat} (hJ : JQ s Q) (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 69)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 70) :
    wrk (step prog s d v) ((step prog s d v).cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s d → wrk (step prog s d v) ((step prog s d v).cpu d) < wrk s (s.cpu d)) := by
  by_cases h1 : (s.cpu d).pc ≤ 39
  · exact wrk_own_a d v h1 hv hP'
  · by_cases h2 : (s.cpu d).pc ≤ 60
    · exact wrk_own_b hJ d v ⟨by omega, h2⟩
    · exact wrk_own_c d v ⟨by omega, hr⟩ hv

/-- No step of another CPU raises `wrk`, and a step of the CPU `d`
waits on lowers it. -/
theorem wrk_other {Q : Nat → List Nat} (hJ : JQ s Q) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (hr : (s.cpu d).pc ≤ 69) :
    wrk (step prog s k v) (s.cpu d) ≤ wrk s (s.cpu d) ∧
    (Aw d s k → wrk (step prog s k v) (s.cpu d) < wrk s (s.cpu d)) := by
  have h1 := lockPart_other_le hJ d k hkd v
  unfold wrk
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := lockPart_other_lt hJ d k hkd v c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c2; omega
    · exact absurd ha hkd

/-! ## The ranking -/

/-- `r` is `d`'s ranking for reaching its drain against a clock that
reads `cl` and forces the choice at `B`: in `schedule`, the pass's
ranking and the clock's whole run and the work to come; outside, what
the clock has left and a whole arrival, or, the clock run out, `wrk`.
The tick's clock is one such; the reschedule interrupt's
(scheduler/loop_ipi3.lean) another. -/
def EMeas (B : Nat) (d : Fin n) (cl : Nat) (s : Sys n) (r : Nat) : Prop :=
  (inSched (s.cpu d).pc → ∃ r0, Meas d s r0 ∧ r = r0 + (B + WORK n + 1)) ∧
  (¬ inSched (s.cpu d).pc →
    r = if cl < B then B - cl + (WORK n + 1) else wrk s (s.cpu d))

theorem emeas_pos (hn : n ≤ Scheduler.Loop.NCPU) (hR : Reach prog (init n) s) {B : Nat}
    {d : Fin n} {cl r : Nat} (hm : EMeas B d cl s r) : 0 < r := by
  by_cases hS : inSched (s.cpu d).pc
  · obtain ⟨r0, -, e⟩ := hm.1 hS
    omega
  · have e := hm.2 hS
    have hlt := pc_lt hn hR d
    have h65 : (s.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have := wrk_pos (s := s) h65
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
  obtain ⟨Q, L, hG⟩ := good_reach hn hR
  have hlt := pc_lt hn hR d
  have hP0 : (s.cpu d).pc ≠ 70 := hP
  have hP1 : ((step prog s k v).cpu d).pc ≠ 70 := hP'
  by_cases hS : inSched (s.cpu d).pc
  · -- in `schedule`: whole_live's ranking, until the return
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
      have h65' : ((step prog s k v).cpu k).pc ≤ 69 := by
        rcases (flow hG k v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
        · exact absurd h1 hS'
        · omega
      have hpos := (ranked hn k).pos hR hS hM
      have hw := wrk_le (s := step prog s k v) h65'
      refine ⟨_, ⟨fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      refine lt_both ?_
      split <;> omega
  · -- outside it: the clock, then `wrk`
    have h65 : (s.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have e := hm.2 hS
    have hclk := hclk hS
    by_cases hkd : k = d
    · subst hkd
      have h65' : ((step prog s k v).cpu k).pc ≤ 69 := by
        have := (flow hG k v hlt).1 h65; omega
      have hS' : ¬ inSched ((step prog s k v).cpu k).pc := by unfold inSched; omega
      have hw := wrk_le (s := step prog s k v) h65'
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
        exact wrk_own hG.jq k v h65 (fun ha => hv rfl ha (by omega)) hP1
    · have hc := step_cpu_other prog s k d v (Ne.symm hkd)
      have hS' : ¬ inSched ((step prog s k v).cpu d).pc := by rw [hc]; exact hS
      have hw := wrk_le (s := step prog s k v) (c := s.cpu d) h65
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
        exact wrk_other hG.jq d k hkd v h65

/-- Every reachable state has a ranking, within the bound. -/
theorem emeas_any (hn : n ≤ Scheduler.Loop.NCPU) (hR : Reach prog (init n) s) (B : Nat)
    (d : Fin n) (cl : Nat) :
    ∃ r, EMeas B d cl s r ∧ r ≤ SCHED_MAX n + B + WORK n + 1 ∧
      (¬ inSched (s.cpu d).pc → r ≤ B + WORK n + 1) := by
  by_cases hS : inSched (s.cpu d).pc
  · obtain ⟨Q, L, hG⟩ := good_reach hn hR
    have hle := mu_le hn hR d hS L hG.jw
    exact ⟨_, ⟨fun _ => ⟨_, ⟨L, hG.jw, local_reach hn hR d, rfl⟩, rfl⟩, fun h => absurd hS h⟩,
      by omega, fun h => absurd hS h⟩
  · have h65 : (s.cpu d).pc ≤ 69 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le (s := s) h65
    have hb : (if cl < B then B - cl + (WORK n + 1) else wrk s (s.cpu d)) ≤ B + WORK n + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h hS, fun _ => rfl⟩, by omega, fun _ => hb⟩

/-- The ranking is one, on the schedules the tick allows. -/
theorem enter_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n) (d : Fin n) :
    PRanked prog (tick TS) m0 (init n) (Out d) (Aw d) (fun m s r => EMeas TS d (m d) s r) where
  pos := fun hr _ hm => emeas_pos hn hr.reach hm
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
and one arrival. -/
theorem work_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {TS : Nat} {m0 m : Clock n}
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
  ((s.cpu 0).pc = 68 ∨ ((s.cpu 0).pc = 69 ∧ (s.cpu 0).l "more" = 1) ∨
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
def laxAt (p : Nat) : Bool := decide (p ≤ 31) || (decide (63 ≤ p) && decide (p ≤ 69))

set_option maxRecDepth 100000 in
theorem lax_prefix : ∀ j, j < 36 →
    laxAt ((runTrace prog (init 1) (laxTrace j)).cpu 0).pc = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lax_spin : Spin (runTrace prog (init 1) (laxTrace 35)) := by
  unfold Spin; decide +kernel

theorem lax_at (j : Nat) : laxAt ((runTrace prog (init 1) (laxTrace j)).cpu 0).pc = true := by
  by_cases hj : j < 36
  · exact lax_prefix j hj
  · have hs : ∀ i, Spin (runTrace prog (init 1) (laxTrace (35 + i))) := by
      intro i
      induction i with
      | zero => exact lax_spin
      | succ i ih =>
        rw [← Nat.add_assoc, laxTrace_succ, runTrace_append]
        exact spin_step ih
    have := hs (j - 35)
    rw [show 35 + (j - 35) = j from by omega] at this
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
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by have := h.1; unfold holding at this; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => by omega))]

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_bounded

/-- info: 'Scheduler.Whole3.work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms work_bounded

/-- info: 'Scheduler.Whole3.enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_fair

/-- info: 'Scheduler.Whole3.lax_runs_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lax_runs_on

end Scheduler.Whole3
