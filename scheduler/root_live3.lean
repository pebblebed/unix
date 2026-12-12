-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_irq3
import scheduler.whole3_thm

/-!
# scheduler/root_live3.lean

The third family's twin of scheduler/root_live2.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

the first root_live.lean over the second family's program
(scheduler/whole3.lean, the loop over the doubly linked run queue;
PLAN.md, "In flight"): its statements and proofs at this program's
pcs, in `Scheduler.Whole3`.
`LIVE_MAX` is the same expression, over this family's `SCHED_MAX` and
`WORK`.
What follows is that module's account, the pcs this program's.

The root liveness guarantee (scheduler/INVARIANTS.md, "Liveness"): a
run queue with a thread on it is not left so, its CPU claiming
nothing, for longer than a bound. Of the scheduler loop with its real
run queue and wake list (`prog`, scheduler/whole3.lean), on the
schedules the tick allows (scheduler/loop_irq3.lean).

The statement. `Busy q s`: one of queue `q`'s four heads is not 0. A
thread on a FIFO is RUNNABLE, or its enqueue is between its link and
its state store (scheduler/whole3_thm.lean, `queued_runnable`), and a
RUNNABLE worker is on a FIFO or popped by a pick about to claim it
(`runnable_queued`): so "a thread is runnable" is "a queue is busy",
up to those two windows. `Claimed d s`: CPU `d` is past its pick's
compare-and-swap with a thread in hand; the thread is then RUNNING
and `d`'s to switch to (`claimed_running`). The goal pending is
`Starved d q`: `q` is busy and `d` has claimed nothing, for `q` either
of `d`'s queues (`qOf d pin`: its pinned queue or its stealable one).

* `claim_bounded`: from any state, while the goal is pending the CPUs
  `d` waits on take at most `LIVE_MAX n TS = 2 * SCHED_MAX n + TS +
  WORK n + 1` steps. So within that many `d` has claimed a thread, or
  the queue is empty, every thread on it having been taken by another
  CPU's pick, each a claim.
* `claim_from_work`: from a state outside `schedule`, at most `TS +
  WORK n + 1 + SCHED_MAX n`: the slice, the stretch the tick finds the
  thread in, one pass. This is INVARIANTS.md's `TS + INTR_OFF_MAX +
  CORE_MAX + S` with the model's values. `claim_in_pass`: from a pass
  that has the queue's round ahead, `SCHED_MAX n`.
* `claim_fair`: under a scheduler that moves every CPU in every `F`
  steps, within `F * LIVE_MAX n TS` steps of all CPUs.
* `pick_best`: at its pop the pick holds the head of a FIFO of its
  queue with every better level of that queue empty
  (scheduler/runqueue2_thm.lean's `take_is_best`, over this
  program); that the head is the list's oldest thread is
  root_fair3.lean's, of this loop alone.

Why `2 * SCHED_MAX`. A CPU that has just claimed one thread, with
another still on the queue, finishes its pass (the switch, the
publication), runs the claimed thread for its slice, and claims again
in its next pass: the first `SCHED_MAX n` is the rest of the pass
under way. It is budgeted whole; a pass past its claim has at most
whole_live's `B168 n` left, and the tighter constant is owed.

What had to be added to the tick's discipline. An online count of at
least 1 (`sched TS`: the choice at pc 118). The pick makes `nc + 1`
rounds on an idle CPU and two on any other, the pinned queue first,
then the CPU's own; with `nc = 0`, which `choose "nc" 5` allows and
`smp_online()` never returns, an idle CPU makes one round and never
looks at its own stealable queue. scheduler/loop_irq3_sim.py's `--nc0`
is that schedule, and the guarantee fails on it.

How it is proved. Three invariants: `MeOK` and `PickOK`, the rounds'
locals (at least two rounds; the pinned queue's index in the first,
the CPU's own in the second); and `ScanOK`, that the levels a scan has
read as empty are empty for as long as it holds the queue's lock,
since a head is written only inside its queue's lock section
(`qhead_frame`, from the queue invariant's mutual exclusion). With
them a pass that has the queue's round ahead (`willClaim`) stays so,
step by step, until it claims (`will_step`): the round is not skipped,
and its scan cannot come back empty-handed from a busy queue. The
ranking is then whole_live's `mu` in such a pass, and elsewhere the
way round to the next one: loop_irq's ranking to the drain plus a
whole pass. scheduler/loop_irq3_sim.py checks the same ranking on
executions; it was tried there first.

What is not here. Which CPU: the guarantee is of the queue's own CPU,
and a thread another CPU steals sooner is the better for it. Which
thread: the best of the queue picked from, not a named one; a thread
of lower priority than others that keep arriving waits (starvation
among unequal priorities is by design). The switch itself: a claimed
thread is switched to within the rest of the pass, which
`schedule_bounded` covers. Read, not proved: the discipline
(scheduler/loop_irq3.lean), and that `smp_online()` is at least 1
(arch/x86_64/hal/smp.c counts the CPUs that have come up, the caller
among them).

## Of the loop before, with no limit (Linear PEB-726)

Since the pick is limited by level this module's theorems are of
scheduler/whole3.lean's loop under ONE MORE CLAUSE of the schedule's
discipline: the limit that loop chooses at its pick (pc 137, `choose
lw`) is the last level, 3 (scheduler/root_live3.lean, `sched`;
whole3_qv.lean's for the system with requeues). That clause is what
makes whole3 the old loop, whose pick scans every level; the
statements are word for word what they were. The kernel's loop is
scheduler/whole4.lean's, which computes the limit from its running
thread; its theorems are root_live4.lean's, whole4_prio.lean's and
the whole4_j family's, and nothing here is of it.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3
open Model

variable {n : Nat} {s : Sys n}

/-! ## The discipline -/

/-- The tick, and an online count of at least 1: `smp_online()` counts
the CPU that asks. And, since the pick is limited by level (Linear
PEB-726): THE LIMIT THIS PROGRAM CHOOSES IS THE LAST LEVEL. The pick
is scheduler/runqueue3.lean's, which scans the levels 0 to `lw`; the
kernel's loop (scheduler/whole4.lean) computes `lw` from the running
thread; this program, the loop before, has one instruction in the
place of that computation, a choice of `lw` (pc 137), so that no pc
of it moved. Under this clause the choice is 3 and the pick scans
every level, as it did when these theorems were made; without it
they are false (a limit of 0 leaves a thread at level 1 unclaimed).
The statements by the running thread's level are
scheduler/root_live4.lean's, of the loop the kernel runs. -/
def sched (TS : Nat) : Pace n (Clock n) where
  ok m s k v := (tick TS : Pace n (Clock n)).ok m s k v ∧
    ((s.cpu k).pc = 118 → 1 ≤ v ∧ v < 5) ∧ ((s.cpu k).pc = 137 → v = 3)
  next := (tick TS : Pace n (Clock n)).next

theorem sched_landmark_lw : prog[137]? = some (.choose "lw" (.lit 4)) := by
  rw [prog_eq]; rfl

theorem sched_landmark : prog[118]? = some (.choose "nc" (.lit 5)) := by
  rw [prog_eq]; rfl

/-- The discipline stops no CPU. -/
theorem sched_total (TS : Nat) (m : Clock n) (s : Sys n) (k : Fin n) :
    ∃ v m', (sched TS : Pace n (Clock n)).ok m s k v ∧
      (sched TS : Pace n (Clock n)).next m s k v m' := by
  by_cases hp : (s.cpu k).pc = 118
  · exact ⟨2, fun c => m c + 1, ⟨fun _ _ => by decide, fun _ => by decide, fun h => by omega⟩,
      fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩
  · by_cases hq : (s.cpu k).pc = 137
    · exact ⟨3, fun c => m c + 1, ⟨fun _ _ => by decide, fun h => absurd h hp, fun _ => rfl⟩,
        fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩
    · exact ⟨0, fun c => m c + 1,
        ⟨fun _ _ => by decide, fun h => absurd h hp, fun h => absurd h hq⟩,
        fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-! ## A CPU's index and its `me` -/

theorem execInstr_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.id = c.id := by
  cases ins <;> rfl

theorem step_id (s : Sys n) (k j : Fin n) (v : Nat) :
    ((step prog s k v).cpu j).id = (s.cpu j).id := by
  by_cases hjk : j = k
  · subst hjk
    unfold Model.step
    split
    · rfl
    · simp [upd_apply]
    · simp [upd_apply]
    · simp [upd_apply, execInstr_id]
  · rw [step_cpu_other prog s k j v hjk]

theorem id_reach (h : Reach prog (init n) s) (k : Fin n) : (s.cpu k).id = k.val := by
  induction h with
  | refl => rfl
  | next j v _ ih => rw [step_id]; exact ih

/-- `me` is the CPU's index from its assignment at the top of
`schedule` to the switch. -/
def MeOK (c : Cpu) : Prop := (18 ≤ c.pc ∧ c.pc ≤ 192) → c.l "me" = c.id

def chkMe (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if 18 ≤ p ∧ p ≤ 191 then ins.def? != some "me"
   else (ins.succs p).all (fun q => !(decide (18 ≤ q) && decide (q ≤ 192))))

def mePcs : List Nat := (List.range 249).filter (fun p => p != 17 && p != 28 && p != 192)

set_option maxRecDepth 100000 in
theorem tblMe : allAt chkMe mePcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverMe : ∀ p, p < 249 → p ∈ mePcs ∨ p = 17 ∨ p = 28 ∨ p = 192 := by decide +kernel

theorem me_step {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (h : MeOK (s.cpu k)) : MeOK ((step prog s k v).cpu k) := by
  intro hr
  rw [step_id]
  rcases coverMe _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblMe hm
    simp only [chkMe, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    by_cases hin : 18 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 191
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hd
      rw [step_keeps_local prog s k v hins hsw hd]
      exact h ⟨hin.1, by omega⟩
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ (step_pc_succs (v := v) hins hchk.1)
      omega
  · step_simp hp prog_eq with [progL]; simp [upd_apply]
  · have hl : ((step prog s k v).cpu k).l "me" = (s.cpu k).l "me" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    rw [hl]; exact h (by omega)
  · have := hG.land k v hp; omega

theorem me_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) :
    MeOK (s.cpu k) := by
  induction h with
  | refl => intro hr; simp [init] at hr
  | @next s j v hr ih =>
    by_cases hjk : k = j
    · subst hjk
      obtain ⟨Q, L, hG⟩ := good_reach hn hr
      exact me_step hG k v (pc_lt hn hr k) ih
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-! ## The pick loop's locals -/

/-- What the rounds of the pick keep in the locals: at least two
rounds, the pinned queue in the first and the CPU's own in the second. -/
structure PickOK (c : Cpu) : Prop where
  nc   : (119 ≤ c.pc ∧ c.pc ≤ 121) → 1 ≤ c.l "nc"
  lim  : (120 ≤ c.pc ∧ c.pc ≤ 167) → 2 ≤ c.l "lim"
  nx0  : (124 ≤ c.pc ∧ c.pc ≤ 126) → c.l "next" = 0
  q0   : (125 ≤ c.pc ∧ c.pc ≤ 161) → (c.pc ≤ 126 ∨ c.l "rnd" = 0) → c.l "q" = c.id + 8
  q1   : ((127 ≤ c.pc ∧ c.pc ≤ 161) ∨ c.pc = 164 ∨ c.pc = 167) → c.l "rnd" = 1 → c.l "q" = c.id
  rp   : (162 ≤ c.pc ∧ c.pc ≤ 167) → 1 ≤ c.l "rnd"
  r163 : c.pc = 163 → c.l "rnd" = 1
  r165 : (c.pc = 165 ∨ c.pc = 166) → c.l "rnd" ≠ 1

/-- Inside the pick's body the rounds' locals are not assigned; outside
the loop no step lands in it but its first. -/
def chkPick (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if 129 ≤ p ∧ p ≤ 160 then
     ins.def? != some "q" && ins.def? != some "rnd" && ins.def? != some "lim" &&
     (ins.succs p).all (fun q => decide (129 ≤ q) && decide (q ≤ 161))
   else (ins.succs p).all (fun q => !(decide (119 ≤ q) && decide (q ≤ 167))))

def pickPcs : List Nat :=
  (List.range 249).filter (fun p => (p < 118 || 128 < p) && (p < 161 || 167 < p) && p != 28 && p != 192)

set_option maxRecDepth 100000 in
theorem tblPick : allAt chkPick pickPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverPick : ∀ p, p < 249 →
    p ∈ pickPcs ∨ (118 ≤ p ∧ p ≤ 128) ∨ (161 ≤ p ∧ p ≤ 167) ∨ p = 28 ∨ p = 192 := by
  decide +kernel

theorem PickOK.out {c : Cpu} (h : ¬ (119 ≤ c.pc ∧ c.pc ≤ 167)) : PickOK c :=
  ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
   fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

set_option hygiene false in
/-- One step of the loop's own instructions. -/
macro "pk2_k " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             have hq := h
             cases hq
             constructor <;> intro hh <;> simp only [$hp:ident, upd_apply, MeOK] at * <;>
               simp_all <;> omega))

theorem pick_step {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (hme : MeOK (s.cpu k))
    (hv : (s.cpu k).pc = 118 → 1 ≤ v ∧ v < 5) (h : PickOK (s.cpu k)) :
    PickOK ((step prog s k v).cpu k) := by
  rcases coverPick _ hlt with hm | hr | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblPick hm
    simp only [chkPick, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    have hpc := step_pc_succs (v := v) hins hchk.1
    by_cases hin : 129 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 160
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hd
      have e1 := step_keeps_local prog s k v hins hsw d1
      have e2 := step_keeps_local prog s k v hins hsw d2
      have e3 := step_keeps_local prog s k v hins hsw d3
      have hr' := d4 _ hpc
      have hid := step_id s k k v
      exact ⟨fun _ => by omega, fun _ => by rw [e3]; exact h.lim (by omega), fun _ => by omega,
        fun _ hh => by rw [e1, hid]; exact h.q0 (by omega) (Or.inr (by rw [← e2]; omega)),
        fun _ hh => by rw [e1, hid]; exact h.q1 (Or.inl (by omega)) (by rw [← e2]; exact hh),
        fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ hpc
      exact PickOK.out (by omega)
  · pc_cases (s.cpu k).pc : 118 .. 129 with hp
    · omega
    · have hv' := hv hp   -- 118
      have hv2 := hv'.2
      pk2_k hp
    · pk2_k hp   -- 119
    · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 120
      · pk2_k hp
      · pk2_k hp
    · pk2_k hp   -- 121
    · pk2_k hp   -- 122
    · pk2_k hp   -- 123
    · have hm6 := hme (by omega)   -- 124
      pk2_k hp
    · pk2_k hp   -- 125
    · pk2_k hp   -- 126
    · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- 127
      · pk2_k hp
      · have : ((step prog s k v).cpu k).pc = 168 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
        exact PickOK.out (by omega)
    · by_cases hc : (s.cpu k).l "next" = 0   -- 128
      · pk2_k hp
      · pk2_k hp
    · omega
  · pc_cases (s.cpu k).pc : 161 .. 168 with hp
    · omega
    · pk2_k hp   -- 161
    · by_cases hc : (s.cpu k).l "rnd" = 1   -- 162
      · pk2_k hp
      · pk2_k hp
    · have hm6 := hme (by omega)   -- 163
      pk2_k hp
    · pk2_k hp   -- 164
    · pk2_k hp   -- 165
    · pk2_k hp   -- 166
    · pk2_k hp   -- 167
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact PickOK.out (by omega)
  · have := hG.land k v hp
    exact PickOK.out (by omega)

/-- The loop's locals, on every schedule the discipline allows. -/
theorem pick_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {m0 m : Clock n}
    (h : PReach prog (sched TS) m0 (init n) m s) (k : Fin n) : PickOK (s.cpu k) := by
  induction h with
  | refl => exact PickOK.out (by simp [init])
  | @next m m' s j v hr hok _ ih =>
    by_cases hjk : k = j
    · subst hjk
      obtain ⟨Q, L, hG⟩ := good_reach hn hr.reach
      exact pick_step hG k v (pc_lt hn hr.reach k) (me_reach hn hr.reach k) hok.2.1 ih
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-! ## The limit the discipline has this program choose -/

/-- Through the pick's scan the limit is the last level. -/
def Lw3 (c : Cpu) : Prop := (138 ≤ c.pc ∧ c.pc ≤ 155) → c.l "lw" = 3

/-- Inside the scan the limit is not assigned; outside it no step
lands in it but the choice's. -/
def chkLw (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if 138 ≤ p ∧ p ≤ 154 then ins.def? != some "lw"
   else (ins.succs p).all (fun q => !(decide (138 ≤ q) && decide (q ≤ 155))))

def lwPcs : List Nat := (List.range 249).filter (fun p => p != 137 && p != 28 && p != 192)

set_option maxRecDepth 100000 in
theorem tblLw : allAt chkLw lwPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverLw : ∀ p, p < 249 → p ∈ lwPcs ∨ p = 137 ∨ p = 28 ∨ p = 192 := by decide +kernel

theorem lw_step {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (hv : (s.cpu k).pc = 137 → v = 3) (h : Lw3 (s.cpu k)) :
    Lw3 ((step prog s k v).cpu k) := by
  rcases coverLw _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblLw hm
    simp only [chkLw, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    have hpc := step_pc_succs (v := v) hins hchk.1
    by_cases hin : 138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 154
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hd
      intro _
      rw [step_keeps_local prog s k v hins hsw hd]
      exact h (by omega)
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ hpc
      intro hh; omega
  · have hv3 := hv hp
    subst hv3
    step_simp hp prog_eq with [progL]
    intro _
    simp [upd_apply]
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    intro hh; omega
  · have := hG.land k v hp
    intro hh; omega

/-- The limit is the last level, on every schedule the discipline
allows. -/
theorem lw_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {m0 m : Clock n}
    (h : PReach prog (sched TS) m0 (init n) m s) (k : Fin n) : Lw3 (s.cpu k) := by
  induction h with
  | refl => intro hh; simp [init] at hh
  | @next m m' s j v hr hok _ ih =>
    by_cases hjk : k = j
    · subst hjk
      obtain ⟨Q, L, hG⟩ := good_reach hn hr.reach
      exact lw_step hG k v (pc_lt hn hr.reach k) hok.2.2 ih
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-! ## What the scan has found empty

The pick reads its queue's four heads under the queue's lock. `low`
is how many of the levels, from the best, it has read as empty; they
stay empty while it holds the lock, since whoever writes a head holds
its queue's lock. -/

/-- The levels read as empty, from level 0. -/
def low (c : Cpu) : Nat :=
  if c.pc = 139 ∨ c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143 then c.l "pp"
  else if c.pc = 145 then c.l "pp" + 1
  else if c.pc = 138 then
    (if c.l "pp" = 0 then 0 else if c.l "next" = 0 then c.l "pp" else c.l "lvl")
  else if c.pc = 146 then (if c.l "next" = 0 then c.l "pp" else c.l "lvl")
  else if c.pc = 147 then (if c.l "next" = 0 then min 4 (c.l "lw" + 1) else c.l "lvl")
  else if c.pc = 155 then (if c.l "next" = 0 then min 4 (c.l "lw" + 1) else 0)
  else if c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149 then c.l "lvl"
  else 0

structure ScanOK (g : Store) (c : Cpu) : Prop where
  emp : ∀ j, j < 4 → j < low c → g "qhead" (c.l "q" * 4 + j) = 0
  p0  : c.pc = 137 → c.l "pp" = 0

theorem low_out {c : Cpu} (h : ¬ (138 ≤ c.pc ∧ c.pc ≤ 155)) : low c = 0 := by
  unfold low
  simp only [show ¬ (c.pc = 139 ∨ c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143) from by omega,
    show ¬ c.pc = 145 from by omega, show ¬ c.pc = 138 from by omega,
    show ¬ c.pc = 146 from by omega,
    show ¬ c.pc = 147 from by omega, show ¬ c.pc = 155 from by omega,
    show ¬ (c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) from by omega, ↓reduceIte]

theorem ScanOK.out {g : Store} {c : Cpu} (h : ¬ (137 ≤ c.pc ∧ c.pc ≤ 155)) : ScanOK g c :=
  ⟨fun j _ hj => by rw [low_out (by omega)] at hj; omega, fun _ => by omega⟩

/-- A step that writes no head. -/
def chkQh (_p : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "qhead"
  | none => true

def qhPcs : List Nat :=
  (List.range 249).filter (fun p => p != 51 && p != 100 && p != 149 && p != 226)

set_option maxRecDepth 100000 in
theorem tblQh : allAt chkQh qhPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverQh : ∀ p, p < 249 → p ∈ qhPcs ∨ p = 51 ∨ p = 100 ∨ p = 149 ∨ p = 226 := by
  decide +kernel

/-- A head is written only by a CPU inside its queue's lock section. -/
theorem qhead_frame {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat) (i : Nat)
    (hi : ∀ i', crIdx (s.cpu k) i' → i ≠ i') :
    (step prog s k v).g "qhead" i = s.g "qhead" i := by
  by_cases hlt : (s.cpu k).pc < 249
  · have hq := hJ.cpu k
    rcases coverQh _ hlt with hm | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblQh hm
      refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
      simp only [chkQh, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ ((hq.fnd (by omega)).cr (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]

/-- Outside the scan no step lands in it. -/
def chkScan (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => !(decide (137 ≤ q) && decide (q ≤ 155)))

def scanPcs : List Nat :=
  (List.range 249).filter (fun p => (p < 136 || 155 < p) && p != 28 && p != 192)

set_option maxRecDepth 100000 in
theorem tblScan : allAt chkScan scanPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverScan : ∀ p, p < 249 → p ∈ scanPcs ∨ (136 ≤ p ∧ p ≤ 155) ∨ p = 28 ∨ p = 192 := by
  decide +kernel

set_option hygiene false in
/-- A step of the scan that keeps what it has read: `he` is the clause
before, at its pc. -/
macro "sc2_k " hp:ident : tactic =>
  `(tactic| (have he := h.emp
             simp [low, $hp:ident] at he
             step_simp $hp prog_eq with [progL]
             refine ⟨fun j hj4 hjl => ?_, ?_⟩
             · simp [low, $hp:ident, upd_apply, *] at hjl ⊢
               first
                 | exact he j hj4 hjl
                 | exact he j hj4 (by omega)
             · simp [upd_apply, $hp:ident]))

/-- The scan's own steps. -/
theorem scan_own {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (h : ScanOK s.g (s.cpu k)) :
    ScanOK (step prog s k v).g ((step prog s k v).cpu k) := by
  have hq := hG.jq.cpu k
  rcases coverScan _ hlt with hm | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblScan hm
    simp only [chkScan, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    exact ScanOK.out (by omega)
  · pc_cases (s.cpu k).pc : 136 .. 156 with hp
    · omega
    · step_simp hp prog_eq with [progL]   -- 136
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun _ => by simp [upd_apply]⟩
    · have h0 := h.p0 hp   -- 137
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h0] at hj, fun h1 => by simp [hp] at h1⟩
    · have hs := hq.scan (Or.inr (Or.inl hp))   -- 138
      have he := h.emp
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "pp" < 4
      · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
        · -- on: nothing found yet, or the scan's first test
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
            have hn0 : (s.cpu k).l "next" = 0 := by
              rcases hs with (h1 | h1) | h1
              · exact h1
              · have := h1.2.1; omega
              · exact absurd h1.2 hpp
            have := he j hj4; simp [hpp, hn0] at this; exact this hjl
          · simp [upd_apply, hp, hc, hw]
        · -- out at the limit: the levels read are those up to it
          have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            have := he j hj4
            by_cases hn0 : (s.cpu k).l "next" = 0
            · simp [hpp, hn0] at this hjl; exact this (by omega)
            · simp [hpp, hn0] at this hjl; exact this hjl
          · simp [upd_apply, hp, hc, hw]
      · have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
        step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4
          by_cases hn0 : (s.cpu k).l "next" = 0
          · simp [hpp, hn0] at this hjl; exact this (by omega)
          · simp [hpp, hn0] at this hjl; exact this hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 139
    · sc2_k hp   -- 140
    · have h1 := hq.piEq (Or.inr (Or.inl hp))   -- 141
      have h2 := hq.hdEq (Or.inl hp)
      have he := h.emp
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "next" = 0
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          by_cases hj : j < (s.cpu k).l "pp"
          · exact he j hj4 hj
          · have e : j = (s.cpu k).l "pp" := by omega
            rw [e, ← h1, h2, hc]
        · simp [upd_apply, hp, hc]
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          exact he j hj4 hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 142
    · have h1 := hq.lv hp   -- 143
      sc2_k hp
    · have h1 := hq.nz (Or.inr (Or.inr (Or.inl hp)))   -- 144
      sc2_k hp
    · have h1 := hq.z hp   -- 145
      sc2_k hp
    · have he := h.emp   -- 146
      simp [low, hp] at he
      step_simp hp prog_eq with [progL]
      refine ⟨fun j hj4 hjl => ?_, ?_⟩
      · simp [low, hp, upd_apply] at hjl ⊢
        refine he j hj4 ?_
        by_cases h0 : (s.cpu k).l "pp" = 0 <;> simp [h0] at hjl <;> exact hjl
      · simp [upd_apply, hp]
    · have he := h.emp   -- 147
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "next" = 0
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4; simp [hc] at this; exact this (by omega)
        · simp [upd_apply, hp, hc]
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4; simp [hc] at this; exact this hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 148
    · step_simp hp prog_eq with [progL]   -- 149
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "nx" = 0   -- 150
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 151
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 152
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 153
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · have h1 := hq.nz (by omega)   -- 154
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h1] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "next" = 0   -- 155
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ScanOK.out (by omega)
  · have := hG.land k v hp
    exact ScanOK.out (by omega)

/-- Another CPU's step: it is not in this queue's lock section, so it
writes none of this queue's heads. -/
theorem scan_other {Q : Nat → List Nat} (hJ : JQ s Q) (c k : Fin n) (hck : c ≠ k) (v : Nat)
    (h : ScanOK s.g (s.cpu c)) : ScanOK (step prog s k v).g (s.cpu c) := by
  refine ⟨fun j hj4 hjl => ?_, h.p0⟩
  have hpc : 138 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 155 := by
    apply Classical.byContradiction
    intro hn
    rw [low_out hn] at hjl
    omega
  have hcr : crIdx (s.cpu c) ((s.cpu c).l "q" * 4 + j) := by
    refine ⟨by unfold inCrit; omega, j, hj4, ?_⟩
    have e : lq (s.cpu c) = (s.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
    rw [e]
  rw [qhead_frame hJ k v _ (fun i' hk => hJ.cr_ne hck hcr hk)]
  exact h.emp j hj4 hjl

/-- **What the scan has read as empty is empty**, in every reachable
state, for as long as it holds the queue's lock. -/
theorem scan_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (c : Fin n) :
    ScanOK s.g (s.cpu c) := by
  induction h with
  | refl => exact ScanOK.out (by simp [init])
  | @next s j v hr ih =>
    obtain ⟨Q, L, hG⟩ := good_reach hn hr
    by_cases hjc : c = j
    · subst hjc
      exact scan_own hG c v (pc_lt hn hr c) ih
    · rw [step_cpu_other prog s j c v hjc]
      exact scan_other hG.jq c j hjc v ih

/-! ## The goal, and the pass that reaches it -/

/-- Run queue `q` has a thread on it: one of its four heads is not 0. -/
def Busy (q : Nat) (s : Sys n) : Prop := ∃ j, j < 4 ∧ s.g "qhead" (q * 4 + j) ≠ 0

/-- `d` has just claimed a thread: past the pick's compare-and-swap
with a thread in hand. -/
def Claimed (d : Fin n) (s : Sys n) : Prop := (s.cpu d).pc = 157 ∧ (s.cpu d).l "next" ≠ 0

/-- The goal pending: the queue has a thread and `d` has claimed none. -/
def Starved (d : Fin n) (q : Nat) (s : Sys n) : Prop := Busy q s ∧ ¬ Claimed d s

/-- A CPU's two run queues: its pinned one and its stealable one. -/
def qOf (d : Fin n) (pin : Bool) : Nat := if pin then d.val + 8 else d.val

/-- In a pass, with the pick's round at the queue still to come or
under way: the drain; then the first round, the pinned queue's; and
for the stealable queue the second, if the first took nothing. -/
def willClaim (pin : Bool) (c : Cpu) : Prop :=
  (70 ≤ c.pc ∧ c.pc ≤ 126) ∨
  (127 ≤ c.pc ∧ c.pc ≤ 167 ∧ ((129 ≤ c.pc ∧ c.pc ≤ 156) ∨ c.l "next" = 0) ∧
    ((pin = true ∧ c.l "rnd" = 0 ∧ c.pc ≤ 156) ∨
     (pin = false ∧ (c.l "rnd" = 0 ∨ (c.l "rnd" = 1 ∧ (c.pc ≤ 156 ∨ 162 ≤ c.pc))))))

theorem willClaim.sched {pin : Bool} {c : Cpu} (h : willClaim pin c) : inSched c.pc := by
  unfold willClaim at h; unfold inSched; omega

/-- From the drain's exchange to the pick's last scan step, a step
stays in that stretch and leaves the round's count alone. -/
def chkWill (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if p ≤ 125 then (ins.succs p).all (fun q => decide (70 ≤ q) && decide (q ≤ 126))
   else ins.def? != some "rnd" &&
     (ins.succs p).all (fun q => decide (129 ≤ q) && decide (q ≤ 156)))

def willPcs : List Nat :=
  (List.range 249).filter (fun p => (70 ≤ p && p ≤ 125) || (129 ≤ p && p ≤ 154))

set_option maxRecDepth 100000 in
theorem tblWill : allAt chkWill willPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverWill : ∀ p, p < 168 → 70 ≤ p →
    p ∈ willPcs ∨ (126 ≤ p ∧ p ≤ 128) ∨ (155 ≤ p ∧ p ≤ 167) := by
  decide +kernel

set_option hygiene false in
/-- One step of the rounds' own instructions, the locals' facts in
context. -/
macro "wl2_k " hp:ident : tactic =>
  `(tactic| (refine Or.inr ?_
             step_simp $hp prog_eq with [progL]
             cases pin <;> simp [willClaim, $hp:ident, upd_apply] at hA ⊢ <;> simp_all <;> omega))

/-- **A pass that has the queue's round ahead claims.** While the queue
has a thread, a step of `d` from such a state leads to another, or to
the claim: the round is not skipped (two rounds at least), and its
scan, under the queue's lock, does not come back empty-handed. -/
theorem will_step {Q : Nat → List Nat} (hJ : JQ s Q) (d : Fin n) (v : Nat) (pin : Bool)
    (hid : (s.cpu d).id = d.val) (hpk : PickOK (s.cpu d)) (hsc : ScanOK s.g (s.cpu d))
    (hlw : Lw3 (s.cpu d))
    (hB : Busy (qOf d pin) s) (hA : willClaim pin (s.cpu d)) :
    ((s.cpu d).pc = 156 ∧ Claimed d (step prog s d v)) ∨
      willClaim pin ((step prog s d v).cpu d) := by
  have hq := hJ.cpu d
  have hr : 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 167 := by unfold willClaim at hA; omega
  rcases coverWill _ (by omega) hr.1 with hm | hw | hw
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblWill hm
    simp only [chkWill, Bool.and_eq_true] at hchk
    have hpc := step_pc_succs (v := v) hins hchk.1
    refine Or.inr ?_
    by_cases h113 : (s.cpu d).pc ≤ 125
    · have hd := hchk.2
      simp only [h113, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact Or.inl (hd _ hpc)
    · have hd := hchk.2
      simp only [h113, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hd
      have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
        have := hchk.1; rw [e] at this; simp [Instr.plain] at this
      have e := step_keeps_local prog s d v hins hsw hd.1
      have hp' := hd.2 _ hpc
      have hin : 129 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 154 := by
        have := List.mem_filter.1 hm
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        omega
      unfold willClaim at hA ⊢
      rw [e]
      refine Or.inr ⟨by omega, by omega, Or.inl hp', ?_⟩
      rcases hA with hA | ⟨-, -, -, hA⟩
      · omega
      · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2, hp'.2⟩
        · refine Or.inr ⟨h1, ?_⟩
          rcases h2 with h2 | ⟨h2, -⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h2, Or.inl hp'.2⟩
  · pc_cases (s.cpu d).pc : 126 .. 129 with hp
    · omega
    · have h0 := hpk.nx0 (by omega)   -- 126
      wl2_k hp
    · have hl := hpk.lim (by omega)   -- 127
      have hlt : (s.cpu d).l "rnd" < (s.cpu d).l "lim" := by
        unfold willClaim at hA; omega
      wl2_k hp
    · have h0 : (s.cpu d).l "next" = 0 := by   -- 128
        unfold willClaim at hA; omega
      wl2_k hp
    · omega
  · pc_cases (s.cpu d).pc : 155 .. 168 with hp
    · omega
    · by_cases hc : (s.cpu d).l "next" = 0   -- 155
      · -- the scan found nothing: then this was not the queue's round
        have hl := hlw (by omega)
        have hlow : low (s.cpu d) = 4 := by simp [low, hp, hc, hl]
        have hnq : (s.cpu d).l "q" ≠ qOf d pin := fun e => by
          obtain ⟨j, hj, hne⟩ := hB
          rw [← e] at hne
          exact hne (hsc.emp j hj (by rw [hlow]; exact hj))
        have hq0 := hpk.q0 (by omega)
        have hq1 := hpk.q1 (Or.inl (by omega))
        have hpin : pin = false ∧ (s.cpu d).l "rnd" = 0 := by
          unfold willClaim at hA
          unfold qOf at hnq
          cases pin
          · simp at hnq
            refine ⟨rfl, ?_⟩
            rcases hA with hA | ⟨-, -, -, hA⟩
            · omega
            · simp at hA
              rcases hA with h0 | ⟨h1, -⟩
              · exact h0
              · exact absurd (by rw [hq1 h1, hid]) hnq
          · simp at hnq
            rcases hA with hA | ⟨-, -, -, hA⟩
            · omega
            · simp at hA
              exact absurd (by rw [hq0 (Or.inr hA.1), hid]) hnq
        obtain ⟨hp1, hr0⟩ := hpin
        subst hp1
        refine Or.inr ?_
        step_simp hp prog_eq with [progL]
        simp [willClaim, hp, upd_apply, hc, hr0]
      · wl2_k hp
    · have hnz := hq.nz (by omega)   -- 156
      refine Or.inl ⟨hp, ?_⟩
      unfold Claimed
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hp, hnz]
    · wl2_k hp   -- 157
    · wl2_k hp   -- 158
    · wl2_k hp   -- 159
    · wl2_k hp   -- 160
    · wl2_k hp   -- 161
    · have hrp := hpk.rp (by omega)   -- 162
      have h1 : (s.cpu d).l "rnd" = 1 := by unfold willClaim at hA; omega
      wl2_k hp
    · wl2_k hp   -- 163
    · wl2_k hp   -- 164
    · have hrp := hpk.rp (by omega)   -- 165
      have h1 := hpk.r165 (Or.inl hp)
      exfalso; unfold willClaim at hA; omega
    · have hrp := hpk.rp (by omega)   -- 166
      have h1 := hpk.r165 (Or.inr hp)
      exfalso; unfold willClaim at hA; omega
    · wl2_k hp   -- 167
    · omega

/-! ## What a claim is -/

open Threads (RUNNING) in
/-- **A claimed thread is RUNNING.** Past the pick's compare-and-swap
with a thread in hand, that thread's state is RUNNING: the claim did
not fail, and the CPU owns the thread until it has switched to it. -/
theorem claimed_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hc : Claimed d s) : s.g "state" ((s.cpu d).l "next") = RUNNING := by
  obtain ⟨hp, hnz⟩ := hc
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hns : ¬ inScan (s.cpu d).pc := by unfold inScan; omega
  have hr := (phi_roles _ (by omega)).2.2.2.1 (Or.inr ⟨by omega, by omega⟩ :
    (124 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 137) ∨ (157 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 192))
  have hnext : (a.cpu d).l "next" = (s.cpu d).l "next" := he.locOut d hns (by decide)
  have hpa : 41 ≤ (a.cpu d).pc ∧ (a.cpu d).pc ≤ 90 := by rw [he.pc d]; exact hr
  rcases (hI.cpu d).nextKind hpa with h0 | h1 | hw
  · exact absurd (hnext ▸ h0) hnz
  · have := (hI.cpu d).idleRun (by omega)
    rw [← hnext, h1]
    exact state_of_abs hS this (by decide)
  · have := hI.ownS d _ hw (Or.inr (Or.inl (Or.inr ⟨rfl, hpa⟩)))
    rw [← hnext]
    exact state_of_abs hS this (by decide)

/-- **The pick takes the best list's head.** At its pop the pick
holds the head of the best level's list that is not empty, the lists
read under the queue's lock at the pop. Of this loop alone (no
requeue) the head is also the list's oldest thread; that is the
lists' first-in-first-out (scheduler/root_fair3.lean), not this
theorem. -/
theorem pick_best (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : (s.cpu d).pc = 149) :
    (s.cpu d).l "next" ≠ 0 ∧ (s.cpu d).l "lvl" < 4 ∧
    s.g "qhead" ((s.cpu d).l "q" * 4 + (s.cpu d).l "lvl") = (s.cpu d).l "next" ∧
    ∀ j, j < (s.cpu d).l "lvl" → s.g "qhead" ((s.cpu d).l "q" * 4 + j) = 0 := by
  obtain ⟨Q, L, hG⟩ := good_reach hn h
  have hf := (hG.jq.cpu d).fnd (Or.inr (Or.inr hp))
  have hs := (scan_reach hn h d).emp
  simp [low, hp] at hs
  exact ⟨hf.1, hf.2.2.1, by rw [← hf.2.2.2.1]; exact hf.2.2.2.2,
    fun j hj => hs j (by have := hf.2.2.1; omega) hj⟩

/-! ## The ranking -/

/-- The bound: a pass that came too soon, the slice and the work the
tick finds, and the pass that claims. -/
def LIVE_MAX (n TS : Nat) : Nat := 2 * SCHED_MAX n + TS + WORK n + 1

/-- `r` is `d`'s ranking for claiming from its queue: the pass's own
where the queue's round is ahead; elsewhere in `schedule` that, the
way back to the drain and a whole pass; outside, the way to the drain
and a whole pass. -/
def LMeas (TS : Nat) (d : Fin n) (pin : Bool) (m : Clock n) (s : Sys n) (r : Nat) : Prop :=
  (willClaim pin (s.cpu d) → Meas d s r) ∧
  (inSched (s.cpu d).pc → ¬ willClaim pin (s.cpu d) →
    ∃ r0, Meas d s r0 ∧ r = r0 + (TS + WORK n + 1) + SCHED_MAX n) ∧
  (¬ inSched (s.cpu d).pc →
    r = (if m d < TS then TS - m d + (WORK n + 1) else wrk s (s.cpu d)) + SCHED_MAX n)

theorem lmeas_pos (hn : n ≤ Scheduler.Loop.NCPU) (hR : Reach prog (init n) s) {TS : Nat}
    {d : Fin n} {pin : Bool} {m : Clock n} {r : Nat} (hm : LMeas TS d pin m s r) : 0 < r := by
  by_cases hS : inSched (s.cpu d).pc
  · by_cases hA : willClaim pin (s.cpu d)
    · exact (ranked hn d).pos hR hS (hm.1 hA)
    · obtain ⟨r0, -, e⟩ := hm.2.1 hS hA
      have := (SCHED_MAX n).zero_le
      omega
  · have e := hm.2.2 hS
    have hlt := pc_lt hn hR d
    have h65 : (s.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have := wrk_pos (s := s) h65
    rw [e]; split <;> omega

/-- One step and the ranking, the queue busy: no allowed step raises
it and a step of the CPU waited on lowers it, but for the claim
itself, the step of `d`'s compare-and-swap in a pass that had the
queue's round ahead. -/
theorem lmeas_step (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {m0 m m' : Clock n} {d : Fin n}
    {pin : Bool} {r : Nat} (hr : PReach prog (sched TS) m0 (init n) m s) (k : Fin n) (v : Nat)
    (hok : (sched TS : Pace n (Clock n)).ok m s k v)
    (hnx : (sched TS : Pace n (Clock n)).next m s k v m')
    (hB : Busy (qOf d pin) s) (hm : LMeas TS d pin m s r) :
    (k = d ∧ (s.cpu d).pc = 156 ∧ willClaim pin (s.cpu d) ∧ Claimed d (step prog s k v)) ∨
    ∃ r', LMeas TS d pin m' (step prog s k v) r' ∧ r' ≤ r ∧ (Aw d s k → r' < r) := by
  have hR := hr.reach
  obtain ⟨Q, L, hG⟩ := good_reach hn hR
  have hlt := pc_lt hn hR d
  have hR' : Reach prog (init n) (step prog s k v) := hR.next k v
  by_cases hS : inSched (s.cpu d).pc
  · -- in `schedule`
    have hstep : ∀ r0, Meas d s r0 → inSched ((step prog s k v).cpu d).pc →
        ∃ r1, Meas d (step prog s k v) r1 ∧ r1 ≤ r0 ∧ (Aw d s k → r1 < r0) :=
      fun r0 hM hS' => (ranked hn d).step k v hR hS hM hS'
    by_cases hA : willClaim pin (s.cpu d)
    · -- the queue's round is ahead: it stays so until the claim
      have hM := hm.1 hA
      have hA' : (k = d ∧ (s.cpu d).pc = 156 ∧ Claimed d (step prog s k v)) ∨
          willClaim pin ((step prog s k v).cpu d) := by
        by_cases hkd : k = d
        · subst hkd
          rcases will_step hG.jq k v pin (id_reach hR k)
              (pick_reach hn hr k) (scan_reach hn hR k) (lw_reach hn hr k) hB hA with
              ⟨h144, hc⟩ | hw
          · exact Or.inl ⟨rfl, h144, hc⟩
          · exact Or.inr hw
        · rw [step_cpu_other prog s k d v (Ne.symm hkd)]; exact Or.inr hA
      rcases hA' with ⟨hkd, h144, hc⟩ | hA'
      · exact Or.inl ⟨hkd, h144, hA, hc⟩
      · obtain ⟨r1, hM1, hle, hlt1⟩ := hstep r hM hA'.sched
        exact Or.inr ⟨r1, ⟨fun _ => hM1, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩,
          hle, hlt1⟩
    · refine Or.inr ?_
      obtain ⟨r0, hM, e⟩ := hm.2.1 hS hA
      by_cases hS' : inSched ((step prog s k v).cpu d).pc
      · obtain ⟨r1, hM1, hle, hlt1⟩ := hstep r0 hM hS'
        by_cases hA' : willClaim pin ((step prog s k v).cpu d)
        · exact ⟨r1, ⟨fun _ => hM1, fun _ h => absurd hA' h, fun h => absurd hS' h⟩, by omega,
            fun ha => by have := hlt1 ha; omega⟩
        · exact ⟨r1 + (TS + WORK n + 1) + SCHED_MAX n,
            ⟨fun h => absurd h hA', fun _ _ => ⟨r1, hM1, rfl⟩, fun h => absurd hS' h⟩, by omega,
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
        refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both ?_
        split <;> omega
  · -- outside it
    refine Or.inr ?_
    have h65 : (s.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have e := hm.2.2 hS
    have hclk : m d ≤ m' d ∧ (Aw d s k → m d < m' d) := by
      rcases hnx d with ⟨hdk, hrs⟩ | h
      · rw [← hdk] at hrs; unfold atReset at hrs; omega
      · exact h
    by_cases hkd : k = d
    · subst hkd
      have hpc' := (flow hG k v hlt).1 h65
      have hwp := wrk_pos (s := s) h65
      by_cases h66 : ((step prog s k v).cpu k).pc = 70
      · -- the drain's exchange: the pass that claims begins
        have hA' : willClaim pin ((step prog s k v).cpu k) := Or.inl (by omega)
        have hM := meas_entry hn k hR' h66
        refine ⟨_, ⟨fun _ => hM, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩, ?_⟩
        refine lt_both ?_
        rw [e]; split <;> omega
      · have h65' : ((step prog s k v).cpu k).pc ≤ 69 := by omega
        have hS' : ¬ inSched ((step prog s k v).cpu k).pc := by unfold inSched; omega
        have hw := wrk_le (s := step prog s k v) h65'
        refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        rw [e]
        by_cases hm1 : m k < TS
        · simp only [hm1, ↓reduceIte]
          by_cases hm2 : m' k < TS
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun _ => by omega⟩
        · have hm2 : ¬ m' k < TS := by omega
          simp only [hm1, hm2, ↓reduceIte]
          have := wrk_own hG.jq k v h65 (fun ha => hok.1 ha (by omega)) h66
          exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩
    · have hc := step_cpu_other prog s k d v (Ne.symm hkd)
      have hS' : ¬ inSched ((step prog s k v).cpu d).pc := by rw [hc]; exact hS
      have hw := wrk_le (s := step prog s k v) (c := s.cpu d) h65
      refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      rw [e, hc]
      by_cases hm1 : m d < TS
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : m' d < TS
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega⟩
      · have hm2 : ¬ m' d < TS := by omega
        simp only [hm1, hm2, ↓reduceIte]
        have := wrk_other hG.jq d k hkd v h65
        exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩

theorem live_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n) (d : Fin n)
    (pin : Bool) :
    PRanked prog (sched TS) m0 (init n) (Starved d (qOf d pin)) (Aw d) (LMeas TS d pin) where
  pos := fun hr _ hm => lmeas_pos hn hr.reach hm
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    rcases lmeas_step hn hr k v hok hnx hP.1 hm with ⟨-, -, -, hc⟩ | h
    · exact absurd hc hP'.2
    · exact h

/-- Every state a paced run reaches has a ranking, within the bound;
within a pass's own where the queue's round is ahead. -/
theorem lmeas_reach (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s) :
    ∃ r, LMeas TS d pin m s r ∧ r ≤ LIVE_MAX n TS ∧
      (willClaim pin (s.cpu d) → r ≤ SCHED_MAX n) ∧
      (¬ inSched (s.cpu d).pc → r ≤ TS + WORK n + 1 + SCHED_MAX n) := by
  have hR := hr.reach
  by_cases hS : inSched (s.cpu d).pc
  · obtain ⟨Q, L, hG⟩ := good_reach hn hR
    have hle := mu_le hn hR d hS L hG.jw
    have hM : Meas d s (mu s d (L.LD d).length) := ⟨L, hG.jw, local_reach hn hR d, rfl⟩
    by_cases hA : willClaim pin (s.cpu d)
    · exact ⟨_, ⟨fun _ => hM, fun _ h => absurd hA h, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun _ => hle, fun h => absurd hS h⟩
    · exact ⟨_, ⟨fun h => absurd h hA, fun _ _ => ⟨_, hM, rfl⟩, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun h => absurd h hA, fun h => absurd hS h⟩
  · have h65 : (s.cpu d).pc ≤ 69 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le (s := s) h65
    have hb : (if m d < TS then TS - m d + (WORK n + 1) else wrk s (s.cpu d)) ≤ TS + WORK n + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h.sched hS, fun h => absurd h hS, fun _ => rfl⟩,
      by unfold LIVE_MAX; omega, fun h => absurd h.sched hS, fun _ => by omega⟩

/-- A run this discipline allows is one the tick's allows, so
scheduler/loop_irq3.lean's theorems hold of it. -/
theorem sched_reach {TS : Nat} {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s) :
    PReach prog (tick TS) m0 (init n) m s := by
  induction hr with
  | refl => exact .refl
  | next k v _ hok hnx ih => exact ih.next k v hok.1 hnx

/-! ## The theorems -/

/-- **The root guarantee.** On every schedule the tick allows, with
an online count of at least 1: while one of CPU `d`'s run queues has
a thread on it and `d` has claimed none, the CPUs `d` waits on take
at most `LIVE_MAX n TS = 2 * SCHED_MAX n + TS + WORK n + 1` steps
between them. So within that many, `d` has claimed a thread, which is
then RUNNING and its to switch to (`claimed_running`), the head of
the best level of the queue it took it from (`pick_best`); or the
queue is empty, every thread that was on it taken by another CPU's
pick. -/
theorem claim_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s) {σ : Trace n} {c : Nat}
    (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Starved d (qOf d pin)) (Aw d) s σ c) : c ≤ LIVE_MAX n TS := by
  obtain ⟨r, hm, hle, -⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS m0 d pin).bound hr hm hd ha) hle

/-- **From a thread's own work**: the slice, the work the tick finds,
and one pass. This is the bound of scheduler/INVARIANTS.md's
"Liveness": `TS`, then `WORK n` for INTR_OFF_MAX and CORE_MAX, then
`SCHED_MAX n` for S. -/
theorem claim_from_work (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    (hS : ¬ inSched (s.cpu d).pc) {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Starved d (qOf d pin)) (Aw d) s σ c) :
    c ≤ TS + WORK n + 1 + SCHED_MAX n := by
  obtain ⟨r, hm, -, -, hle⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS m0 d pin).bound hr hm hd ha) (hle hS)

/-- **From a pass with the queue's round ahead**: the pass. -/
theorem claim_in_pass (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    (hA : willClaim pin (s.cpu d)) {σ : Trace n} {c : Nat} (hd : Paced prog (sched TS) m s σ)
    (ha : Awaited prog (Starved d (qOf d pin)) (Aw d) s σ c) : c ≤ SCHED_MAX n := by
  obtain ⟨r, hm, -, hle, -⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS m0 d pin).bound hr hm hd ha) (hle hA)

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps of such a schedule, then within `F * LIVE_MAX n TS` steps `d`
has claimed a thread or its queue is empty. -/
theorem claim_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS F : Nat}
    {m0 m : Clock n} (hr : PReach prog (sched TS) m0 (init n) m s)
    (hP : Starved d (qOf d pin) s) {σ : Trace n} (hd : Paced prog (sched TS) m s σ)
    (hF : Fair F σ) (hlen : F * LIVE_MAX n TS ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ Starved d (qOf d pin) (runTrace prog s τ) := by
  obtain ⟨r, hm, hle, -⟩ := lmeas_reach hn d pin hr
  exact (live_ranked hn TS m0 d pin).fair_exit (waits_of hn d _) r m s σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_bounded

/-- info: 'Scheduler.Whole3.claim_from_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_from_work

/-- info: 'Scheduler.Whole3.claim_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_fair

/-- info: 'Scheduler.Whole3.claimed_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claimed_running

/-- info: 'Scheduler.Whole3.pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_best

end Scheduler.Whole3
