-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Join
import concurrency.adaptive_lending
import scheduler.whole4_prio

/-!
# concurrency/adaptive_lending_join.lean

The lending lock's `lent` bound joined to the scheduler's
priority-filtered bound (Linear PEB-1138): one statement of "while
someone sleeps on a lock, its holder is not kept off a CPU by threads
of lower priority than the sleeper", where there were two theorems
and a paragraph.

## What was apart

`LendingOwes.lent` (concurrency/adaptive_contract.lean, proved of
the lending bodies by adaptive_lending.lean's `lending_lent`) counts
steps of the LOCK'S program. In that program a thread is a CPU, and
a holder that is off its CPU is a CPU standing at one instruction
(pc 382, its thread RUNNABLE) whose next step, taken by itself, puts
it back. So `lent` bounds the lending protocol's work
(`LEND_BOOST_MAX n` awaited steps, until the loan covers every
queued sleeper: `LendBoosted`) and then awaits the holder for ONE
step of its own. `R` and `T` are ignored: `lent` alone is the
lock-side half. How long the holder's thread stands on a run queue
is `Scheduler.Whole4.prio_bounded` (scheduler/whole4_prio.lean), of
the scheduler's program, in which there is no lock.

## What is joined, and how

`lendJoin` is the pair (model/Join.lean): the lock's side is
`lendingLock n` (its program, `HolderOff`, `AwD`), the scheduler's
is `Whole4.prog` under `schedPrio T d pin lvl` with the goal "thread
`τ` is on the FIFO `(qOf d pin, lvl)`" (`PrioQueued`) and the CPUs
`d` waits on (`Whole4.Aw d`).

* THE STEP GIVEN UP is the holder's return (`lendRet l`): the step
  of the CPU that owns `l`, while `l`'s holder is off its CPU. In a
  joint run it is never taken alone. It is taken only together with
  the scheduler step that takes `τ` off its FIFO, which
  `Whole4.leaves_by_pop` says is a pick's pop of `τ`, about to claim
  it RUNNING. That is the abstraction of pc 382's step: "the holder
  regains its CPU" IS "the scheduler pops the holder's thread".
  `lending_ret_ends`: the step ends the holder's stretch off its
  CPU, so the joined step is the last of the wait.
* THE TICK ENTERS on the scheduler's side and nowhere else: its
  steps are paced by `schedPrio T d pin lvl`, the tick `T` and a
  budget `A` of arrivals at better levels, as in `prio_bounded`.
* `R` is used: when `τ` is first found on its FIFO (at the start, or
  by an enqueue during the run), at most `R` threads are ahead of it
  at that level or better (`Whole4.Entered`, over `Whole4.ahead`).

`lending_joined`: along any joint run, the lending protocol's
awaited steps and the awaited steps of the CPUs `d` waits on while
the lock's side waits for the holder are together at most

    lendJoinD n p R T A = lendD n R T + PRIO_MAX p T R A
                        = LEND_BOOST_MAX n + 1
                          + (R + A + 2) * (LIVE_MAX p T + 1).

At n = p = 4 nothing here is a number: every term is the two
families' symbolic bound.

## What is assumed, all of it

(H1) The joining itself: the holder's return and the pop of `τ` are
     one step. It is the trusted switch's line (ctx_switch: the code
     that resumes is the thread whose context was loaded;
     scheduler/INVARIANTS.md) said as a rule of the joint run. It is
     not derived from either program, and cannot be: neither
     contains the other.
(H2) For "someone is awaited" (`lending_joined_someone`), and NOT
     for the bound: when the lock's side waits for the holder, `τ`
     is on the FIFO `(qOf d pin, lvl)`. In the kernel that is
     "Queued at the level lent" (scheduler/runqueue3_thm.lean,
     `requeue_moves`), a theorem of sched_requeue_lent's own
     program, which `Whole4.prog` does not contain. The requeue's
     own section (`requeue_section_bounded`) is not in the joined
     bound.
(H3) The level: `lvl` is at least as good as the holder's effective
     priority. Given it, `LendBoosted.level` (below) says `lvl` is
     at least as good as every queued sleeper's priority, so the
     threads `R` counts are at or above the best sleeper's level.
     EXCEPT for a stealable thread (`pin = false`), where
     `Whole4.ahead` counts all of `d`'s pinned queue, lower levels
     included (the pinned queue is served first whatever its
     levels): "no thread below the sleeper is counted" holds for
     `pin = true` only (`lending_joined_pinned`). `lending_joined`
     does not use (H3): it is what makes `R` mean that.
(H4) The schedules: paced by the tick, at most `A` arrivals at
     better levels (`schedPrio`); the scheduler's state reached so.
     Of the MODEL'S program the bound needs no more: its pass takes
     whatever is queued over the running thread. Of the KERNEL since
     PEB-1137's fix (the tick asks for a pass only for a strictly
     better queued level, or at a slice's end for the running
     thread's own) it holds only while no thread of a strictly
     better level than `lvl` is RUNNING on `d`: that is a
     hypothesis on the kernel's side, not a field checked in Lean
     and not counted inside `A`. It is right for lending: the
     holder is lent the sleeper's priority and is owed nothing
     against threads above it.

H1 to H4 are the fields of ONE structure, `JoinAssumes`, which
`lending_joined` takes: the bound follows from this stated
interface; the interface is not derived.

Not kept, as before (scheduler/INVARIANTS.md): a requeue that raises
a queued thread sends no reschedule interrupt, so the wait for the
CPU is a tick's. `PRIO_MAX`'s `LIVE_MAX p T` is that tick.

## Witnesses

`lending_holderOff_reached` (adaptive_lending.lean): the lock's side
reaches a state with a sleeper and a holder off its CPU.
`Whole4.queued_reached`: the scheduler's side, under its discipline,
reaches a state with a thread on a FIFO and nothing ahead of it.
`lending_joined_someone`: in every such pair, under (H2), someone
is awaited, and `Run.of_lock`, `Run.of_sched` make that CPU's step a
counted move. `lending_joined_reached` is the three together, with
`JoinAssumes` built of the pair. What
the witness does not show: that at the lock's reached state the wait
is already the holder's (`Handed`), which would take evaluating
`LAwD` at that state.
-/

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The lock's side: the holder's return ends its stretch -/

namespace Concurrency.LendLock2
open Model

/-- **The holder's own step ends its stretch off its CPU**: from a
state in which lock `l` has a sleeper and a holder off its CPU, the
step of the CPU that owns `l` (pc 382, `state[self] := RUNNING`)
leaves no holder of `l` off its CPU. -/
theorem holderOff_ret_ends {n : Nat} {s : Sys n} {l : Nat} {k : Fin n} (hHO : HolderOff s l)
    (ho : s.g "owner" l = k.val + 1) (v : Nat) : ¬ HolderOff (step prog s k v) l := by
  obtain ⟨-, -, h, hown, hpc, -⟩ := hHO
  have hhk : h = k := Fin.ext (by omega)
  have hpck : (s.cpu k).pc = 382 := hhk ▸ hpc
  have hg : (step prog s k v).g "owner" l = s.g "owner" l := by
    step_simp hpck prog_eq
    simp [Store.set_def]
  have hp' : ((step prog s k v).cpu k).pc = 383 := by
    step_simp hpck prog_eq
    simp [upd_same]
  rintro ⟨-, -, h', hown', hpc', -⟩
  rw [hg, ho] at hown'
  have hh' : h' = k := Fin.ext (by omega)
  rw [hh', hp'] at hpc'
  omega

/-- **The level.** A thread queued at a level at least as good as
the holder's effective priority is, once the loan covers the lock's
sleepers (`LendBoosted`), queued at least as well as every queued
sleeper of the lock. -/
theorem LendBoosted.level {n : Nat} {s : Sys n} (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (hb : LendBoosted s l h) {lvl base : Nat}
    (hl : lvl ≤ Concurrency.Lend.best s.g (h.val + 1) base) (w : Fin n)
    (hon : s.g "on" (w.val + 1) = l) (h87 : 87 ≤ (s.cpu w).pc) :
    lvl ≤ s.g "tpri" (w.val + 1) :=
  Nat.le_trans hl (hb.epri hn hr w hon h87 base)

end Concurrency.LendLock2

/-! ## The scheduler's side: the bound from any paced state -/

namespace Scheduler.Whole4
open Model Scheduler.Fifo

variable {p : Nat}

/-- What is known of the scheduler when thread `τ` is found on the
FIFO `(qOf d pin, lvl)`: at most `R` threads are ahead of it at that
level or better (`ahead`). -/
def Entered (R : Nat) (d : Fin p) (pin : Bool) (lvl τ : Nat) (s : Sys p) : Prop :=
  ∃ Q : Nat → List Nat, (∀ i, QAt s i (Q i)) ∧ ahead Q d pin lvl τ ≤ R

theorem PRIO_MAX_mono {T R R' A A' : Nat} (hR : R ≤ R') (hA : A ≤ A') :
    PRIO_MAX p T R A ≤ PRIO_MAX p T R' A' := by
  unfold PRIO_MAX
  exact Nat.mul_le_mul_right _ (by omega)

/-- `prio_bounded` from ANY state the model reaches from boot under
the discipline, with the budget REMAINING at that state (`m.2`): the
boot budget `A0` is arbitrary and nothing else is asked of what
arrived before. (`prio_bounded` itself asks that the budget at the
state be the boot budget, so that no better arrival came before.) -/
theorem prio_bounded_from (hp : p ≤ Scheduler.Loop.NCPU) (d : Fin p) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) {T : Nat} {m0 m : Clock p × Nat} {s : Sys p}
    (hr : PReach prog (schedPrio T d pin lvl) m0 (init p) m s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    {σ : Trace p} {c : Nat} (hd : Paced prog (schedPrio T d pin lvl) m s σ)
    (ha : Awaited prog (PrioQueued d pin lvl τ) (Aw d) s σ c) :
    c ≤ PRIO_MAX p T (ahead Q d pin lvl τ) m.2 := by
  obtain ⟨r0, hlm, hle, -⟩ := lmeas_reach hp d pin (schedPrio_preach hr)
  have hpm : PMeas T d pin lvl τ m s
      ((ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d)) * (LIVE_MAX p T + 1) + r0) :=
    ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hb := (prio_ranked hp T m0 d pin lvl τ hlvl).bound hr hpm hd ha
  have hfl := flag_le pin (s.cpu d)
  have hmul : (ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d)) * (LIVE_MAX p T + 1) +
      (LIVE_MAX p T + 1) ≤ (ahead Q d pin lvl τ + m.2 + 2) * (LIVE_MAX p T + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold PRIO_MAX; omega

/-! ### A reached state with a thread queued -/

/-- A schedule's steps are none the tick's discipline names a choice
at (the creation's choice, pc 142) and none an arrival at a level
better than `(qOf d pin, lvl)`. -/
def quietTr (d : Fin p) (pin : Bool) (lvl : Nat) : Sys p → Trace p → Bool
  | _, [] => true
  | s, (k, v) :: σ =>
    decide ((s.cpu k).pc ≠ 142) && !decide (isHigherEnq d pin lvl s k) &&
      quietTr d pin lvl (step prog s k v) σ

theorem quietTr_cons {d : Fin p} {pin : Bool} {lvl : Nat} {s : Sys p} {k : Fin p} {v : Nat}
    {σ : Trace p} : quietTr d pin lvl s ((k, v) :: σ) = true ↔
      (s.cpu k).pc ≠ 142 ∧ ¬ isHigherEnq d pin lvl s k ∧
        quietTr d pin lvl (step prog s k v) σ = true := by
  simp [quietTr, and_assoc]

/-- A quiet schedule shorter than the slice is one the discipline
allows, with every clock run at one a step and no budget spent. -/
theorem preach_quiet {T : Nat} {d : Fin p} {pin : Bool} {lvl : Nat} {m0 : Clock p × Nat}
    {A : Nat} :
    ∀ (σ : Trace p) (s : Sys p) (c : Nat),
      PReach prog (schedPrio T d pin lvl) m0 (init p) (fun _ => c, A) s →
      c + σ.length ≤ T → quietTr d pin lvl s σ = true →
      PReach prog (schedPrio T d pin lvl) m0 (init p) (fun _ => c + σ.length, A)
        (runTrace prog s σ)
  | [], _, _, hr, _, _ => hr
  | (k, v) :: σ, s, c, hr, hT, hq => by
    obtain ⟨h142, hne, hrest⟩ := quietTr_cons.1 hq
    rw [List.length_cons] at hT
    have hok : (schedPrio T d pin lvl).ok (fun _ => c, A) s k v :=
      ⟨⟨fun _ hle => absurd (show T ≤ c from hle) (by omega), fun h => absurd h h142⟩,
        fun h => absurd h hne⟩
    have hnx : (schedPrio T d pin lvl).next (fun _ => c, A) s k v (fun _ => c + 1, A) :=
      ⟨fun _ => Or.inr ⟨Nat.le_succ c, fun _ => Nat.lt_succ_self c⟩, by simp [hne]⟩
    have ih := preach_quiet σ (step prog s k v) (c + 1) (hr.next k v hok hnx) (by omega) hrest
    have e : c + 1 + σ.length = c + (σ.length + 1) := by omega
    rw [runTrace_cons, List.length_cons, ← e]
    exact ih

/-- One CPU from boot through an enqueue's link (pc 65): 46 steps. -/
def qTrace : Trace 1 := List.replicate 14 (0, 0) ++ (0, 1) :: List.replicate 31 (0, 0)

/-- The state it reaches: thread 5 is on CPU 0's stealable queue at
level 0. -/
def sQueued : Sys 1 := runTrace prog (init 1) qTrace

theorem qTrace_quiet : quietTr (0 : Fin 1) false 0 (init 1) qTrace = true := by decide +kernel

theorem sQueued_heads : sQueued.g "qhead" 0 = 5 ∧
    ∀ j, j < 4 → sQueued.g "qhead" (((0 : Fin 1).val + 8) * 4 + j) = 0 := by decide +kernel

/-- **A thread queued, reached under the discipline** (non-vacuity of
the scheduler's side): on one CPU, for every slice `T` of at least
the 46 steps taken and every budget `A`, the scheduler reaches a
state in which thread 5 stands on the FIFO `(qOf 0 false, 0)` with
no thread ahead of it. -/
theorem queued_reached {T : Nat} (hT : 46 ≤ T) (A : Nat) :
    PReach prog (schedPrio T (0 : Fin 1) false 0) (fun _ => 0, A) (init 1)
        (fun _ => 0 + qTrace.length, A) sQueued ∧
      PrioQueued (0 : Fin 1) false 0 5 sQueued ∧
      ∀ R, Entered R (0 : Fin 1) false 0 5 sQueued := by
  have hlen : qTrace.length = 46 := by decide
  have hr := preach_quiet (T := T) (d := (0 : Fin 1)) (pin := false) (lvl := 0)
    (m0 := (fun _ => 0, A)) qTrace (init 1) 0 .refl (by rw [hlen]; omega) qTrace_quiet
  obtain ⟨Q, hQ⟩ := fifo_exists (s := sQueued) (by decide) (schedPrio_preach hr).reach
  obtain ⟨hh, hz⟩ := sQueued_heads
  have e : qOf (0 : Fin 1) false * 4 + 0 = 0 := by decide
  have hc : Chain (Nx sQueued.g) 5 (Q 0) := by
    have h0 : Chain (Nx sQueued.g) (sQueued.g "qhead" 0) (Q 0) := hQ 0
    rw [hh] at h0
    exact h0
  have hmem : 5 ∈ Q (qOf (0 : Fin 1) false * 4 + 0) := by
    rw [e]
    exact hc.head_mem (by decide)
  have hpos : pos 5 (Q (qOf (0 : Fin 1) false * 4 + 0)) = 0 := by
    rw [e]
    generalize Q 0 = L at hc ⊢
    cases hc with
    | cons _ _ _ => simp [pos]
  have hpeers : Peers (0 : Fin 1) false 0 sQueued :=
    ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ j hj => hz j hj⟩
  refine ⟨hr, ⟨Q, hQ, hmem⟩, fun R => ⟨Q, hQ, ?_⟩⟩
  rw [ahead_of_peers hQ hpeers, hpos]
  exact Nat.zero_le R

end Scheduler.Whole4

/-! ## The join -/

namespace Concurrency.Adaptive.Spec
open Model Model.Join

/-- The holder of lock `l` is off its CPU with a thread asleep on
`l`, and CPU `k` is that holder: `k`'s step from here is the
holder's return. -/
def lendRet {n : Nat} (l : Nat) (sA : Sys n) (k : Fin n) : Prop :=
  lendHolderOff sA l ∧ sA.g "owner" l = k.val + 1

private theorem holderOff_equiv {n : Nat} {s sA : Sys n}
    (hE : Concurrency.LendLock2.Apart.Equiv s sA) (l : Nat) :
    lendHolderOff sA l ↔ Concurrency.LendLock2.HolderOff s l := by
  have hg : (unren sA).g = s.g := funext fun w => funext fun i => hE.mem w i
  have hpc : ∀ c, ((unren sA).cpu c).pc = (s.cpu c).pc := hE.pc
  unfold lendHolderOff Concurrency.LendLock2.HolderOff
  simp only [hg, hpc]

/-- **The holder's return ends its stretch off its CPU**, of the
lending bodies' program: after the step of `lendRet l`, lock `l` has
no holder off its CPU. So the joined step is the last of the wait
`lendHolderOff · l`. -/
theorem lending_ret_ends {n : Nat} {sA : Sys n} (hS : lendSound sA) {l : Nat} {k : Fin n}
    (hR : lendRet l sA k) (v : Nat) : ¬ lendHolderOff (step lendProg sA k v) l := by
  obtain ⟨s, hr, hE⟩ := Concurrency.LendLock2.Apart.equiv_reach_bwd hS.2
  have hE' := Concurrency.LendLock2.Apart.equiv_step (Concurrency.LendLock2.inv_reach hr) hE k v
  have ho : s.g "owner" l = k.val + 1 := by
    have h2 := hR.2
    rw [show "owner" = Concurrency.LendLock2.Apart.ownW "owner" by decide, hE.mem] at h2
    exact h2
  intro hHO'
  exact Concurrency.LendLock2.holderOff_ret_ends ((holderOff_equiv hE l).1 hR.1) ho v
    ((holderOff_equiv hE' l).1 hHO')

/-- **The lending lock and the scheduler, joined at the holder's
return** (model/Join.lean): the lock's side is `lendingLock n` with
the wait `HolderOff · l` and its awaited CPUs `AwD R T l`; the
scheduler's is `Whole4.prog` paced by `schedPrio T d pin lvl`, with
thread `τ` on the FIFO `(qOf d pin, lvl)` and the CPUs `d` waits on.
The step given up is `lendRet l`; what is known when `τ` is found
queued is `Entered R`. -/
noncomputable def lendJoin (n p l R T A : Nat) (d : Fin p) (pin : Bool) (lvl τ : Nat) :
    Sides n p (Scheduler.Whole4.Clock p × Nat) where
  progL := (lendingLock n).prog
  progS := Scheduler.Whole4.prog
  D := Scheduler.Whole4.schedPrio T d pin lvl
  P := fun s => (lendingLock n).HolderOff s l
  AwL := (lendingLock n).AwD R T l
  Ret := lendRet l
  Q := Scheduler.Whole4.PrioQueued d pin lvl τ
  AwS := Scheduler.Whole4.Aw d
  Ent := fun m s => m.2 ≤ A ∧ Scheduler.Whole4.Entered R d pin lvl τ s

/-- The joined bound: the lock side's `lendD` and the scheduler's
priority-filtered `PRIO_MAX`, `R` the threads ahead of the holder's
thread at its level or better, `T` the tick, `A` the arrivals at
better levels. -/
def lendJoinD (n p R T A : Nat) : Nat :=
  lendD n R T + Scheduler.Whole4.PRIO_MAX p T R A

theorem lendJoinD_eq (n p R T A : Nat) :
    lendJoinD n p R T A = Concurrency.LendLock2.LEND_BOOST_MAX n + 1 +
      (R + A + 2) * (Scheduler.Whole4.LIVE_MAX p T + 1) := rfl

/-- **What a joint run assumes: the interface between the lock's
model and the scheduler's**, in one place. `lending_joined` says the
bound FOLLOWS FROM this stated interface; the interface is not
derived, and each field names the kernel code it stands for. -/
structure JoinAssumes (n p l R T A : Nat) (d : Fin p) (pin : Bool) (lvl τ : Nat)
    (m0 : Scheduler.Whole4.Clock p × Nat) (sL : Sys n) (m : Scheduler.Whole4.Clock p × Nat)
    (sS : Sys p) (σ : List (Ev n p)) (a b : Nat) : Prop where
  /-- (H1) The holder's return is the pop of its thread: the two
  programs run as a joint run, in which that step is taken only
  together. Stands for ctx_switch (trusted asm): the code that
  resumes is the thread whose context the pick loaded. -/
  run : Run (lendJoin n p l R T A d pin lvl τ) sL m sS σ a b
  /-- (H2) When the lock's side waits for the holder, its thread is
  on the FIFO `(qOf d pin, lvl)`. Stands for sched_requeue_lent
  (scheduler/runqueue3_thm.lean, `requeue_moves`), whose section is
  not in the bound. -/
  queued : Handed (lendJoin n p l R T A d pin lvl τ) sL →
    Scheduler.Whole4.PrioQueued d pin lvl τ sS
  /-- (H3) The level it is queued at is at least as good as the
  holder's effective priority. Stands for sched_enqueue_lent and
  sched_requeue_lent reading the lending counts (lend_epri). -/
  level : ∀ (h : Fin n) (base : Nat), lendRet l sL h →
    lvl ≤ Concurrency.Lend.best (unren sL).g (h.val + 1) base
  /-- (H4) The scheduler's state is reached from boot under the tick
  `T`, by ANY past (`m0`'s boot budget is arbitrary); `A` is asked
  only of the budget remaining when `τ` is found queued
  (`entered`). Stands for the timer interrupt (time/tick.c). For the
  kernel since PEB-1137's
  fix it must also be read as: no thread of a strictly better level
  than `lvl` is RUNNING on `d` over the stretch (see the header). -/
  paced : PReach Scheduler.Whole4.prog (Scheduler.Whole4.schedPrio T d pin lvl) m0
    (init p) m sS
  /-- (H4, the counts) When `τ` is found queued, at most `A`
  arrivals at better levels are still allowed and at most `R`
  threads are ahead of it at its level or better. (For an enqueue
  of `τ` during the run the same is `Run.schedMiss`'s premise.) -/
  entered : Scheduler.Whole4.PrioQueued d pin lvl τ sS →
    m.2 ≤ A ∧ Scheduler.Whole4.Entered R d pin lvl τ sS

/-- **The joined bound (PEB-1138): the bound follows from the stated
interface** `JoinAssumes`; the interface is not derived. On
`n ≤ MAX_CPUS` CPUs of the lending bodies' program and `p ≤ NCPU`
of the scheduler the kernel runs: along any joint run, while lock
`l` has a sleeper and a holder off its CPU, the lending protocol's
awaited steps (`a`) and the awaited steps of the CPUs `d` waits on
while the lock's side waits for the holder and its thread `τ`
stands on the FIFO `(qOf d pin, lvl)` (`b`) are together at most
`lendJoinD n p R T A`. For a stealable thread `ahead` counts all of
`d`'s pinned queue, lower levels included, so "no thread below the
sleeper is counted" holds for `pin = true` only
(`lending_joined_pinned`). Uses `run`, `paced`, `entered`. -/
theorem lending_joined {n p : Nat} (hp : p ≤ Scheduler.Loop.NCPU) {l R T A : Nat} {d : Fin p}
    {pin : Bool} {lvl τ : Nat} (hlvl : lvl < 4) {s0 sL : Sys n} (hS0 : lendSound s0)
    (hT : 0 < T) (hrL : Reach lendProg s0 sL)
    {m0 m : Scheduler.Whole4.Clock p × Nat} {sS : Sys p}
    {σ : List (Ev n p)} {a b : Nat}
    (hJ : JoinAssumes n p l R T A d pin lvl τ m0 sL m sS σ a b) :
    a + b ≤ lendJoinD n p R T A := by
  show a + b ≤ lendD n R T + Scheduler.Whole4.PRIO_MAX p T R A
  refine Run.bound (J := lendJoin n p l R T A d pin lvl τ) (m0 := m0) (s0 := init p)
    ?_ ?_ hJ.paced hJ.entered hJ.run
  · intro σL c ha
    exact lending_lent hS0 hT l hrL ha
  · intro m' s σS c hr hent hd ha
    obtain ⟨hbud, Q, hQ, hle⟩ := hent
    exact Nat.le_trans (Scheduler.Whole4.prio_bounded_from hp d pin lvl τ hlvl hr hQ hd ha)
      (Scheduler.Whole4.PRIO_MAX_mono hle hbud)

/-- **The pinned case**, where the promise is exact: for a thread on
`d`'s pinned queue, `R` counts only threads of `d`'s pinned queue at
`lvl` or better, so no thread of a level below `lvl` is counted. -/
theorem lending_joined_pinned {n p : Nat} (hp : p ≤ Scheduler.Loop.NCPU) {l R T A : Nat}
    {d : Fin p} {lvl τ : Nat} (hlvl : lvl < 4) {s0 sL : Sys n} (hS0 : lendSound s0)
    (hT : 0 < T) (hrL : Reach lendProg s0 sL)
    {m0 m : Scheduler.Whole4.Clock p × Nat} {sS : Sys p}
    {σ : List (Ev n p)} {a b : Nat}
    (hJ : JoinAssumes n p l R T A d true lvl τ m0 sL m sS σ a b) :
    a + b ≤ lendJoinD n p R T A ∧
    ∀ Q : Nat → List Nat, Scheduler.Whole4.ahead Q d true lvl τ =
      Scheduler.Whole4.pos τ (Q (Scheduler.Whole4.qOf d true * 4 + lvl)) +
        Scheduler.Whole4.aboveLen Q (Scheduler.Whole4.qOf d true) lvl :=
  ⟨lending_joined hp hlvl hS0 hT hrL hJ, fun Q => by simp [Scheduler.Whole4.ahead]⟩

/-- **Someone is awaited** in every joint state in which lock `l`
has a sleeper and a holder off its CPU: a CPU of the lending
protocol whose step is its own, or, the lock's side waiting for the
holder, a CPU the scheduler's `d` waits on, with `τ` queued.
`hrel` is `JoinAssumes.queued`, (H2). -/
theorem lending_joined_someone {n p : Nat} (hp : p ≤ Scheduler.Loop.NCPU) {l R T A : Nat}
    {d : Fin p} {pin : Bool} {lvl τ : Nat} {sL : Sys n} (hS : lendSound sL)
    (hHO : lendHolderOff sL l) {sS : Sys p} (hrS : Reach Scheduler.Whole4.prog (init p) sS)
    (hrel : Handed (lendJoin n p l R T A d pin lvl τ) sL →
      Scheduler.Whole4.PrioQueued d pin lvl τ sS) :
    (∃ k, lendAwD R T l sL k ∧ ¬ lendRet l sL k) ∨
    (Handed (lendJoin n p l R T A d pin lvl τ) sL ∧ Scheduler.Whole4.PrioQueued d pin lvl τ sS ∧
      ∃ k, Scheduler.Whole4.Aw d sS k) :=
  awaited_some (lendJoin n p l R T A d pin lvl τ) (lending_lent_awaited hS R T hHO) hrel
    (fun hq => (Scheduler.Whole4.waits_of hp d _).some hrS hq)

/-- **The joined wait is reached** (non-vacuity of `lending_joined`):
on two CPUs of the lending bodies' program and one of the
scheduler, for every slice `T` of at least 46 steps and every `R`
and `A`, there are a state of the lock with a sleeper on lock 1 and
its holder off its CPU, and a state of the scheduler reached under
the discipline with thread 5 on the FIFO `(qOf 0 false, 0)` and at
most `R` ahead of it: `JoinAssumes`, every field, holds of the pair
(of the empty run; `lvl = 0`, the best level, meets (H3)), and
someone is awaited: a CPU of the lending protocol, whose step is
then a joint run of one counted move under `JoinAssumes`, or, the
lock's side waiting for the holder, a CPU the scheduler waits on. -/
theorem lending_joined_reached {T : Nat} (hT : 46 ≤ T) (R A : Nat) :
    ∃ (sL : Sys 2) (sS : Sys 1) (m : Scheduler.Whole4.Clock 1 × Nat),
      lendSound sL ∧ lendHolderOff sL 1 ∧
      PReach Scheduler.Whole4.prog (Scheduler.Whole4.schedPrio T (0 : Fin 1) false 0)
        (fun _ => 0, A) (init 1) m sS ∧
      Scheduler.Whole4.PrioQueued (0 : Fin 1) false 0 5 sS ∧
      (m.2 ≤ A ∧ Scheduler.Whole4.Entered R (0 : Fin 1) false 0 5 sS) ∧
      JoinAssumes 2 1 1 R T A (0 : Fin 1) false 0 5 (fun _ => 0, A) sL m sS [] 0 0 ∧
      ((∃ k v, JoinAssumes 2 1 1 R T A (0 : Fin 1) false 0 5 (fun _ => 0, A) sL m sS
          [.lock k v] 1 0) ∨
       (Handed (lendJoin 2 1 1 R T A (0 : Fin 1) false 0 5) sL ∧
        ∃ k, Scheduler.Whole4.Aw (0 : Fin 1) sS k)) := by
  obtain ⟨sL, hS, hHO⟩ := lending_holderOff_reached
  obtain ⟨hr, hq, hent⟩ := Scheduler.Whole4.queued_reached hT A
  have hJ : ∀ {σ : List (Ev 2 1)} {a b : Nat},
      Run (lendJoin 2 1 1 R T A (0 : Fin 1) false 0 5) sL _ Scheduler.Whole4.sQueued σ a b →
      JoinAssumes 2 1 1 R T A (0 : Fin 1) false 0 5 (fun _ => 0, A) sL _
        Scheduler.Whole4.sQueued σ a b := fun hrun =>
    { run := hrun, queued := fun _ => hq, level := fun _ _ _ => Nat.zero_le _, paced := hr,
      entered := fun _ => ⟨Nat.le_refl A, hent R⟩ }
  refine ⟨sL, Scheduler.Whole4.sQueued, _, hS, hHO, hr, hq, ⟨Nat.le_refl A, hent R⟩,
    hJ (.nil _ _ _), ?_⟩
  rcases lending_joined_someone (R := R) (T := T) (A := A) (by decide) hS hHO
      (Scheduler.Whole4.schedPrio_preach hr).reach (fun _ => hq) with ⟨k, hk, hnr⟩ | ⟨hH, -, hk⟩
  · exact Or.inl ⟨k, 0, hJ (Run.of_lock (J := lendJoin 2 1 1 R T A (0 : Fin 1) false 0 5)
      hHO hk hnr 0 _ _)⟩
  · exact Or.inr ⟨hH, hk⟩

/-- info: 'Concurrency.LendLock2.holderOff_ret_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Concurrency.LendLock2.holderOff_ret_ends

/-- info: 'Scheduler.Whole4.prio_bounded_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scheduler.Whole4.prio_bounded_from

/-- info: 'Concurrency.Adaptive.Spec.lending_ret_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_ret_ends

/-- info: 'Concurrency.Adaptive.Spec.lending_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_joined

/-- info: 'Concurrency.Adaptive.Spec.lending_joined_someone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_joined_someone

/-- info: 'Concurrency.Adaptive.Spec.lending_joined_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_joined_pinned

/-- info: 'Scheduler.Whole4.queued_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scheduler.Whole4.queued_reached

/-- info: 'Concurrency.Adaptive.Spec.lending_joined_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lending_joined_reached

end Concurrency.Adaptive.Spec
