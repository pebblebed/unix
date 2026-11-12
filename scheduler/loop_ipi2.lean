-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_live2

/-!
# scheduler/loop_ipi2.lean

the first loop_ipi.lean over the second family's program
(scheduler/whole2.lean, the loop over the doubly linked run queue;
PLAN.md, "In flight"): its statements and proofs at this program's
pcs, in `Scheduler.Whole2`.
The bound is the same expression, over this family's `SCHED_MAX` and
`WORK`.
What follows is that module's account, the pcs this program's.

The reschedule interrupt: a CPU with a thread pushed onto its wake
list is brought to its drain. The second discipline on the schedules
of the scheduler loop (`prog`, scheduler/whole2.lean), beside the
tick's (scheduler/loop_irq2.lean).

A thread woken onto a CPU's wake list is WAKING until that CPU's
drain makes it RUNNABLE, and the drain is in `schedule`. What brings
the CPU there is not the tick but the wake itself: the stub wake sets
need-resched on its own CPU, or sends the reschedule interrupt, whose
stub sets it on the target (scheduler/sched.c, `sched_stub_wake`,
`sched_resched_stub`), and the return from the interrupt enters
`schedule`. In the program a push is an arrival's (pcs 63 to 66, the
exchange at 65), and, as for the tick, what the interrupt does to the
program is end the target's stay in its thread's work. So `resched
IPI` is a clock per CPU and the same choice forced:

* CPU `c`'s clock is started by a push onto `c`'s list (the exchange
  at pc 65 with `d = c`), counts the steps of the CPU `c` waits on,
  never slower, and is stopped by the exchange that begins `c`'s
  drain (pc 70), which takes the whole list.
* Once the clock has reached `IPI`, `c`'s choice of `more` is 0.

`IPI` is IPI_MAX of arch/INVARIANTS.md, with nothing for a wake onto
the CPU's own list.

* `listed_sent`: while a CPU's wake list is not empty its clock is
  running (from no clock running at the start).
* `wake_enter_bounded`: a CPU whose clock is running is at its drain's
  exchange before the CPUs it waits on have taken `SCHED_MAX n + IPI +
  WORK n + 1` steps; `IPI + WORK n + 1` from outside `schedule`.
  `listed_enter_bounded`: so is a CPU whose wake list is not empty.
* `wake_enter_fair`: `F` times as many steps of all CPUs under a
  scheduler that moves every CPU in every `F`.

With scheduler/whole2_live.lean this is the wake's whole way: the
exchange takes the list as the drainer's chain (`drain_takes`), and
within `DRAIN_MAX n` more every thread that was on it is RUNNABLE on a
FIFO (`drain_bounded`, `drained`), where scheduler/root_live2.lean's
guarantee takes over.

The ranking is loop_irq's, which is stated of any clock (`EMeas`,
`emeas_step`).

What is read, not proved: that the kernel's schedules are this
discipline's, which is the reschedule interrupt delivered within
IPI_MAX of the push where the target is unmasked
(arch/INVARIANTS.md), the masked stretch that delays it being the
arrival the target is in (`WORK n`), and the return from interrupt
honouring need-resched. `sched_stub_wake` requests the interrupt after
the push, not at it: the model's push is one instruction and the
request is counted from it.
-/

set_option warningAsError true
-- The listing is 239 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The discipline -/

/-- Each CPU's clock: none, or the steps of the CPU it waits on since
a thread was pushed onto its wake list with no drain begun since. -/
abbrev Sent (n : Nat) := Fin n → Option Nat

/-- The push's exchange onto CPU `d`'s wake list. -/
def pushTo (c : Cpu) (d : Nat) : Prop := c.pc = 65 ∧ c.l "d" = d

/-- The pcs the discipline names, against the program text. -/
theorem ipi_landmarks :
    prog[65]? = some (.xchg "wp" (Ref.at "whead" (.var "d")) (.var "t")) ∧
    prog[70]? = some (.xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0)) := by
  rw [prog_eq]; exact ⟨rfl, rfl⟩

/-- The reschedule interrupt, delivered within `IPI`: a clock a push
starts and the target's drain stops, and the target's choice of `more`
forced to 0 once it has reached `IPI`. -/
def resched (IPI : Nat) : Pace n (Sent n) where
  ok m s k v := atMore (s.cpu k).pc → ∀ t, m k = some t → IPI ≤ t → v ≠ 1
  next m s k _ m' := ∀ c : Fin n, ¬ (c = k ∧ (s.cpu k).pc = 70) →
    (∀ t, m c = some t → ∃ t', m' c = some t' ∧ t ≤ t' ∧ (Aw c s k → t < t')) ∧
    (pushTo (s.cpu k) c.val → m' c ≠ none)

/-- The discipline stops no CPU. -/
theorem resched_total (IPI : Nat) (m : Sent n) (s : Sys n) (k : Fin n) :
    ∃ m', (resched IPI : Pace n (Sent n)).ok m s k 0 ∧
      (resched IPI : Pace n (Sent n)).next m s k 0 m' := by
  refine ⟨fun c => some ((m c).getD 0 + 1), fun _ _ _ _ => by decide, fun c _ => ⟨fun t ht => ?_, fun _ => by simp⟩⟩
  exact ⟨t + 1, by simp [ht], Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩

/-! ## A listed thread's CPU has its clock running -/

/-- A step that writes no wake-list head. -/
def chkWh (_p : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "whead"
  | none => true

def whPcs : List Nat := (List.range 239).filter (fun p => p != 65 && p != 70)

set_option maxRecDepth 100000 in
theorem tblWh : allAt chkWh whPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverWh : ∀ p, p < 239 → p ∈ whPcs ∨ p = 65 ∨ p = 70 := by decide +kernel

/-- A wake list's head is written by a push onto it and by its own
CPU's drain, which empties it. -/
theorem whead_step (k : Fin n) (v : Nat) (x : Nat) (hid : (s.cpu k).id = k.val) :
    ((step prog s k v).g "whead" x = s.g "whead" x ∧ ¬ ((s.cpu k).pc = 70 ∧ x = k.val)) ∨
    pushTo (s.cpu k) x ∨
    ((s.cpu k).pc = 70 ∧ x = k.val ∧ (step prog s k v).g "whead" x = 0) := by
  by_cases hlt : (s.cpu k).pc < 239
  · rcases coverWh _ hlt with hm | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblWh hm
      have h66 : (s.cpu k).pc ≠ 70 := by
        have := (List.mem_filter.1 hm).2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        exact this.2
      refine Or.inl ⟨step_g_frame prog s k v hins (fun r hr hrx => ?_), fun h => h66 h.1⟩
      simp only [chkWh, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · by_cases hx : (s.cpu k).l "d" = x
      · exact Or.inr (Or.inl ⟨hp, hx⟩)
      · refine Or.inl ⟨?_, fun h => by omega⟩
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, Ne.symm hx]
    · by_cases hx : x = k.val
      · refine Or.inr (Or.inr ⟨hp, hx, ?_⟩)
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hx, hid]
      · refine Or.inl ⟨?_, fun h => hx h.2⟩
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hid, hx]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    exact Or.inl ⟨by simp only [step, hnone], fun h => by omega⟩

/-- **While a CPU's wake list is not empty its clock is running**, on
every schedule the discipline allows from no clock running. -/
theorem listed_sent {IPI : Nat} {m : Sent n}
    (h : PReach prog (resched IPI) (fun _ => none) (init n) m s) (c : Fin n)
    (hl : s.g "whead" c.val ≠ 0) : m c ≠ none := by
  induction h with
  | refl => exact absurd rfl hl
  | @next m m' s k v hr _ hnx ih =>
    rcases whead_step (s := s) k v c.val (id_reach hr.reach k) with ⟨e, hn66⟩ | hp | ⟨-, -, h0⟩
    · rw [e] at hl
      have hne : ¬ (c = k ∧ (s.cpu k).pc = 70) := fun hck => hn66 ⟨hck.2, by rw [hck.1]⟩
      have hm := ih hl
      rcases hmc : m c with _ | t
      · exact absurd hmc hm
      · obtain ⟨t', ht', -⟩ := (hnx c hne).1 t hmc
        rw [ht']; simp
    · have hne : ¬ (c = k ∧ (s.cpu k).pc = 70) := fun hck => by
        have h1 := hp.1
        have h2 := hck.2
        omega
      exact (hnx c hne).2 hp
    · exact absurd h0 hl

/-! ## The ranking -/

/-- loop_irq's ranking, against the clock a push started. -/
def IMeas (IPI : Nat) (d : Fin n) (m : Sent n) (s : Sys n) (r : Nat) : Prop :=
  ∃ t, m d = some t ∧ EMeas IPI d t s r

theorem ipi_ranked (hn : n ≤ Scheduler.Loop.NCPU) (IPI : Nat) (m0 : Sent n) (d : Fin n) :
    PRanked prog (resched IPI) m0 (init n) (Out d) (Aw d) (IMeas IPI d) where
  pos := fun hr _ hm => by
    obtain ⟨t, -, hE⟩ := hm
    exact emeas_pos hn hr.reach hE
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    obtain ⟨t, ht, hE⟩ := hm
    have hne : ¬ (d = k ∧ (s.cpu k).pc = 70) := fun h => by
      obtain ⟨hdk, h66⟩ := h
      subst hdk
      exact hP h66
    obtain ⟨t', ht', hle, hlt⟩ := (hnx d hne).1 t ht
    obtain ⟨r', hE', h1, h2⟩ := emeas_step hn hr.reach k v hP hP' hE (fun _ => ⟨hle, hlt⟩)
      (fun hkd ha hb => by subst hkd; exact hok ha t ht hb)
    exact ⟨r', ⟨t', ht', hE'⟩, h1, h2⟩

/-! ## The theorems -/

/-- **The reschedule interrupt brings a CPU to its drain.** On every
schedule the discipline allows, a CPU onto whose wake list a thread
has been pushed, with no drain begun since, is at the exchange that
begins its drain before the CPUs it waits on have taken `SCHED_MAX n
+ IPI + WORK n + 1` steps between them: the rest of a pass it is in,
the interrupt's delivery, and the arrival the interrupt finds it in. -/
theorem wake_enter_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {IPI : Nat}
    {m0 m : Sent n} (hr : PReach prog (resched IPI) m0 (init n) m s) {t : Nat}
    (ht : m d = some t) {σ : Trace n} {c : Nat} (hd : Paced prog (resched IPI) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ SCHED_MAX n + IPI + WORK n + 1 := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach IPI d t
  exact Nat.le_trans ((ipi_ranked hn IPI m0 d).bound hr ⟨t, ht, hm⟩ hd ha) hle

/-- **From a thread's own work**, outside `schedule`: the delivery and
one arrival. -/
theorem wake_work_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {IPI : Nat}
    {m0 m : Sent n} (hr : PReach prog (resched IPI) m0 (init n) m s) {t : Nat}
    (ht : m d = some t) (hS : ¬ inSched (s.cpu d).pc) {σ : Trace n} {c : Nat}
    (hd : Paced prog (resched IPI) m s σ) (ha : Awaited prog (Out d) (Aw d) s σ c) :
    c ≤ IPI + WORK n + 1 := by
  obtain ⟨r, hm, -, hle⟩ := emeas_any hn hr.reach IPI d t
  exact Nat.le_trans ((ipi_ranked hn IPI m0 d).bound hr ⟨t, ht, hm⟩ hd ha) (hle hS)

/-- **A wake list is drained.** A CPU whose wake list is not empty is
at its drain's exchange, which takes the whole list, within the same
bound. -/
theorem listed_enter_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {IPI : Nat} {m : Sent n}
    (hr : PReach prog (resched IPI) (fun _ => none) (init n) m s)
    (hl : s.g "whead" d.val ≠ 0) {σ : Trace n} {c : Nat} (hd : Paced prog (resched IPI) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ SCHED_MAX n + IPI + WORK n + 1 := by
  rcases ht : m d with _ | t
  · exact absurd ht (listed_sent hr d hl)
  · exact wake_enter_bounded hn d hr ht hd ha

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps, such a CPU is at its drain within `F` times as many steps. -/
theorem wake_enter_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {IPI F : Nat}
    {m0 m : Sent n} (hr : PReach prog (resched IPI) m0 (init n) m s) {t : Nat}
    (ht : m d = some t) (hP : Out d s) {σ : Trace n} (hd : Paced prog (resched IPI) m s σ)
    (hF : Fair F σ) (hlen : F * (SCHED_MAX n + IPI + WORK n + 1) ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ Out d (runTrace prog s τ) := by
  obtain ⟨r, hm, hle, -⟩ := emeas_any hn hr.reach IPI d t
  exact (ipi_ranked hn IPI m0 d).fair_exit (waits_of hn d _) r m s σ hr hP ⟨t, ht, hm⟩ hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole2.listed_sent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms listed_sent

/-- info: 'Scheduler.Whole2.wake_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_enter_bounded

/-- info: 'Scheduler.Whole2.listed_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_enter_bounded

/-- info: 'Scheduler.Whole2.wake_enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_enter_fair

end Scheduler.Whole2
