-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_live4

/-!
# scheduler/loop_ipi4.lean

scheduler/loop_ipi3.lean's statements and proofs over scheduler/
whole4.lean's program, the loop the kernel runs, whose enqueue reads
the thread's level under the queue's lock, at that program's pcs
(PLAN.md, G8p, Part 2, L3; scheduler/whole4_renum.py is the map). The
one fact that module read off whole3's wake-list invariant, that a
pusher's destination is a CPU's index, is read across the refinement
(`dlt_reach`).

The reschedule interrupt: a CPU with a thread on its wake list, or
left over from its last pass, is brought to its next pass. The second
discipline on the schedules of the scheduler loop, beside the tick's
(scheduler/loop_irq4.lean).

A thread woken onto a CPU's wake list is WAKING until one of that
CPU's passes makes it RUNNABLE. Before the drain was in batches the pass was the
next one: its drain took the whole list. A pass takes the
remainder its last pass left, or the list when there is none, and at
most a batch of it, so a listed thread may need several passes, and
each must be asked for. Two things ask. The wake, as before: the stub
wake sets need-resched on its own CPU, or sends the reschedule
interrupt (scheduler/sched.c, `sched_stub_wake`). And the drain
itself, when it ends with threads still listed that no wake's request
still stands for: `wakelist_rearm` (pc 140; scheduler/
wakelist_prims.h when the kernel takes this drain: the reschedule
interrupt to this CPU), called when a remainder is left or the pass
began with one. So `resched IPI` is a clock per CPU and the same
choice forced:

* CPU `c`'s clock is started by a push onto `c`'s list (the exchange
  at pc 78 with `d = c`) and by `c`'s own call for another pass (pc
  140); it counts the steps of the CPU `c` waits on, never slower;
  and it is stopped by the exchange that begins `c`'s pass (pc 83).
* Once the clock has reached `IPI`, `c`'s choice of `more` is 0.

* `listed_sent`: while a CPU has a thread on its wake list or left as
  its remainder, its clock is running, or it is inside its drain (84
  to 140) and so about to take the list or to ask (from no clock
  running at the start). This is why the call's test is what it is:
  with "a remainder is left" alone the theorem is false, a pass that
  began with a remainder and emptied it leaving its list unlooked at
  and no clock.
* `wake_enter_bounded`: a CPU whose clock is running is at its pass's
  entry before the CPUs it waits on have taken `SCHED_MAX n + IPI +
  WORK n + 1` steps; `IPI + WORK n + 1` from outside `schedule`.
  `listed_enter_bounded`: so is a CPU with a thread listed or left
  over that is outside its drain.
* `wake_enter_fair`: `F` times as many steps of all CPUs under a
  scheduler that moves every CPU in every `F`.

What this does not say: how many passes a listed thread waits
through (scheduler/whole3_pass.lean has it of the loop before;
PLAN.md, G8p, L3 for this one). Each of them comes within the bound above.

The ranking is loop_irq4's, which is stated of any clock (`EMeas`,
`emeas_step`).

What is read, not proved: that the kernel's schedules are this
discipline's, which is the reschedule interrupt delivered within
IPI_MAX of the push, and of the drain's call, where the target is
unmasked (arch/INVARIANTS.md), the masked stretch that delays it
being the arrival the target is in (`WORK n`) or, for the drain's own
call, the rest of the pass that made it, and the return from
interrupt honouring need-resched.
-/

set_option warningAsError true
-- The listing is 299 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n}

/-! ## The discipline -/

/-- Each CPU's clock: none, or the steps of the CPU it waits on since
a thread was pushed onto its wake list with no drain begun since. -/
abbrev Sent (n : Nat) := Fin n → Option Nat

/-- The push's exchange onto CPU `d`'s wake list. -/
def pushTo (c : Cpu) (d : Nat) : Prop := c.pc = 78 ∧ c.l "d" = d

/-- The drain's own call for another pass. -/
def rearms (c : Cpu) : Prop := c.pc = 140

/-- The pcs the discipline names, against the program text. -/
theorem ipi_landmarks :
    prog[78]? = some (.xchg "wp" (Ref.at "whead" (.var "d")) (.var "t")) ∧
    prog[83]? = some (.xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8)))
      (.sym "THREAD_NONE" 0)) ∧
    prog[140]? = some (.prim "wakelist_rearm") := by
  rw [prog_eq]; exact ⟨rfl, rfl, rfl⟩

/-- The reschedule interrupt, delivered within `IPI`: a clock a push
starts, and the CPU's own call for another pass; the CPU's next pass
stops it; and the CPU's choice of `more` is forced to 0 once it has
reached `IPI`. -/
def resched (IPI : Nat) : Pace n (Sent n) where
  ok m s k v := atMore (s.cpu k).pc → ∀ t, m k = some t → IPI ≤ t → v ≠ 1
  next m s k _ m' := ∀ c : Fin n, ¬ (c = k ∧ (s.cpu k).pc = 83) →
    (∀ t, m c = some t → ∃ t', m' c = some t' ∧ t ≤ t' ∧ (Aw c s k → t < t')) ∧
    (pushTo (s.cpu k) c.val → m' c ≠ none) ∧
    (c = k → rearms (s.cpu k) → m' c ≠ none)

/-- The discipline stops no CPU. -/
theorem resched_total (IPI : Nat) (m : Sent n) (s : Sys n) (k : Fin n) :
    ∃ m', (resched IPI : Pace n (Sent n)).ok m s k 0 ∧
      (resched IPI : Pace n (Sent n)).next m s k 0 m' := by
  refine ⟨fun c => some ((m c).getD 0 + 1), fun _ _ _ _ => by decide, fun c _ => ⟨fun t ht => ?_, fun _ => by simp, fun _ _ => by simp⟩⟩
  exact ⟨t + 1, by simp [ht], Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩

/-! ## A listed CPU has its clock running, or is in its drain -/

/-- A step that writes no wake-list head. -/
def chkWh (_p : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "whead"
  | none => true

def whPcs : List Nat :=
  (List.range 299).filter (fun p => p != 78 && p != 83 && p != 85 && p != 138)

set_option maxRecDepth 100000 in
theorem tblWh : allAt chkWh whPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverWh : ∀ p, p < 299 → p ∈ whPcs ∨ p = 78 ∨ p = 83 ∨ p = 85 ∨ p = 138 := by
  decide +kernel

/-- A head word is written by a push onto it; by its CPU's two
exchanges, of the remainder's word and of the list's, which empty it;
and by its CPU's store of the remainder. -/
theorem whead_step (k : Fin n) (v : Nat) (x : Nat) (hid : (s.cpu k).id = k.val) :
    (step prog s k v).g "whead" x = s.g "whead" x ∨
    pushTo (s.cpu k) x ∨
    ((s.cpu k).pc = 83 ∧ x = k.val + 8 ∧ (step prog s k v).g "whead" x = 0) ∨
    ((s.cpu k).pc = 85 ∧ x = k.val ∧ (step prog s k v).g "whead" x = 0) ∨
    ((s.cpu k).pc = 138 ∧ x = k.val + 8 ∧
      (step prog s k v).g "whead" x = (s.cpu k).l "wc") := by
  by_cases hlt : (s.cpu k).pc < 299
  · rcases coverWh _ hlt with hm | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblWh hm
      refine Or.inl (step_g_frame prog s k v hins (fun r hr hrx => ?_))
      simp only [chkWh, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · by_cases hx : (s.cpu k).l "d" = x
      · exact Or.inr (Or.inl ⟨hp, hx⟩)
      · refine Or.inl ?_
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, Ne.symm hx]
    · by_cases hx : x = k.val + 8
      · refine Or.inr (Or.inr (Or.inl ⟨hp, hx, ?_⟩))
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hx, hid]
      · refine Or.inl ?_
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hid, hx]
    · by_cases hx : x = k.val
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hx, ?_⟩)))
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hx, hid]
      · refine Or.inl ?_
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hid, hx]
    · by_cases hx : x = k.val + 8
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hx, ?_⟩)))
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hx, hid]
      · refine Or.inl ?_
        step_simp hp prog_eq with [progL]
        simp [Store.set_def, hid, hx]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    exact Or.inl (by simp only [step, hnone])

/-- Inside its drain past the remainder's exchange: the CPU is about
to take its list, or to ask for another pass, or has no thread left
that a clock does not stand for. -/
def covered (c : Cpu) : Prop := 84 ≤ c.pc ∧ c.pc ≤ 140

/-- Where a step goes: inside the drain's loop it stays in the drain
and does not assign the remainder found; outside the drain it stays
outside, but for the pass's entry. -/
def chkDr (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if decide (86 ≤ p) && decide (p ≤ 137) then
     (ins.succs p).all (fun q => decide (86 ≤ q) && decide (q ≤ 138)) && (ins.def? != some "wr")
   else (ins.succs p).all (fun q => !(decide (84 ≤ q) && decide (q ≤ 140))))

def drPcs : List Nat :=
  (List.range 299).filter (fun p => p != 28 && p != 231 &&
    !(decide (83 ≤ p) && decide (p ≤ 85)) && !(decide (138 ≤ p) && decide (p ≤ 140)))

set_option maxRecDepth 100000 in
theorem tblDr : allAt chkDr drPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverDr : ∀ p, p < 299 →
    p ∈ drPcs ∨ p = 28 ∨ p = 231 ∨ p = 83 ∨ p = 84 ∨ p = 85 ∨ p = 138 ∨ p = 139 ∨ p = 140 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem drPcs_out : ∀ p ∈ drPcs, ¬ (86 ≤ p ∧ p ≤ 137) → p < 83 ∨ 140 < p := by decide +kernel

/-- What the clock stands for, of one CPU: outside its drain, a
thread listed or left over has the clock running; inside, once the
list has been taken (no remainder was found), a thread on the list
has; and at the test for another pass the remainder's word holds
what the drain left. -/
structure KI (m : Sent n) (s : Sys n) (c : Fin n) : Prop where
  out  : ¬ covered (s.cpu c) →
    (s.g "whead" c.val ≠ 0 ∨ s.g "whead" (c.val + 8) ≠ 0) → m c ≠ none
  took : (86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 140) → (s.cpu c).l "wr" = 0 →
    s.g "whead" c.val ≠ 0 → m c ≠ none
  left : ((s.cpu c).pc = 139 ∨ (s.cpu c).pc = 140) →
    s.g "whead" (c.val + 8) = (s.cpu c).l "wc"

/-- A clock that is running is still running after a step that is not
its CPU's entry to a pass. -/
theorem sent_keep {IPI : Nat} {m m' : Sent n} {k : Fin n} {v : Nat}
    (hnx : (resched IPI : Pace n (Sent n)).next m s k v m') (c : Fin n)
    (hne : ¬ (c = k ∧ (s.cpu k).pc = 83)) (h : m c ≠ none) : m' c ≠ none := by
  rcases hmc : m c with _ | t
  · exact absurd hmc h
  · obtain ⟨t', ht', -⟩ := (hnx c hne).1 t hmc
    rw [ht']; simp

/-- The destination a pusher chose is a CPU's index: whole3's wake-list
invariant (whole3_w.lean, `WC.dlt`), read across the refinement. -/
theorem dlt_reach {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) c)
    (k : Fin n) (hp : (c.cpu k).pc = 78) : (c.cpu k).l "d" < 4 := by
  obtain ⟨a, ha, he⟩ := refines hr
  obtain ⟨Q, L, hG⟩ := Whole3.good_reach hn ha
  have := (hG.jw.cpu k).dlt (Or.inr (by rw [pc_eq he k, hp]; decide))
  rwa [local_eq he k "d" (by decide)] at this

/-- What the three step lemmas below use of a reachable state: stated
apart so that the loop with lenders beside it
(scheduler/whole4_jz.lean), which has the three by another route,
uses the same lemmas. -/
structure KFacts (s : Sys n) : Prop where
  ids : ∀ k : Fin n, (s.cpu k).id = k.val
  dlt : ∀ k : Fin n, (s.cpu k).pc = 78 → (s.cpu k).l "d" < 4
  land : ∀ (k : Fin n) (v : Nat), (s.cpu k).pc = 231 → ((step prog s k v).cpu k).pc = 232

/-- A step of another CPU. -/
theorem ki_other_of (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (k : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s k v m') (c : Fin n) (hck : c ≠ k)
    (h : KI m s c) : KI m' (step prog s k v) c := by
  have hid := hF.ids k
  have hcl := c.isLt
  have hkl := k.isLt
  have hN : Scheduler.Loop.NCPU = 4 := rfl
  have hv : c.val ≠ k.val := fun e => hck (Fin.ext e)
  have hne : ¬ (c = k ∧ (s.cpu k).pc = 83) := fun hh => hck hh.1
  have hc : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v hck
  have hdl : (s.cpu k).pc = 78 → (s.cpu k).l "d" < 4 := fun hp => hF.dlt k hp
  have h1 : (step prog s k v).g "whead" c.val = s.g "whead" c.val ∨ m' c ≠ none := by
    rcases whead_step (s := s) k v c.val hid with e | hp | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr ((hnx c hne).2.1 hp)
    · omega
    · exact absurd e hv
    · omega
  have h2 : (step prog s k v).g "whead" (c.val + 8) = s.g "whead" (c.val + 8) := by
    rcases whead_step (s := s) k v (c.val + 8) hid with e | hp | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact e
    · have := hdl hp.1; have := hp.2; omega
    · omega
    · omega
    · omega
  refine ⟨fun hcov hl => ?_, fun hp hw hl => ?_, fun hp => ?_⟩
  · rw [hc] at hcov
    rcases h1 with e | e
    · rw [e, h2] at hl; exact sent_keep hnx c hne (h.out hcov hl)
    · exact e
  · rw [hc] at hp hw
    rcases h1 with e | e
    · rw [e] at hl; exact sent_keep hnx c hne (h.took hp hw hl)
    · exact e
  · rw [hc] at hp ⊢
    rw [h2]; exact h.left hp

/-- A step of the CPU itself that starts and ends outside its drain
(but for ending at the pass's entry). -/
theorem ki_out_of {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (c : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s c v m')
    (hp : (s.cpu c).pc < 83 ∨ 140 < (s.cpu c).pc)
    (hp' : ¬ covered ((step prog s c v).cpu c)) (h : KI m s c) : KI m' (step prog s c v) c := by
  have hid := hF.ids c
  have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
  have hcov : ¬ covered (s.cpu c) := fun hh => by unfold covered at hh; omega
  have hdl : (s.cpu c).pc = 78 → (s.cpu c).l "d" < 4 := fun hq => hF.dlt c hq
  have hcl := c.isLt
  have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val ∨ m' c ≠ none := by
    rcases whead_step (s := s) c v c.val hid with e | hq | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩
    · exact Or.inl e
    · exact Or.inr ((hnx c hne).2.1 hq)
    · omega
    · omega
    · omega
  have h2 : (step prog s c v).g "whead" (c.val + 8) = s.g "whead" (c.val + 8) := by
    rcases whead_step (s := s) c v (c.val + 8) hid with e | hq | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩
    · exact e
    · have := hdl hq.1; have := hq.2
      have hN : Scheduler.Loop.NCPU = 4 := rfl
      omega
    · omega
    · omega
    · omega
  refine ⟨fun _ hl => ?_, fun hq => ?_, fun hq => ?_⟩
  · rcases h1 with e | e
    · rw [e, h2] at hl; exact sent_keep hnx c hne (h.out hcov hl)
    · exact e
  · exact absurd ⟨by omega, hq.2⟩ hp'
  · exact absurd ⟨by omega, by omega⟩ hp'

/-- A step of the CPU itself. -/
theorem ki_own_of {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (c : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s c v m') (hlt : (s.cpu c).pc < 299)
    (h : KI m s c) : KI m' (step prog s c v) c := by
  have hid := hF.ids c
  rcases coverDr _ hlt with hm | hp | hp | hp | hp | hp | hp | hp | hp
  · -- by the table
    obtain ⟨ins, hins, hchk⟩ := allAt_mem tblDr hm
    simp only [chkDr, Bool.and_eq_true] at hchk
    obtain ⟨hpl, hrest⟩ := hchk
    have hpc := step_pc_succs (v := v) hins hpl
    by_cases hin : 86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 137
    · have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
        rw [e] at hpl; simp [Instr.plain] at hpl
      have hcnd : decide (86 ≤ (s.cpu c).pc) = true ∧ decide ((s.cpu c).pc ≤ 137) = true := by
        simp only [decide_eq_true_eq]; exact hin
      simp only [hcnd, and_self, ↓reduceIte] at hrest
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
        ne_eq] at hrest
      have hq := hrest.1 _ hpc
      have hwr := step_keeps_local prog s c v hins hsw hrest.2
      have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
      have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val := by
        rcases whead_step (s := s) c v c.val hid with e | hq' | ⟨hq', -, -⟩ | ⟨hq', -, -⟩ | ⟨hq', -, -⟩
        · exact e
        · have := hq'.1; omega
        · omega
        · omega
        · omega
      refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun hq' => by omega⟩
      rw [hwr] at hw
      rw [h1] at hl
      exact sent_keep hnx c hne (h.took ⟨hin.1, by omega⟩ hw hl)
    · have hout := drPcs_out _ hm hin
      have hcnd : ¬ (decide (86 ≤ (s.cpu c).pc) = true ∧
          decide ((s.cpu c).pc ≤ 137) = true) := by
        simp only [decide_eq_true_eq]; exact hin
      simp only [hcnd, ↓reduceIte] at hrest
      simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hrest
      have hq := hrest _ hpc
      exact ki_out_of hF c v hnx hout (fun hcov => by unfold covered at hcov; omega) h
  · -- 28: the context's preparation
    have : ((step prog s c v).cpu c).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ki_out_of hF c v hnx (by omega) (fun hcov => by unfold covered at hcov; omega) h
  · -- 231: the switch
    have := hF.land c v hp
    exact ki_out_of hF c v hnx (by omega) (fun hcov => by unfold covered at hcov; omega) h
  · -- 83: the pass's entry; the clock may stop
    have hpc : ((step prog s c v).cpu c).pc = 84 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun hq => by omega, fun hq => by omega⟩
  · -- 84: a remainder found, or not
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    by_cases hw : (s.cpu c).l "wr" = 0
    · have hpc : ((step prog s c v).cpu c).pc = 85 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hw]
      exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun hq => by omega, fun hq => by omega⟩
    · have hpc : ((step prog s c v).cpu c).pc = 87 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hw]
      have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
        step_simp hp prog_eq with [progL]; simp [upd_apply]
      exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw' => absurd (hwr ▸ hw') hw,
        fun hq => by omega⟩
  · -- 85: the list taken
    have hpc : ((step prog s c v).cpu c).pc = 86 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have h0 : (step prog s c v).g "whead" c.val = 0 := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ _ hl => absurd h0 hl,
      fun hq => by omega⟩
  · -- 138: the remainder left
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hpc : ((step prog s c v).cpu c).pc = 139 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hwc : ((step prog s c v).cpu c).l "wc" = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    have h2 : (step prog s c v).g "whead" (c.val + 8) = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun _ => ?_⟩
    · rw [hwr] at hw; rw [h1] at hl
      exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hw hl)
    · rw [h2, hwc]
  · -- 139: the test for another pass
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hg : (step prog s c v).g = s.g := by
      step_simp hp prog_eq with [progL]
    have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hwc : ((step prog s c v).cpu c).l "wc" = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hl0 := h.left (Or.inl hp)
    by_cases hz : (s.cpu c).l "wc" = 0 ∧ (s.cpu c).l "wr" = 0
    · have hpc : ((step prog s c v).cpu c).pc = 142 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hz.1, hz.2]
      refine ⟨fun _ hl => ?_, fun hq => by omega, fun hq => by omega⟩
      rw [hg] at hl
      rcases hl with hl | hl
      · exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hz.2 hl)
      · rw [hl0] at hl; exact absurd hz.1 hl
    · have hpc : ((step prog s c v).cpu c).pc = 140 := by
        step_simp hp prog_eq with [progL]
        by_cases a : (s.cpu c).l "wc" = 0 <;> by_cases b : (s.cpu c).l "wr" = 0 <;>
          simp_all [upd_apply]
      refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun _ => ?_⟩
      · rw [hwr] at hw; rw [hg] at hl
        exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hw hl)
      · rw [hg, hwc]; exact hl0
  · -- 140: the call for another pass starts the clock
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hpc : ((step prog s c v).cpu c).pc = 141 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun _ _ => (hnx c hne).2.2 rfl hp, fun hq => by omega, fun hq => by omega⟩

theorem kfacts_reach (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) : KFacts s :=
  ⟨id_reach hr, fun k hp => dlt_reach hn hr k hp, (link_reach hn hr).land⟩

/-- A step of another CPU, of the loop alone. -/
theorem ki_other (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m m' : Sent n}
    (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s k v m') (c : Fin n) (hck : c ≠ k)
    (h : KI m s c) : KI m' (step prog s k v) c :=
  ki_other_of hn (kfacts_reach hn hr) k v hnx c hck h

/-- A step of the CPU itself, of the loop alone. -/
theorem ki_own (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m m' : Sent n}
    (hr : Reach prog (init n) s) (c : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s c v m') (hlt : (s.cpu c).pc < 299)
    (h : KI m s c) : KI m' (step prog s c v) c :=
  ki_own_of (kfacts_reach hn hr) c v hnx hlt h

/-- The clock's account holds of every CPU on every schedule the
discipline allows from no clock running. -/
theorem ki_reach (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m : Sent n}
    (h : PReach prog (resched IPI) (fun _ => none) (init n) m s) (c : Fin n) : KI m s c := by
  induction h with
  | refl =>
    exact ⟨fun _ hl => by simp [init] at hl, fun hp => by simp [init] at hp,
      fun hp => by simp [init] at hp⟩
  | @next m m' s k v hr _ hnx ih =>
    by_cases hck : c = k
    · subst hck
      by_cases hlt : (s.cpu c).pc < 299
      · exact ki_own hn hr.reach c v hnx hlt ih
      · have hnone : prog[(s.cpu c).pc]? = none := by
          apply List.getElem?_eq_none; rw [prog_length]; omega
        have e : step prog s c v = s := by simp only [step, hnone]
        have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
        rw [e]
        exact ⟨fun hc hl => sent_keep hnx c hne (ih.out hc hl),
          fun hp => by omega, fun hp => by omega⟩
    · exact ki_other hn hr.reach k v hnx c hck ih

/-- **While a CPU has a thread on its wake list or left over as its
remainder, its clock is running or it is inside its drain**, on every
schedule the discipline allows from no clock running. -/
theorem listed_sent (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m : Sent n}
    (h : PReach prog (resched IPI) (fun _ => none) (init n) m s) (c : Fin n)
    (hl : s.g "whead" c.val ≠ 0 ∨ s.g "whead" (c.val + 8) ≠ 0) :
    m c ≠ none ∨ covered (s.cpu c) := by
  by_cases hc : covered (s.cpu c)
  · exact Or.inr hc
  · exact Or.inl ((ki_reach hn h c).out hc hl)

/-! ## The ranking -/

/-- loop_irq's ranking, against the clock a push started. -/
def IMeas (IPI : Nat) (d : Fin n) (m : Sent n) (s : Sys n) (r : Nat) : Prop :=
  ∃ t, m d = some t ∧ EMeas IPI d t s r

theorem ipi_ranked (hn : n ≤ Scheduler.Loop.NCPU) (IPI : Nat) (m0 : Sent n) (d : Fin n) :
    PRanked prog (resched IPI) m0 (init n) (Out d) (Aw d) (IMeas IPI d) where
  pos := fun hr _ hm => by
    obtain ⟨t, -, hE⟩ := hm
    exact emeas_pos hE
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    obtain ⟨t, ht, hE⟩ := hm
    have hne : ¬ (d = k ∧ (s.cpu k).pc = 83) := fun h => by
      obtain ⟨hdk, h79⟩ := h
      subst hdk
      exact hP h79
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

/-- **A listed thread's CPU comes to its next pass.** A CPU with a
thread on its wake list or left as its remainder, outside its drain,
is at its next pass's entry within the same bound. -/
theorem listed_enter_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {IPI : Nat} {m : Sent n}
    (hr : PReach prog (resched IPI) (fun _ => none) (init n) m s)
    (hl : s.g "whead" d.val ≠ 0 ∨ s.g "whead" (d.val + 8) ≠ 0) (hc : ¬ covered (s.cpu d))
    {σ : Trace n} {c : Nat} (hd : Paced prog (resched IPI) m s σ)
    (ha : Awaited prog (Out d) (Aw d) s σ c) : c ≤ SCHED_MAX n + IPI + WORK n + 1 := by
  rcases ht : m d with _ | t
  · exact absurd ht ((listed_sent hn hr d hl).resolve_right hc)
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

/-- info: 'Scheduler.Whole4.listed_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_sent

/-- info: 'Scheduler.Whole4.wake_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_enter_bounded

/-- info: 'Scheduler.Whole4.listed_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_enter_bounded

/-- info: 'Scheduler.Whole4.wake_enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_enter_fair

end Scheduler.Whole4
