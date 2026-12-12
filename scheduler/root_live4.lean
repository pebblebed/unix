-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_irq4
import scheduler.whole4_thm
import scheduler.whole4_limit

/-!
# scheduler/root_live4.lean

The root liveness guarantee (scheduler/INVARIANTS.md, "Liveness") of
the program the kernel runs (PLAN.md, G8p, Part 2, L3):
scheduler/root_live3.lean's statements and proofs over scheduler/
whole4.lean's program, the loop whose enqueue reads the thread's level
under the queue's lock, at that program's pcs (scheduler/
whole4_renum.py is the map, and whole4_shift.py the one for the
limit's fifteen instructions), in `Scheduler.Whole4`, RESTATED for
the pick limited by level (Linear PEB-726). A run queue with a thread
on it that the CPU's running thread yields to is not left so, its CPU
claiming nothing, for longer than a bound, on the schedules the tick
allows (scheduler/loop_irq4.lean).

The statement. `Due d q s`: one of queue `q`'s four lists is not
empty at a level the thread CPU `d` runs yields to
(scheduler/whole4_limit.lean, `Yields`): any level, if `d` runs its
idle thread; else that thread's own level, by its base and its
lending counts as they stand, or a better one. `Claimed d s`: CPU `d`
is past its pick's compare-and-swap with a thread in hand; the thread
is then RUNNING and `d`'s to switch to (`claimed_running`). The goal
pending is `Starved d q`: `q` is due and `d` has claimed nothing, for
`q` either of `d`'s queues (`qOf d pin`: its pinned queue or its
stealable one).

So: the CPU claims, or every thread on its queues is of a level
strictly worse than its running thread's. That is a little more than
"the running thread is of a level at least as good as every queued
one": a queued thread of the running thread's OWN level is claimed
too, which is the round among equals. What is given up against the
statement before the limit: a queue that holds only worse threads may
stay so for as long as the running thread stays runnable. A pass a
thread enters to block picks without limit (`limit_is`), but the
statement does not say so of it: while the thread is still the CPU's
running one its level counts.

* `claim_bounded`: from any state, while the goal is pending the CPUs
  `d` waits on take at most `LIVE_MAX n TS = 2 * SCHED_MAX n + TS +
  WORK n + 1` steps.
* `claim_from_work`: from a state outside `schedule`, at most `TS +
  WORK n + 1 + SCHED_MAX n`. `claim_in_pass`: from a pass that has
  the queue's round ahead, `SCHED_MAX n`.
* `claim_fair`: under a scheduler that moves every CPU in every `F`
  steps, within `F * LIVE_MAX n TS` steps of all CPUs.
* `pick_best`: at its pop the pick holds the head of a list of its
  queue with every better level of that queue empty, the lists read
  under the queue's lock. Not "the oldest thread", and not "the best
  by lent level": see the theorem.
* `pick_within`: that list's level is within the pass's limit, `lw`.
  `pick_none`: a pick that takes nothing found the lists at the
  levels 0 to `lw` empty. With `limit_is`, which says what `lw` is:
  a thread that stays runnable gives its CPU to a thread of its own
  level or a better one, and to no other.

The discipline is the tick's with an online count of at least 1
(`sched TS`: the choice at pc 157), as root_live3.lean says and why.

How it is proved: as there. `MeOK`, `PickOK` and `ScanOK` are
invariants of this program, by its own listing. What root_live3 read
off whole3's queue invariant (the enqueue's FIFO index inside its
section; what the pick's scan has in its locals) is read here across
scheduler/whole4_r.lean's refinement, at this program's pcs
(`QFacts`, `qfacts_reach`): they are facts of kept locals and of the
heads, which the map keeps. That two lock sections are of different
queues is this program's own ticket invariant (whole4_thm.lean,
`lock_exclusive`). The ranking is whole4_live's `mu` in a pass that
has the queue's round ahead, and elsewhere the way round to the next
one: loop_irq4's ranking to the drain plus a whole pass.

Not here, as there: which CPU, which thread, the switch itself. Read,
not proved: the discipline, and that `smp_online()` is at least 1.
-/

set_option warningAsError true
-- The listing is 299 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n}

/-! ## Tables over the listing, and what is read across the refinement -/

/-- `f` holds of the instruction at each of the pcs. -/
def allAt (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match prog[p]? with
    | some i => f p i
    | none => false

theorem allAt_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAt f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, prog[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  revert this
  cases prog[p]? with
  | none => simp
  | some i => exact fun hf => ⟨i, rfl, hf⟩

/-- The scan has found `next` at the head of FIFO `pi`. -/
def found (g : Store) (c : Cpu) : Prop :=
  c.l "next" ≠ 0 ∧ c.l "pp" = 4 ∧ c.l "lvl" < 4 ∧ c.l "pi" = c.l "q" * 4 + c.l "lvl" ∧
  g "qhead" (c.l "pi") = c.l "next"

/-- Inside the lock section of the queue FIFO `i` belongs to. -/
def crIdx (c : Cpu) (i : Nat) : Prop := inSec c.pc ∧ ∃ j, j < 4 ∧ i = lq c * 4 + j

/-- What the pick's and the enqueue's locals hold inside a section:
whole3's queue invariant (whole3_j.lean, `QC`), at this program's pcs. -/
structure QFacts (s : Sys n) : Prop where
  cr_ei : ∀ k, ((61 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 73) ∨
      (121 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 133) ∨
      (273 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 285)) → crIdx (s.cpu k) ((s.cpu k).l "ei")
  /-- At the scan's first test `next` may be what the pass left in it:
  Whole3's instruction before the scan chooses its limit and clears
  nothing (Linear PEB-726), and the scan loads `next` at level 0. -/
  scan : ∀ k, ((s.cpu k).pc = 177 ∨ (s.cpu k).pc = 185 ∨ (s.cpu k).pc = 186) →
    ((s.cpu k).l "next" = 0 ∨ found s.g (s.cpu k)) ∨
      ((s.cpu k).pc = 177 ∧ (s.cpu k).l "pp" = 0)
  piEq : ∀ k, ((s.cpu k).pc = 179 ∨ (s.cpu k).pc = 180 ∨ (s.cpu k).pc = 181 ∨
      (s.cpu k).pc = 182) → (s.cpu k).l "pi" = (s.cpu k).l "q" * 4 + (s.cpu k).l "pp"
  hdEq : ∀ k, ((s.cpu k).pc = 180 ∨ (s.cpu k).pc = 181 ∨ (s.cpu k).pc = 182) →
    s.g "qhead" ((s.cpu k).l "pi") = (s.cpu k).l "next"
  nz : ∀ k, ((s.cpu k).pc = 181 ∨ (s.cpu k).pc = 182 ∨ (s.cpu k).pc = 183 ∨
      (187 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 193) ∨ (s.cpu k).pc = 195) → (s.cpu k).l "next" ≠ 0
  z : ∀ k, (s.cpu k).pc = 184 → (s.cpu k).l "next" = 0
  lv : ∀ k, (s.cpu k).pc = 182 → (s.cpu k).l "lvl" = (s.cpu k).l "pp"
  fnd : ∀ k, ((s.cpu k).pc = 183 ∨ (s.cpu k).pc = 187 ∨ (s.cpu k).pc = 188) →
    found s.g (s.cpu k)

private def PhiQ (p : Nat) : Prop :=
  ((175 ≤ p ∧ p ≤ 198) → phi p = p - 39) ∧
  ((61 ≤ p ∧ p ≤ 73) → 47 ≤ phi p ∧ phi p ≤ 60) ∧
  ((121 ≤ p ∧ p ≤ 133) → 96 ≤ phi p ∧ phi p ≤ 109) ∧
  ((273 ≤ p ∧ p ≤ 285) → 222 ≤ phi p ∧ phi p ≤ 235)

private instance (p : Nat) : Decidable (PhiQ p) := by unfold PhiQ; infer_instance

private theorem phi_q_tbl : ∀ p : Fin 299, PhiQ p.val := by decide +kernel

private theorem phi_q (p : Nat) : PhiQ p := by
  by_cases h : p < 299
  · exact phi_q_tbl ⟨p, h⟩
  · unfold PhiQ; omega

theorem qfacts_reach {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) c) :
    QFacts c := by
  obtain ⟨a, ha, he⟩ := refines hr
  obtain ⟨Q, L, hG⟩ := Whole3.good_reach hn ha
  have hh : a.g "qhead" = c.g "qhead" := word_eq he "qhead" (by decide)
  have lnext : ∀ k, (a.cpu k).l "next" = (c.cpu k).l "next" := fun k =>
    local_eq he k "next" (by decide)
  have lpp : ∀ k, (a.cpu k).l "pp" = (c.cpu k).l "pp" := fun k => local_eq he k "pp" (by decide)
  have llvl : ∀ k, (a.cpu k).l "lvl" = (c.cpu k).l "lvl" := fun k =>
    local_eq he k "lvl" (by decide)
  have lpi : ∀ k, (a.cpu k).l "pi" = (c.cpu k).l "pi" := fun k => local_eq he k "pi" (by decide)
  have lq' : ∀ k, (a.cpu k).l "q" = (c.cpu k).l "q" := fun k => local_eq he k "q" (by decide)
  have lei : ∀ k, (a.cpu k).l "ei" = (c.cpu k).l "ei" := fun k => local_eq he k "ei" (by decide)
  have leq : ∀ k, (a.cpu k).l "eq" = (c.cpu k).l "eq" := fun k => local_eq he k "eq" (by decide)
  have hfound : ∀ k, Whole3.found a.g (a.cpu k) → found c.g (c.cpu k) := by
    intro k hf
    unfold Whole3.found at hf
    rw [hh, lnext k, lpp k, llvl k, lpi k, lq' k] at hf
    exact hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h
    have hq := hG.jq.cpu k
    have hpa : (47 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 60) ∨
        (96 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 109) ∨
        (222 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 235) := by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega
    have hep := hq.ep (by omega)
    have hei := hq.ei (by omega)
    refine ⟨by unfold inSec; omega, (a.cpu k).l "ep", hep, ?_⟩
    have e : lq (c.cpu k) = (c.cpu k).l "eq" := by
      unfold lq; rw [ite_eq_right (by omega)]
    rw [e, ← lei k, ← leq k]; exact hei
  · intro k h
    have := (hG.jq.cpu k).scan (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rcases this with (h0 | hf) | hz
    · exact Or.inl (Or.inl (by rw [← lnext k]; exact h0))
    · exact Or.inl (Or.inr (hfound k hf))
    · refine Or.inr ⟨?_, by rw [← lpp k]; exact hz.2⟩
      have h1 := hz.1
      rw [pc_eq he k] at h1
      have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega
  · intro k h
    have := (hG.jq.cpu k).piEq (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rwa [lpi k, lq' k, lpp k] at this
  · intro k h
    have := (hG.jq.cpu k).hdEq (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rwa [hh, lpi k, lnext k] at this
  · intro k h
    have := (hG.jq.cpu k).nz (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rwa [lnext k] at this
  · intro k h
    have := (hG.jq.cpu k).z (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rwa [lnext k] at this
  · intro k h
    have := (hG.jq.cpu k).lv (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega)
    rwa [llvl k, lpp k] at this
  · intro k h
    exact hfound k ((hG.jq.cpu k).fnd (by
      rw [pc_eq he k]; have := phi_q (c.cpu k).pc; unfold PhiQ at this; omega))

/-- The scan's find is a FIFO of the queue whose section it is in. -/
theorem found.cr {g : Store} {c : Cpu} (h : found g c) (hp : 175 ≤ c.pc ∧ c.pc ≤ 197) :
    crIdx c (c.l "pi") := by
  refine ⟨by unfold inSec; omega, c.l "lvl", h.2.2.1, ?_⟩
  have e : lq c = c.l "q" := by unfold lq; rw [ite_eq_left (by omega)]
  rw [e]; exact h.2.2.2.1

/-- Two CPUs inside lock sections are at different FIFOs. -/
theorem cr_ne (hr : Reach prog (init n) s) {c k : Fin n} (hck : c ≠ k) {i i' : Nat}
    (hc : crIdx (s.cpu c) i) (hk : crIdx (s.cpu k) i') : i ≠ i' := by
  obtain ⟨hci, j, hj, rfl⟩ := hc
  obtain ⟨hki, j', hj', rfl⟩ := hk
  intro e
  exact hck (lock_exclusive hr c k hci hki (by omega))


/-! ## The discipline -/

/-- The tick, and an online count of at least 1: `smp_online()` counts
the CPU that asks. -/
def sched (TS : Nat) : Pace n (Clock n) where
  ok m s k v := (tick TS : Pace n (Clock n)).ok m s k v ∧ ((s.cpu k).pc = 157 → 1 ≤ v ∧ v < 5)
  next := (tick TS : Pace n (Clock n)).next

theorem sched_landmark : prog[157]? = some (.choose "nc" (.lit 5)) := by
  rw [prog_eq]; rfl

/-- The discipline stops no CPU. -/
theorem sched_total (TS : Nat) (m : Clock n) (s : Sys n) (k : Fin n) :
    ∃ v m', (sched TS : Pace n (Clock n)).ok m s k v ∧
      (sched TS : Pace n (Clock n)).next m s k v m' := by
  by_cases hp : (s.cpu k).pc = 157
  · exact ⟨2, fun c => m c + 1, ⟨fun _ _ => by decide, fun _ => by decide⟩,
      fun c => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩
  · exact ⟨0, fun c => m c + 1, ⟨fun _ _ => by decide, fun h => absurd h hp⟩,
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
def MeOK (c : Cpu) : Prop := (18 ≤ c.pc ∧ c.pc ≤ 231) → c.l "me" = c.id

def chkMe (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if 18 ≤ p ∧ p ≤ 230 then ins.def? != some "me"
   else (ins.succs p).all (fun q => !(decide (18 ≤ q) && decide (q ≤ 231))))

def mePcs : List Nat := (List.range 299).filter (fun p => p != 17 && p != 28 && p != 231)

set_option maxRecDepth 100000 in
theorem tblMe : allAt chkMe mePcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverMe : ∀ p, p < 299 → p ∈ mePcs ∨ p = 17 ∨ p = 28 ∨ p = 231 := by decide +kernel

theorem me_step (hL : LinkFacts s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 299) (h : MeOK (s.cpu k)) : MeOK ((step prog s k v).cpu k) := by
  intro hr
  rw [step_id]
  rcases coverMe _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblMe hm
    simp only [chkMe, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    by_cases hin : 18 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 230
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
  · have := hL.land k v hp; omega

theorem me_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) :
    MeOK (s.cpu k) := by
  induction h with
  | refl => intro hr; simp [init] at hr
  | @next s j v hr ih =>
    by_cases hjk : k = j
    · subst hjk
      exact me_step (link_reach hn hr) k v (pc_lt hn hr k) ih
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-! ## The pick loop's locals -/

/-- What the rounds of the pick keep in the locals: at least two
rounds, the pinned queue in the first and the CPU's own in the second. -/
structure PickOK (c : Cpu) : Prop where
  nc   : (158 ≤ c.pc ∧ c.pc ≤ 160) → 1 ≤ c.l "nc"
  lim  : (159 ≤ c.pc ∧ c.pc ≤ 206) → 2 ≤ c.l "lim"
  nx0  : (163 ≤ c.pc ∧ c.pc ≤ 165) → c.l "next" = 0
  q0   : (164 ≤ c.pc ∧ c.pc ≤ 200) → (c.pc ≤ 165 ∨ c.l "rnd" = 0) → c.l "q" = c.id + 8
  q1   : ((166 ≤ c.pc ∧ c.pc ≤ 200) ∨ c.pc = 203 ∨ c.pc = 206) → c.l "rnd" = 1 → c.l "q" = c.id
  rp   : (201 ≤ c.pc ∧ c.pc ≤ 206) → 1 ≤ c.l "rnd"
  r202 : c.pc = 202 → c.l "rnd" = 1
  r204 : (c.pc = 204 ∨ c.pc = 205) → c.l "rnd" ≠ 1

/-- Inside the pick's body the rounds' locals are not assigned; outside
the loop no step lands in it but its first. -/
def chkPick (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if 168 ≤ p ∧ p ≤ 199 then
     ins.def? != some "q" && ins.def? != some "rnd" && ins.def? != some "lim" &&
     (ins.succs p).all (fun q => decide (168 ≤ q) && decide (q ≤ 200))
   else (ins.succs p).all (fun q => !(decide (158 ≤ q) && decide (q ≤ 206))))

def pickPcs : List Nat :=
  (List.range 299).filter (fun p => (p < 157 || 167 < p) && (p < 200 || 206 < p) && p != 28 && p != 231)

set_option maxRecDepth 100000 in
theorem tblPick : allAt chkPick pickPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverPick : ∀ p, p < 299 →
    p ∈ pickPcs ∨ (157 ≤ p ∧ p ≤ 167) ∨ (200 ≤ p ∧ p ≤ 206) ∨ p = 28 ∨ p = 231 := by
  decide +kernel

theorem PickOK.out {c : Cpu} (h : ¬ (158 ≤ c.pc ∧ c.pc ≤ 206)) : PickOK c :=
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

theorem pick_step (hL : LinkFacts s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 299) (hme : MeOK (s.cpu k))
    (hv : (s.cpu k).pc = 157 → 1 ≤ v ∧ v < 5) (h : PickOK (s.cpu k)) :
    PickOK ((step prog s k v).cpu k) := by
  rcases coverPick _ hlt with hm | hr | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblPick hm
    simp only [chkPick, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    have hpc := step_pc_succs (v := v) hins hchk.1
    by_cases hin : 168 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 199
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
  · pc_cases (s.cpu k).pc : 157 .. 168 with hp
    · omega
    · have hv' := hv hp   -- 157
      have hv2 := hv'.2
      pk2_k hp
    · pk2_k hp   -- 158
    · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 159
      · pk2_k hp
      · pk2_k hp
    · pk2_k hp   -- 160
    · pk2_k hp   -- 161
    · pk2_k hp   -- 162
    · have hm6 := hme (by omega)   -- 163
      pk2_k hp
    · pk2_k hp   -- 164
    · pk2_k hp   -- 165
    · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- 166
      · pk2_k hp
      · have : ((step prog s k v).cpu k).pc = 207 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
        exact PickOK.out (by omega)
    · by_cases hc : (s.cpu k).l "next" = 0   -- 167
      · pk2_k hp
      · pk2_k hp
    · omega
  · pc_cases (s.cpu k).pc : 200 .. 207 with hp
    · omega
    · pk2_k hp   -- 200
    · by_cases hc : (s.cpu k).l "rnd" = 1   -- 201
      · pk2_k hp
      · pk2_k hp
    · have hm6 := hme (by omega)   -- 202
      pk2_k hp
    · pk2_k hp   -- 203
    · pk2_k hp   -- 204
    · pk2_k hp   -- 205
    · pk2_k hp   -- 206
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact PickOK.out (by omega)
  · have := hL.land k v hp
    exact PickOK.out (by omega)

/-- The loop's locals, on every schedule the discipline allows. -/
theorem pick_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {m0 m : Clock n}
    (h : PReach prog (sched TS) m0 (init n) m s) (k : Fin n) : PickOK (s.cpu k) := by
  induction h with
  | refl => exact PickOK.out (by simp [init])
  | @next m m' s j v hr hok _ ih =>
    by_cases hjk : k = j
    · subst hjk
      exact pick_step (link_reach hn hr.reach) k v (pc_lt hn hr.reach k) (me_reach hn hr.reach k)
        hok.2 ih
    · rw [step_cpu_other prog s j k v hjk]; exact ih

/-! ## What the scan has found empty

The pick reads its queue's four heads under the queue's lock. `low`
is how many of the levels, from the best, it has read as empty; they
stay empty while it holds the lock, since whoever writes a head holds
its queue's lock. -/

/-- The levels read as empty, from level 0. -/
def low (c : Cpu) : Nat :=
  if c.pc = 178 ∨ c.pc = 179 ∨ c.pc = 180 ∨ c.pc = 181 ∨ c.pc = 182 then c.l "pp"
  else if c.pc = 184 then c.l "pp" + 1
  else if c.pc = 177 ∨ c.pc = 185 then (if c.l "next" = 0 then c.l "pp" else c.l "lvl")
  else if c.pc = 186 then (if c.l "next" = 0 then min 4 (c.l "lw" + 1) else c.l "lvl")
  else if c.pc = 194 then (if c.l "next" = 0 then min 4 (c.l "lw" + 1) else 0)
  else if c.pc = 183 ∨ c.pc = 187 ∨ c.pc = 188 then c.l "lvl"
  else 0

structure ScanOK (g : Store) (c : Cpu) : Prop where
  emp : ∀ j, j < 4 → j < low c → g "qhead" (c.l "q" * 4 + j) = 0
  p0  : c.pc = 176 → c.l "pp" = 0

theorem low_out {c : Cpu} (h : ¬ (177 ≤ c.pc ∧ c.pc ≤ 194)) : low c = 0 := by
  unfold low
  simp only [show ¬ (c.pc = 178 ∨ c.pc = 179 ∨ c.pc = 180 ∨ c.pc = 181 ∨ c.pc = 182) from by omega,
    show ¬ c.pc = 184 from by omega, show ¬ (c.pc = 177 ∨ c.pc = 185) from by omega,
    show ¬ c.pc = 186 from by omega, show ¬ c.pc = 194 from by omega,
    show ¬ (c.pc = 183 ∨ c.pc = 187 ∨ c.pc = 188) from by omega, ↓reduceIte]

theorem ScanOK.out {g : Store} {c : Cpu} (h : ¬ (176 ≤ c.pc ∧ c.pc ≤ 194)) : ScanOK g c :=
  ⟨fun j _ hj => by rw [low_out (by omega)] at hj; omega, fun _ => by omega⟩

/-- A step that writes no head. -/
def chkQh (_p : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "qhead"
  | none => true

def qhPcs : List Nat :=
  (List.range 299).filter (fun p => p != 65 && p != 125 && p != 188 && p != 277)

set_option maxRecDepth 100000 in
theorem tblQh : allAt chkQh qhPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverQh : ∀ p, p < 299 → p ∈ qhPcs ∨ p = 65 ∨ p = 125 ∨ p = 188 ∨ p = 277 := by
  decide +kernel

/-- A head is written only by a CPU inside its queue's lock section. -/
theorem qhead_frame (hQ : QFacts s) (k : Fin n) (v : Nat) (i : Nat)
    (hi : ∀ i', crIdx (s.cpu k) i' → i ≠ i') :
    (step prog s k v).g "qhead" i = s.g "qhead" i := by
  by_cases hlt : (s.cpu k).pc < 299
  · rcases coverQh _ hlt with hm | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblQh hm
      refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
      simp only [chkQh, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · have hne := hi _ (hQ.cr_ei k (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hQ.cr_ei k (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ ((hQ.fnd k (by omega)).cr (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hQ.cr_ei k (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]

/-- Outside the scan no step lands in it. -/
def chkScan (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => !(decide (176 ≤ q) && decide (q ≤ 194)))

def scanPcs : List Nat :=
  (List.range 299).filter (fun p => (p < 175 || 194 < p) && p != 28 && p != 231)

set_option maxRecDepth 100000 in
theorem tblScan : allAt chkScan scanPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverScan : ∀ p, p < 299 → p ∈ scanPcs ∨ (175 ≤ p ∧ p ≤ 194) ∨ p = 28 ∨ p = 231 := by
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
theorem scan_own (hL : LinkFacts s) (hQ : QFacts s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 299) (h : ScanOK s.g (s.cpu k)) :
    ScanOK (step prog s k v).g ((step prog s k v).cpu k) := by
  rcases coverScan _ hlt with hm | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblScan hm
    simp only [chkScan, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    exact ScanOK.out (by omega)
  · pc_cases (s.cpu k).pc : 175 .. 195 with hp
    · omega
    · step_simp hp prog_eq with [progL]   -- 175
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun _ => by simp [upd_apply]⟩
    · have h0 := h.p0 hp   -- 176
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h0] at hj, fun h1 => by simp [hp] at h1⟩
    · have hs := hQ.scan k (Or.inl hp)   -- 177
      have he := h.emp
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "pp" < 4
      · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
        · -- on: nothing found yet, or the scan's first test
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            rcases hs with (h1 | h1) | h1
            · have := he j hj4; simp [h1] at this; exact this hjl
            · have := h1.2.1; omega
            · have := h1.2; omega
          · simp [upd_apply, hp, hc, hw]
        · -- out at the limit: the levels read are those up to it
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            have := he j hj4
            by_cases hn0 : (s.cpu k).l "next" = 0
            · simp [hn0] at this hjl; exact this (by omega)
            · simp [hn0] at this hjl; exact this hjl
          · simp [upd_apply, hp, hc, hw]
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4
          by_cases hn0 : (s.cpu k).l "next" = 0
          · simp [hn0] at this hjl; exact this (by omega)
          · simp [hn0] at this hjl; exact this hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 178
    · sc2_k hp   -- 179
    · have h1 := hQ.piEq k (Or.inr (Or.inl hp))   -- 180
      have h2 := hQ.hdEq k (Or.inl hp)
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
    · sc2_k hp   -- 181
    · have h1 := hQ.lv k hp   -- 182
      sc2_k hp
    · have h1 := hQ.nz k (Or.inr (Or.inr (Or.inl hp)))   -- 183
      sc2_k hp
    · have h1 := hQ.z k hp   -- 184
      sc2_k hp
    · sc2_k hp   -- 185
    · have he := h.emp   -- 186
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
    · sc2_k hp   -- 187
    · step_simp hp prog_eq with [progL]   -- 188
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "nx" = 0   -- 189
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 190
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 191
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 192
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · have h1 := hQ.nz k (by omega)   -- 193
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h1] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "next" = 0   -- 194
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
  · have := hL.land k v hp
    exact ScanOK.out (by omega)

/-- Another CPU's step: it is not in this queue's lock section, so it
writes none of this queue's heads. -/
theorem scan_other (hr : Reach prog (init n) s) (hQ : QFacts s) (c k : Fin n) (hck : c ≠ k)
    (v : Nat)
    (h : ScanOK s.g (s.cpu c)) : ScanOK (step prog s k v).g (s.cpu c) := by
  refine ⟨fun j hj4 hjl => ?_, h.p0⟩
  have hpc : 177 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 194 := by
    apply Classical.byContradiction
    intro hn
    rw [low_out hn] at hjl
    omega
  have hcr : crIdx (s.cpu c) ((s.cpu c).l "q" * 4 + j) := by
    refine ⟨by unfold inSec; omega, j, hj4, ?_⟩
    have e : lq (s.cpu c) = (s.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
    rw [e]
  rw [qhead_frame hQ k v _ (fun i' hk => cr_ne hr hck hcr hk)]
  exact h.emp j hj4 hjl

/-- **What the scan has read as empty is empty**, in every reachable
state, for as long as it holds the queue's lock. -/
theorem pick_scan_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (c : Fin n) :
    ScanOK s.g (s.cpu c) := by
  induction h with
  | refl => exact ScanOK.out (by simp [init])
  | @next s j v hr ih =>
    have hQ := qfacts_reach hn hr
    by_cases hjc : c = j
    · subst hjc
      exact scan_own (link_reach hn hr) hQ c v (pc_lt hn hr c) ih
    · rw [step_cpu_other prog s j c v hjc]
      exact scan_other hr hQ c j hjc v ih

/-! ## The level found is within the pass's limit -/

/-- The scan's level against the limit: the level under test, and the
level of the thread found. -/
structure LvOK (c : Cpu) : Prop where
  pp : (178 ≤ c.pc ∧ c.pc ≤ 181) → c.l "pp" ≤ c.l "lw"
  lv : ((c.pc = 182 ∨ c.pc = 183 ∨ c.pc = 187 ∨ c.pc = 188) ∨
        ((c.pc = 177 ∨ c.pc = 185 ∨ c.pc = 186) ∧ c.l "next" ≠ 0)) → c.l "lvl" ≤ c.l "lw"

theorem LvOK.out {c : Cpu} (h : ¬ (177 ≤ c.pc ∧ c.pc ≤ 188)) : LvOK c :=
  ⟨fun _ => by omega, fun _ => by omega⟩

set_option hygiene false in
/-- One step of the scan, the facts it needs in context. -/
macro "lv2_k " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             constructor <;> intro hh <;> simp [upd_apply, $hp:ident, *] at hh ⊢ <;> omega))

theorem lv_own (hL : LinkFacts s) (hQ : QFacts s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 299) (h : LvOK (s.cpu k)) : LvOK ((step prog s k v).cpu k) := by
  rcases coverScan _ hlt with hm | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblScan hm
    simp only [chkScan, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    exact LvOK.out (by omega)
  · have hpp := h.pp
    have hlv := h.lv
    pc_cases (s.cpu k).pc : 175 .. 195 with hp
    · omega
    · lv2_k hp   -- 175
    · lv2_k hp   -- 176
    · simp [hp] at hlv   -- 177
      by_cases hc : (s.cpu k).l "pp" < 4
      · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
        · lv2_k hp
        · lv2_k hp
      · lv2_k hp
    · simp [hp] at hpp; lv2_k hp   -- 178
    · simp [hp] at hpp; lv2_k hp   -- 179
    · simp [hp] at hpp   -- 180
      by_cases hc : (s.cpu k).l "next" = 0
      · lv2_k hp
      · lv2_k hp
    · simp [hp] at hpp; lv2_k hp   -- 181
    · simp [hp] at hlv; lv2_k hp   -- 182
    · simp [hp] at hlv; lv2_k hp   -- 183
    · have h1 := hQ.z k hp   -- 184
      lv2_k hp
    · simp [hp] at hlv; lv2_k hp   -- 185
    · simp [hp] at hlv   -- 186
      by_cases hc : (s.cpu k).l "next" = 0
      · lv2_k hp
      · lv2_k hp
    · simp [hp] at hlv; lv2_k hp   -- 187
    · lv2_k hp   -- 188
    · by_cases hc : (s.cpu k).l "nx" = 0   -- 189
      · lv2_k hp
      · lv2_k hp
    · lv2_k hp   -- 190
    · lv2_k hp   -- 191
    · lv2_k hp   -- 192
    · lv2_k hp   -- 193
    · by_cases hc : (s.cpu k).l "next" = 0   -- 194
      · lv2_k hp
      · lv2_k hp
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact LvOK.out (by omega)
  · have := hL.land k v hp
    exact LvOK.out (by omega)

/-- **The level a pick finds a thread at is within its pass's limit**,
in every reachable state. -/
theorem lv_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (c : Fin n) :
    LvOK (s.cpu c) := by
  induction h with
  | refl => exact LvOK.out (by simp [init])
  | @next s j v hr ih =>
    by_cases hjc : c = j
    · subst hjc
      exact lv_own (link_reach hn hr) (qfacts_reach hn hr) c v (pc_lt hn hr c) ih
    · rw [step_cpu_other prog s j c v hjc]
      exact ih

/-! ## The goal, and the pass that reaches it -/

/-- Run queue `q` has a thread on it: one of its four heads is not 0. -/
def Busy (q : Nat) (s : Sys n) : Prop := ∃ j, j < 4 ∧ s.g "qhead" (q * 4 + j) ≠ 0

/-- `d` has just claimed a thread: past the pick's compare-and-swap
with a thread in hand. -/
def Claimed (d : Fin n) (s : Sys n) : Prop := (s.cpu d).pc = 196 ∧ (s.cpu d).l "next" ≠ 0

/-- Run queue `q` has a thread CPU `d`'s running thread yields to: a
list of `q` is not empty at a level `Yields` allows
(scheduler/whole4_limit.lean): any level, if `d` runs its idle
thread; else the running thread's own level, by its base and its
lending counts as they stand, or a better one. -/
def Due (d : Fin n) (q : Nat) (s : Sys n) : Prop :=
  ∃ j, j < 4 ∧ s.g "qhead" (q * 4 + j) ≠ 0 ∧ Yields s d j

theorem Due.busy {d : Fin n} {q : Nat} (h : Due d q s) : Busy q s := by
  obtain ⟨j, hj, hne, -⟩ := h
  exact ⟨j, hj, hne⟩

/-- The goal pending: the queue has a thread the running thread yields
to and `d` has claimed none. -/
def Starved (d : Fin n) (q : Nat) (s : Sys n) : Prop := Due d q s ∧ ¬ Claimed d s

/-- The same by the limit a pass READ, and not by what the running
thread's level is: run queue `q` has a list that is not empty at a
level that, if CPU `d` is between its pass's limit and its
selection's end (157 to 206), is within that pass's limit `lw`. This
is the form the ranking uses, and the form that stands with lenders
beside the loop (scheduler/whole4_jt.lean), where a lender may move
the running thread's lending counts between the limit's read and
the selection and `Yields` then says nothing of `lw`. -/
def DueL (d : Fin n) (q : Nat) (s : Sys n) : Prop :=
  ∃ j, j < 4 ∧ s.g "qhead" (q * 4 + j) ≠ 0 ∧
    ((157 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 206) → j ≤ (s.cpu d).l "lw")

/-- Of the loop alone the first form gives the second: the limit is
the running thread's level (`limit_yields`). -/
theorem Due.dueL (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) {d : Fin n}
    {q : Nat} (h : Due d q s) : DueL d q s := by
  obtain ⟨j, hj, hne, hy⟩ := h
  exact ⟨j, hj, hne, fun hp => limit_yields hn hr d hp hj hy⟩

/-- The goal pending, by the limit a pass read. -/
def StarvedL (d : Fin n) (q : Nat) (s : Sys n) : Prop := DueL d q s ∧ ¬ Claimed d s

/-- A CPU's two run queues: its pinned one and its stealable one. -/
def qOf (d : Fin n) (pin : Bool) : Nat := if pin then d.val + 8 else d.val

/-- In a pass, with the pick's round at the queue still to come or
under way: the drain; then the first round, the pinned queue's; and
for the stealable queue the second, if the first took nothing. -/
def willClaim (pin : Bool) (c : Cpu) : Prop :=
  (83 ≤ c.pc ∧ c.pc ≤ 165) ∨
  (166 ≤ c.pc ∧ c.pc ≤ 206 ∧ ((168 ≤ c.pc ∧ c.pc ≤ 195) ∨ c.l "next" = 0) ∧
    ((pin = true ∧ c.l "rnd" = 0 ∧ c.pc ≤ 195) ∨
     (pin = false ∧ (c.l "rnd" = 0 ∨ (c.l "rnd" = 1 ∧ (c.pc ≤ 195 ∨ 201 ≤ c.pc))))))

theorem willClaim.sched {pin : Bool} {c : Cpu} (h : willClaim pin c) : inSched c.pc := by
  unfold willClaim at h; unfold inSched; omega

/-- From the drain's exchange to the pick's last scan step, a step
stays in that stretch and leaves the round's count alone. -/
def chkWill (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (if p ≤ 164 then (ins.succs p).all (fun q => decide (83 ≤ q) && decide (q ≤ 165))
   else ins.def? != some "rnd" &&
     (ins.succs p).all (fun q => decide (168 ≤ q) && decide (q ≤ 195)))

def willPcs : List Nat :=
  (List.range 299).filter (fun p => (83 ≤ p && p ≤ 164) || (168 ≤ p && p ≤ 193))

set_option maxRecDepth 100000 in
theorem tblWill : allAt chkWill willPcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverWill : ∀ p, p < 207 → 83 ≤ p →
    p ∈ willPcs ∨ (165 ≤ p ∧ p ≤ 167) ∨ (194 ≤ p ∧ p ≤ 206) := by
  decide +kernel

set_option hygiene false in
/-- One step of the rounds' own instructions, the locals' facts in
context. -/
macro "wl2_k " hp:ident : tactic =>
  `(tactic| (refine Or.inr ?_
             step_simp $hp prog_eq with [progL]
             cases pin <;> simp [willClaim, $hp:ident, upd_apply] at hA ⊢ <;> simp_all <;> omega))

/-- **A pass that has the queue's round ahead claims.** While the queue
has a thread at a level within the pass's limit (`DueL`), a step of
`d` from such a state leads to another, or to the claim: the round
is not skipped (two rounds at least), and its scan, under the
queue's lock, does not come back empty-handed, since the levels it
scans are 0 to the pass's limit. -/
theorem will_step (hQ : QFacts s) (d : Fin n) (v : Nat) (pin : Bool)
    (hid : (s.cpu d).id = d.val) (hpk : PickOK (s.cpu d)) (hsc : ScanOK s.g (s.cpu d))
    (hB : DueL d (qOf d pin) s) (hA : willClaim pin (s.cpu d)) :
    ((s.cpu d).pc = 195 ∧ Claimed d (step prog s d v)) ∨
      willClaim pin ((step prog s d v).cpu d) := by
  have hr : 83 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 206 := by unfold willClaim at hA; omega
  rcases coverWill _ (by omega) hr.1 with hm | hw | hw
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblWill hm
    simp only [chkWill, Bool.and_eq_true] at hchk
    have hpc := step_pc_succs (v := v) hins hchk.1
    refine Or.inr ?_
    by_cases h137 : (s.cpu d).pc ≤ 164
    · have hd := hchk.2
      simp only [h137, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact Or.inl (hd _ hpc)
    · have hd := hchk.2
      simp only [h137, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hd
      have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
        have := hchk.1; rw [e] at this; simp [Instr.plain] at this
      have e := step_keeps_local prog s d v hins hsw hd.1
      have hp' := hd.2 _ hpc
      have hin : 168 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 193 := by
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
  · pc_cases (s.cpu d).pc : 165 .. 168 with hp
    · omega
    · have h0 := hpk.nx0 (by omega)   -- 165
      wl2_k hp
    · have hl := hpk.lim (by omega)   -- 166
      have hlt : (s.cpu d).l "rnd" < (s.cpu d).l "lim" := by
        unfold willClaim at hA; omega
      wl2_k hp
    · have h0 : (s.cpu d).l "next" = 0 := by   -- 167
        unfold willClaim at hA; omega
      wl2_k hp
    · omega
  · pc_cases (s.cpu d).pc : 194 .. 207 with hp
    · omega
    · by_cases hc : (s.cpu d).l "next" = 0   -- 194
      · -- the scan found nothing: then this was not the queue's round
        have hlow : low (s.cpu d) = min 4 ((s.cpu d).l "lw" + 1) := by simp [low, hp, hc]
        have hnq : (s.cpu d).l "q" ≠ qOf d pin := fun e => by
          obtain ⟨j, hj, hne, hy⟩ := hB
          have hlw := hy (by omega)
          rw [← e] at hne
          exact hne (hsc.emp j hj (by rw [hlow]; exact Nat.lt_min.2 ⟨hj, by omega⟩))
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
    · have hnz := hQ.nz d (by omega)   -- 195
      refine Or.inl ⟨hp, ?_⟩
      unfold Claimed
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hp, hnz]
    · wl2_k hp   -- 196
    · wl2_k hp   -- 197
    · wl2_k hp   -- 198
    · wl2_k hp   -- 199
    · wl2_k hp   -- 200
    · have hrp := hpk.rp (by omega)   -- 201
      have h1 : (s.cpu d).l "rnd" = 1 := by unfold willClaim at hA; omega
      wl2_k hp
    · wl2_k hp   -- 202
    · wl2_k hp   -- 203
    · have hrp := hpk.rp (by omega)   -- 204
      have h1 := hpk.r204 (Or.inl hp)
      exfalso; unfold willClaim at hA; omega
    · have hrp := hpk.rp (by omega)   -- 205
      have h1 := hpk.r204 (Or.inr hp)
      exfalso; unfold willClaim at hA; omega
    · wl2_k hp   -- 206
    · omega

/-! ## What a claim is -/

open Threads (RUNNING) in
/-- **A claimed thread is RUNNING.** Past the pick's compare-and-swap
with a thread in hand, that thread's state is RUNNING: the claim did
not fail, and the CPU owns the thread until it has switched to it.
Whole3's theorem (root_live3.lean), read across the refinement: the
state word and the pick's `next` are kept. -/
theorem claimed_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hc : Claimed d s) : s.g "state" ((s.cpu d).l "next") = RUNNING := by
  obtain ⟨hp, hnz⟩ := hc
  obtain ⟨a3, ha3, he3⟩ := refines h
  have hst : a3.g "state" = s.g "state" := word_eq he3 "state" (by decide)
  have hnext3 : (a3.cpu d).l "next" = (s.cpu d).l "next" := local_eq he3 d "next" (by decide)
  have hp3 : (a3.cpu d).pc = 157 := by rw [pc_eq he3 d, hp]; decide
  -- whole3's own proof (root_live3.lean), of the abstract state
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := Whole3.rel_reach hn ha3
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hns : ¬ Whole3.inScan (a3.cpu d).pc := by unfold Whole3.inScan; omega
  have hr := (Whole3.phi_roles _ (by omega)).2.2.2.1 (Or.inr ⟨by omega, by omega⟩ :
    (124 ≤ (a3.cpu d).pc ∧ (a3.cpu d).pc ≤ 137) ∨ (157 ≤ (a3.cpu d).pc ∧ (a3.cpu d).pc ≤ 192))
  have hnext : (a.cpu d).l "next" = (a3.cpu d).l "next" := he.locOut d hns (by decide)
  have hpa : 41 ≤ (a.cpu d).pc ∧ (a.cpu d).pc ≤ 90 := by rw [he.pc d]; exact hr
  rw [← hst, ← hnext3]
  rcases (hI.cpu d).nextKind hpa with h0 | h1 | hw
  · exact absurd (show (s.cpu d).l "next" = 0 by rw [← hnext3, ← hnext]; exact h0) hnz
  · have := (hI.cpu d).idleRun (by omega)
    rw [← hnext, h1]
    exact Whole3.state_of_abs hS this (by decide)
  · have := hI.ownS d _ hw (Or.inr (Or.inl (Or.inr ⟨rfl, hpa⟩)))
    rw [← hnext]
    exact Whole3.state_of_abs hS this (by decide)

/-- **The pick takes the best list's head.** At its pop the pick
holds the head of the best level's list that is not empty, the lists
read under the queue's lock at the pop. That the head is the list's
oldest thread is not this theorem's: of this loop alone it follows
from scheduler/whole4_prio.lean's `fifo_step` (a list changes only by
a pop of its head or an append at its tail); of the kernel, where a
lender moves a queued thread to another level's tail, it is false,
and so is "the best thread" while a lender is between its count's
add and its relink (Linear PEB-1179, PEB-1176). -/
theorem pick_best (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : (s.cpu d).pc = 188) :
    (s.cpu d).l "next" ≠ 0 ∧ (s.cpu d).l "lvl" < 4 ∧
    s.g "qhead" ((s.cpu d).l "q" * 4 + (s.cpu d).l "lvl") = (s.cpu d).l "next" ∧
    ∀ j, j < (s.cpu d).l "lvl" → s.g "qhead" ((s.cpu d).l "q" * 4 + j) = 0 := by
  have hf := (qfacts_reach hn h).fnd d (Or.inr (Or.inr hp))
  have hs := (pick_scan_reach hn h d).emp
  simp [low, hp] at hs
  exact ⟨hf.1, hf.2.2.1, by rw [← hf.2.2.2.1]; exact hf.2.2.2.2,
    fun j hj => hs j (by have := hf.2.2.1; omega) hj⟩

/-- **The pick takes within its pass's limit.** The level of the list
it pops is one of 0 to `lw`; and `lw` is the level of the thread the
CPU runs if the pass was entered with SCHED_YIELD by a thread other
than the idle thread, else the last level
(scheduler/whole4_limit.lean, `limit_is`). So a thread that stays
runnable gives its CPU to a thread of its own level or a better one,
and to no other. -/
theorem pick_within (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : (s.cpu d).pc = 188) : (s.cpu d).l "lvl" ≤ (s.cpu d).l "lw" :=
  (lv_reach hn h d).lv (Or.inl (Or.inr (Or.inr (Or.inr hp))))

/-- **A pick that takes nothing found every level within the limit
empty**: at its scan's end with no thread in hand, the lists of its
queue at the levels 0 to `lw` are empty, read under the queue's lock.
A list at a level past the limit is not read, and may hold threads:
they are the ones the running thread does not yield to. -/
theorem pick_none (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : (s.cpu d).pc = 194) (h0 : (s.cpu d).l "next" = 0) :
    ∀ j, j < 4 → j ≤ (s.cpu d).l "lw" → s.g "qhead" ((s.cpu d).l "q" * 4 + j) = 0 := by
  intro j hj hjl
  have hlow : low (s.cpu d) = min 4 ((s.cpu d).l "lw" + 1) := by simp [low, hp, h0]
  exact (pick_scan_reach hn h d).emp j hj (by rw [hlow]; exact Nat.lt_min.2 ⟨hj, by omega⟩)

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
    have := wrk_pos (s := s) (s.cpu d)
    rw [e]; split <;> omega

/-- One step and the ranking, the queue due: no allowed step raises
it and a step of the CPU waited on lowers it, but for the claim
itself, the step of `d`'s compare-and-swap in a pass that had the
queue's round ahead. -/
theorem lmeas_step (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {m0 m m' : Clock n} {d : Fin n}
    {pin : Bool} {r : Nat} (hr : PReach prog (sched TS) m0 (init n) m s) (k : Fin n) (v : Nat)
    (hok : (sched TS : Pace n (Clock n)).ok m s k v)
    (hnx : (sched TS : Pace n (Clock n)).next m s k v m')
    (hB : DueL d (qOf d pin) s) (hm : LMeas TS d pin m s r) :
    (k = d ∧ (s.cpu d).pc = 195 ∧ willClaim pin (s.cpu d) ∧ Claimed d (step prog s k v)) ∨
    ∃ r', LMeas TS d pin m' (step prog s k v) r' ∧ r' ≤ r ∧ (Aw d s k → r' < r) := by
  have hR := hr.reach
  have hL := link_reach hn hR
  have hQ := qfacts_reach hn hR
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
      have hA' : (k = d ∧ (s.cpu d).pc = 195 ∧ Claimed d (step prog s k v)) ∨
          willClaim pin ((step prog s k v).cpu d) := by
        by_cases hkd : k = d
        · subst hkd
          rcases will_step hQ k v pin (id_reach hR k)
              (pick_reach hn hr k) (pick_scan_reach hn hR k) hB hA with ⟨h183, hc⟩ | hw
          · exact Or.inl ⟨rfl, h183, hc⟩
          · exact Or.inr hw
        · rw [step_cpu_other prog s k d v (Ne.symm hkd)]; exact Or.inr hA
      rcases hA' with ⟨hkd, h183, hc⟩ | hA'
      · exact Or.inl ⟨hkd, h183, hA, hc⟩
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
        have h78' : ((step prog s k v).cpu k).pc ≤ 82 := by
          rcases (flow hL k v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
          · exact absurd h1 hS'
          · omega
        have hpos := (ranked hn k).pos hR hS hM
        have hw := wrk_le hR' k h78'
        refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both ?_
        split <;> omega
  · -- outside it
    refine Or.inr ?_
    have h78 : (s.cpu d).pc ≤ 82 := by unfold inSched at hS; omega
    have e := hm.2.2 hS
    have hclk : m d ≤ m' d ∧ (Aw d s k → m d < m' d) := by
      rcases hnx d with ⟨hdk, hrs⟩ | h
      · rw [← hdk] at hrs; unfold atReset at hrs; omega
      · exact h
    by_cases hkd : k = d
    · subst hkd
      have hpc' := (flow hL k v hlt).1 h78
      have hwp := wrk_pos (s := s) (s.cpu k)
      by_cases h79 : ((step prog s k v).cpu k).pc = 83
      · -- the drain's exchange: the pass that claims begins
        have hA' : willClaim pin ((step prog s k v).cpu k) := Or.inl (by omega)
        have hM := meas_entry (s := step prog s k v) k h79
        refine ⟨_, ⟨fun _ => hM, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩, ?_⟩
        refine lt_both ?_
        rw [e]; split <;> omega
      · have h78' : ((step prog s k v).cpu k).pc ≤ 82 := by omega
        have hS' : ¬ inSched ((step prog s k v).cpu k).pc := by unfold inSched; omega
        have hw := wrk_le hR' k h78'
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
          have := wrk_own hR k v h78 (fun ha => hok.1 ha (by omega)) h79
          exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩
    · have hc := step_cpu_other prog s k d v (Ne.symm hkd)
      have hS' : ¬ inSched ((step prog s k v).cpu d).pc := by rw [hc]; exact hS
      have hw : wrk (step prog s k v) (s.cpu d) ≤ WORK n := by
        have := wrk_le hR' d (by rw [hc]; exact h78)
        rwa [hc] at this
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
        have := wrk_other hR d k hkd v h78
        exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩

theorem live_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (m0 : Clock n) (d : Fin n)
    (pin : Bool) :
    PRanked prog (sched TS) m0 (init n) (Starved d (qOf d pin)) (Aw d) (LMeas TS d pin) where
  pos := fun hr _ hm => lmeas_pos hn hr.reach hm
  step := by
    intro m m' s r k v hr hP hm hok hnx hP'
    rcases lmeas_step hn hr k v hok hnx (hP.1.dueL hn hr.reach) hm with ⟨-, -, -, hc⟩ | h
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
  · have hle := mu_le hn hR d hS
    have hM : Meas d s (mu PLAIN s d) := rfl
    by_cases hA : willClaim pin (s.cpu d)
    · exact ⟨_, ⟨fun _ => hM, fun _ h => absurd hA h, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun _ => hle, fun h => absurd hS h⟩
    · exact ⟨_, ⟨fun h => absurd h hA, fun _ _ => ⟨_, hM, rfl⟩, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun h => absurd h hA, fun h => absurd hS h⟩
  · have h78 : (s.cpu d).pc ≤ 82 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le hR d h78
    have hb : (if m d < TS then TS - m d + (WORK n + 1) else wrk s (s.cpu d)) ≤ TS + WORK n + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h.sched hS, fun h => absurd h hS, fun _ => rfl⟩,
      by unfold LIVE_MAX; omega, fun h => absurd h.sched hS, fun _ => by omega⟩

/-- A run this discipline allows is one the tick's allows, so
scheduler/loop_irq4.lean's theorems hold of it. -/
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

/-- info: 'Scheduler.Whole4.claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_bounded

/-- info: 'Scheduler.Whole4.claim_from_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_from_work

/-- info: 'Scheduler.Whole4.claim_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_fair

/-- info: 'Scheduler.Whole4.claimed_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claimed_running

/-- info: 'Scheduler.Whole4.pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_best

/-- info: 'Scheduler.Whole4.pick_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_within

/-- info: 'Scheduler.Whole4.pick_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_none

end Scheduler.Whole4
