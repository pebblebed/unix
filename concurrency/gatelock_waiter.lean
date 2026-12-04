-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock_progress

/-!
# concurrency/gatelock_waiter.lean

The waiter's bound of `concurrency/gatelock.lean`'s lock: the hand of
the gate is exact (Linear PEB-1144).

## What is proved

On every state reached on at most `MAX_CPUS = 8` CPUs:

* `hand_enters`: a release's hand of its gate (pc `388`) leaves the
  gate naming the thread it has just popped, the owner word clear
  (`Handed`).
* `handed_lost`: the hand is only to a thread that has LOST: at `388`
  the popped thread's `lost` word is not zero. A thread stores its
  `lost` word as it enrols (pc `54`), from `lo`, which is set where a
  woken thread goes round again (`252`) and where a thread has spun
  `ADAPTIVE_SPIN_MAX` times (`33`).
* `handed_takes`: from the hand, the awaited CPUs take at most
  `GA_MAX = 21` steps between them before the handed thread `w` has
  taken the lock: the handing release's three to its wake of `w`, then
  `w`'s own from its sleep loop to its compare-and-swap of the owner
  word. `handed_awaited`: there is always an awaited CPU.
* `handed_exit`: NO OTHER thread takes the lock meanwhile. The one
  step that ends `Handed` is `w`'s own compare-and-swap of the owner
  word, which wins.

## What this is, and is not

This is a bound in STEPS for the particular waiter, from the hand.
It is NOT a count of passes, and there is NO theorem from the
waiter's loss to the hand. The one way that stretch fails for a
thread that has lost and is enrolled: a release that was already
past a first look that read the flag clear when the waiter enrolled.
That release has freed the gate; its second look sees the flag and
wakes the waiter WITHOUT the gate, and the waiter races for it and
can lose again. Every release whose first look comes after the
enrolment keeps the gate and hands it. Measured
(concurrency/gatelock_sim.py, 2026-12-04, 3,000,000 steps each, all
threads at one level): of the wakes of sleepers that had lost, 20 of
1520 were without the gate on 4 CPUs and 7 of 1116 on 8 CPUs. A
variant of the release that holds the gate at every pop is under
decision (Linear PEB-1144); it is not in this listing.

Measured, not proved (2026-12-02 and 2026-12-03), the most takings by
others after a woken waiter's loss: all threads at one level, 4 on 4
CPUs and 5 on 8 CPUs (lendlock2: 6 and 21); mixed levels, 12, where
strict priority lets better levels through. That figure is made of
the stretch from a loss to the enrolment and of the line ahead.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-- Lock `l`'s gate names thread `w`, which has not yet taken `l`,
and nobody owns `l`: `w` was handed the gate asleep, or has won it. -/
def Handed (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  s.g "owner" l = 0 ∧ s.g "gate" l = w.val + 1 ∧ (s.cpu w).pc ≤ 254

/-- **The hand.** A release's store of the popped thread into its
gate leaves that thread `Handed`. -/
theorem hand_enters (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 388) :
    ∃ w : Fin n, w.val + 1 = (s.cpu k).l "t" ∧
      Handed (step prog s k v) ((s.cpu k).l "l") w := by
  have hG := (ginv_reach hr).cpu k
  obtain ⟨j, hj, hjp, _, _, _⟩ := popped hn hr k (by unfold popP; omega)
  have hpt : pT (s.cpu k) = (s.cpu k).l "t" := by unfold pT; simp [hp]
  rw [hpt] at hj
  have hjk : j ≠ k := fun e => by subst e; omega
  have h0 := (hG.gateS (by omega) (hG.hgP (by omega))).2
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · step_simp hp prog_eq; simpa [Store.set_def] using h0
  · step_simp hp prog_eq; simp [Store.set_def, hj]
  · rw [Model.step_cpu_other prog s k j v hjk]; omega

/-- While the gate's thread has not taken the lock, nobody has. -/
theorem handed_no_acq (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hH : Handed s l w) : ¬ acq s l := by
  rintro ⟨c, hcl, hcp⟩
  have h := ((inv_reach hr).cpu c).wonB hcp (((ginv_reach hr).cpu c).oldZ hcp)
  rw [hcl, hH.1] at h; omega

/-- A step that keeps `Handed` does not raise the handed thread's
rank, and lowers it if the step is the awaited CPU's. -/
theorem handed_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hH : Handed s l w) (k : Fin n) (v : Nat) (hH' : Handed (step prog s k v) l w) :
    gRk (step prog s k v) ((step prog s k v).cpu w) ≤ gRk s (s.cpu w) ∧
    (gAw s w k → gRk (step prog s k v) ((step prog s k v).cpu w) < gRk s (s.cpu w)) := by
  have hle := (gRk_acq_le s (s.cpu w) hH.2.2).2
  rcases gate_step hn hr hH.1 hH.2.1 k v (handed_no_acq (hr.next k v) hH') with
    ⟨_, h1, h2⟩ | ⟨hg0, _⟩ | ⟨_, _, _, hlt⟩
  · exact ⟨h1, h2⟩
  · have := hH'.2.1; omega
  · omega

/-- **The handed thread's rank**: positive while it has not taken the
lock, raised by no step, lowered by every step of the awaited CPU. -/
theorem handed_ranked (hn : n ≤ MAX_CPUS) (l : Nat) (w : Fin n) :
    Ranked prog (init n) (fun s => Handed s l w) (fun s m => gAw s w m)
      (fun s r => gRk s (s.cpu w) ≤ r) where
  pos := by
    intro s m _ hH hm
    have := (gRk_acq_le s (s.cpu w) hH.2.2).1; omega
  step := by
    intro s m k v hr hH hm hH'
    obtain ⟨h1, h2⟩ := handed_step hn hr hH k v hH'
    exact ⟨gRk (step prog s k v) ((step prog s k v).cpu w), Nat.le_refl _, by omega,
      fun haw => by have := h2 haw; omega⟩

/-- **The waiter's bound.** From the hand of `l`'s gate to thread `w`
(or `w`'s own win of it), the awaited CPUs take at most `GA_MAX` steps
between them while `w` has not yet taken `l`. A bound in steps, not a
count of passes: see the module's head. -/
theorem handed_takes (hn : n ≤ MAX_CPUS) (l : Nat) (w : Fin n)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => Handed s l w) (fun s m => gAw s w m) s σ c) :
    c ≤ GA_MAX := by
  by_cases hH : Handed s l w
  · exact (handed_ranked hn l w).bound hr (gRk_acq_le s (s.cpu w) hH.2.2).2 ha
  · have := ha.zero_of_done hH; omega

/-- There is always a CPU to await: the handing release until it has
woken `w`, then `w` itself. -/
theorem handed_awaited (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hH : Handed s l w) : ∃ m : Fin n, gAw s w m := by
  obtain ⟨hgl, _⟩ : (s.cpu w).l "l" = l ∧ holdP (s.cpu w).pc := by
    rcases gate_back hn hr w l hH.2.1 with ho | h
    · have := hH.1; omega
    · exact h
  have hs : ¬ slowG (s.cpu w).pc := by have := hH.2.2; omega
  by_cases hlw : (246 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 250) ∧ ¬ woken s.g (s.cpu w)
  · rcases hand_pend_reach hn hr w hlw.1 (by rw [hgl]; exact hH.2.1) with hw | ⟨r, hr'⟩
    · exact absurd (Or.inl (by rw [(inv_reach hr).ids w]; exact hw)) hlw.2
    · exact ⟨r, by unfold gAw; simp only [eq_false hs, eq_true hlw, ↓reduceIte]; exact hr'⟩
  · exact ⟨w, by unfold gAw; simp only [eq_false hs, eq_false hlw, ↓reduceIte]⟩

private def exitOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.def? != some "l" && (ins.nextPcs p).all fun q => decide (q ≤ 254)

set_option maxRecDepth 100000 in
private theorem tblExit :
    allPcs progL.1 443 (fun p => !(rg 21 25 p || rg 49 53 p || rg 246 253 p)) exitOK = true := by
  decide +kernel

private def to255OK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => q != 255

set_option maxRecDepth 100000 in
private theorem tblTo255 : allPcs progL.1 443 (fun p => p == 254) to255OK = true := by
  decide +kernel

/-- **Nothing passes the handed thread.** A step that ends `Handed`
is `w`'s own compare-and-swap of the owner word, and it wins. -/
theorem handed_exit (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hH : Handed s l w) (k : Fin n) (v : Nat) (hd : ¬ Handed (step prog s k v) l w) :
    k = w ∧ (s.cpu w).pc = 254 ∧ ((step prog s k v).cpu w).pc = 255 ∧
    (step prog s k v).g "owner" l = w.val + 1 := by
  have hI := inv_reach hr
  have hle := (gRk_acq_le s (s.cpu w) hH.2.2).2
  obtain ⟨hgl, hhold⟩ : (s.cpu w).l "l" = l ∧ holdP (s.cpu w).pc := by
    rcases gate_back hn hr w l hH.2.1 with ho | h
    · have := hH.1; omega
    · exact h
  by_cases h254 : k = w ∧ (s.cpu w).pc = 254
  · obtain ⟨rfl, hp⟩ := h254
    have hpc' : ((step prog s k v).cpu k).pc = 255 := by step_simp hp prog_eq; simp
    have hl' : ((step prog s k v).cpu k).l "l" = l := by
      step_simp hp prog_eq; simp [upd_apply, hgl]
    have hwon := ((inv_reach (hr.next k v)).cpu k).wonB hpc'
      (((ginv_reach (hr.next k v)).cpu k).oldZ hpc')
    rw [hl', (inv_reach (hr.next k v)).ids k] at hwon
    exact ⟨rfl, hp, hpc', hwon⟩
  · exfalso; apply hd
    -- the handed thread's pc stays at or below 254
    have hpc' : ((step prog s k v).cpu w).pc ≤ 254 ∧ ((step prog s k v).cpu w).l "l" = l := by
      by_cases hkw : k = w
      · subst hkw
        have hne : (s.cpu k).pc ≠ 254 := fun e => h254 ⟨rfl, e⟩
        obtain ⟨ins, hi, hok⟩ := allPcs_get tblExit (p := (s.cpu k).pc) (by omega)
          (by unfold holdP at hhold; have := hH.2.2; simp [rg]; omega)
        rw [← progL.2] at hi
        simp only [exitOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
          decide_eq_true_eq] at hok
        rw [step_execOK hi hok.1.1]; simp only [upd_same]
        exact ⟨hok.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins),
          by rw [exec_frame _ _ _ _ "l" hok.1.2]; exact hgl⟩
      · rw [Model.step_cpu_other prog s k w v (fun e => hkw e.symm)]; exact ⟨hH.2.2, hgl⟩
    -- nobody takes the lock by this step
    have hna : ¬ acq (step prog s k v) l := by
      rintro ⟨c, hcl, hcp⟩
      by_cases hck : c = k
      · subst hck
        by_cases hp : (s.cpu c).pc = 254
        · -- its compare-and-swap of the owner word: it holds the gate, so it is `w`
          have hgh := (((ginv_reach hr).cpu c).gateH (by omega)).1
          have hl0 : (s.cpu c).l "l" = l := by
            revert hcl; step_simp hp prog_eq; simp [upd_apply]
          rw [hl0, hH.2.1, hI.ids c] at hgh
          have : c = w := Fin.ext (by omega)
          subst this; exact h254 ⟨rfl, hp⟩
        · by_cases hN : (s.cpu c).pc < 443
          · obtain ⟨ins, hi, hok⟩ := allPcs_get tblTo255 hN (by simp [hp])
            rw [← progL.2] at hi
            simp only [to255OK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
            rw [step_execOK hi hok.1] at hcp; simp only [upd_same] at hcp
            exact hok.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins) hcp
          · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hcp
            omega
      · rw [Model.step_cpu_other prog s k c v hck] at hcl hcp
        exact handed_no_acq hr hH ⟨c, hcl, hcp⟩
    have h0' := owner_stays k v hna hH.1
    rcases gate_step hn hr hH.1 hH.2.1 k v hna with ⟨hg', _, _⟩ | ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
    · exact ⟨h0', hg', hpc'.1⟩
    · unfold GA_MAX at *; omega
    · omega

/-! ## The hand is to a thread that has lost -/

/-- At the test of the popped thread's `lost` word, `ro` is that
word; past it, on the hand's side, the word is not zero. -/
def HandLost (s : Sys n) : Prop :=
  ∀ c : Fin n,
    ((s.cpu c).pc = 387 → (s.cpu c).l "ro" = s.g "lost" ((s.cpu c).l "t")) ∧
    ((s.cpu c).pc = 388 → s.g "lost" ((s.cpu c).l "t") ≠ 0)

private def hlOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "lost" && (ins.nextPcs p).all fun q => q != 387 && q != 388

set_option maxRecDepth 100000 in
private theorem tblHL :
    allPcs progL.1 443 (fun p => p == 54 || p == 386 || p == 387) hlOK = true := by
  decide +kernel

private def hlW (_ : Nat) (ins : Instr) : Bool := execOK ins && ins.keepsW "lost"

set_option maxRecDepth 100000 in
private theorem tblHLW : allPcs progL.1 443 (fun p => p == 54) hlW = true := by
  decide +kernel

theorem hand_lost_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (ih : HandLost s)
    (k : Fin n) (v : Nat) : HandLost (step prog s k v) := by
  have hI := inv_reach hr
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases hN' : 443 ≤ (s.cpu c).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih c
    have hN : (s.cpu c).pc < 443 := by omega
    cases hx : ((s.cpu c).pc == 54 || (s.cpu c).pc == 386 || (s.cpu c).pc == 387) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblHL hN hx
      rw [← progL.2] at hi
      simp only [hlOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
      rw [step_execOK hi ho.1.1]
      have h1 := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      simp only [upd_same]
      exact ⟨fun h => absurd h h1.1, fun h => absurd h h1.2⟩
    | true =>
      have hx' : (s.cpu c).pc = 54 ∨ (s.cpu c).pc = 386 ∨ (s.cpu c).pc = 387 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp
      · step_simp hp prog_eq
        simp only [upd_same]
        exact ⟨fun h => by simp at h, fun h => by simp at h⟩
      · step_simp hp prog_eq
        simp only [upd_same]
        exact ⟨fun _ => by simp [upd_apply], fun h => by simp at h⟩
      · have h0 := (ih c).1 hp
        step_simp hp prog_eq
        by_cases hro : (s.cpu c).l "ro" = 0
        · simp only [hro, upd_same]
          exact ⟨fun h => by simp [hro] at h, fun h => by simp [hro] at h⟩
        · simp only [hro, upd_same]
          exact ⟨fun h => by simp [hro] at h, fun _ => by rw [← h0]; exact hro⟩
  · rw [Model.step_cpu_other prog s k c v hck]
    have hkeep : (387 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 388) →
        (step prog s k v).g "lost" ((s.cpu c).l "t") = s.g "lost" ((s.cpu c).l "t") := by
      intro hp
      by_cases hN' : 443 ≤ (s.cpu k).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
      have hN : (s.cpu k).pc < 443 := by omega
      by_cases h54 : (s.cpu k).pc = 54
      · -- the store of `lost[self]`: the popped thread is asleep, so it is not `k`
        obtain ⟨j, hj, hjp, _, _, _⟩ := popped hn hr c (by unfold popP; omega)
        have hpt : pT (s.cpu c) = (s.cpu c).l "t" := by unfold pT; simp; omega
        rw [hpt] at hj
        have hself : (s.cpu k).l "self" = k.val + 1 := by
          rw [(hI.cpu k).selfId (by omega), hI.ids k]
        have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "self" := by
          rw [hself, ← hj]; intro e
          have : j = k := Fin.ext (by omega)
          subst this; omega
        step_simp h54 prog_eq; simp [Store.set_def, hne]
      · obtain ⟨ins, hi, ho⟩ := allPcs_get tblHLW hN (by simp [h54])
        rw [← progL.2] at hi
        simp only [hlW, Bool.and_eq_true] at ho
        rw [step_execOK hi ho.1]
        exact congrFun (exec_keepsW ho.2 _ _ _) _
    exact ⟨fun hp => by rw [hkeep (by omega)]; exact (ih c).1 hp,
      fun hp => by rw [hkeep (by omega)]; exact (ih c).2 hp⟩

theorem hand_lost_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : HandLost s := by
  induction hr with
  | refl => intro c; exact ⟨fun h => by simp [init] at h, fun h => by simp [init] at h⟩
  | next k v hr ih => exact hand_lost_step hn hr ih k v

/-- **The hand is only to a thread that has lost**: at the store of
the popped thread into the gate, that thread's `lost` word is set. -/
theorem handed_lost (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 388) : s.g "lost" ((s.cpu k).l "t") ≠ 0 :=
  (hand_lost_reach hn hr k).2 hp

/-- info: 'Concurrency.GateLock.hand_enters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_enters
/-- info: 'Concurrency.GateLock.handed_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_takes
/-- info: 'Concurrency.GateLock.handed_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_awaited
/-- info: 'Concurrency.GateLock.handed_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_exit
/-- info: 'Concurrency.GateLock.handed_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_lost

end Concurrency.GateLock
