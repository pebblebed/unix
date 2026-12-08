-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_bounded

/-!
# concurrency/gatelock2_lost.lean

W5' of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `lost_bounded : LostBounded n LAw AAw (LEND_WAIT n 1 +
  LEND_SECTION_MAX n 1) (ACQ_OWED_MAX n)`. From the step that sets a
  thread's `lo` to its taking of the lock, `GoodOp` and `NoNest`
  holding, those awaited take at most
  `LOSS_OWN + SLOW + WAITER_MAX (ACQ_OWED_MAX n S D) R A` steps
  between them: `R` the lock's whole queue at the state, `A` the
  budget of arrivals left (every link into the queue by another
  until the thread is linked, then W5's). The statement of
  gatelock2_ws.lean word for word, AS CORRECTED WITH THIS FILE: on
  the way to the queue the awaited set is the chain ranking's
  (`LAw w`), which does not name the thread while it spins unserved
  for its chain lock. As first written it did, and the statement
  was false (gatelock2_ws.lean's head; gatelock2_sim.py,
  `sched=lossspin` with `w5plit`).

A new proof: W5' was proved of neither lock before.

## The argument

`lost_ranked`: a ranking under the budget from the loss
(`lossPrio`), in two stretches.

On the way (`LostWalking` and not `Handed`), by

    wr + (c + A + 2) * (ACQ_OWED_MAX n S D + 1),

`wr` the rank of the way and `c` the queue's length, less the
thread itself between its link and its link's last store (`cq`).

* `wr`, `wr_step`, `wr_le`: the thread's own steps from the loss to
  the chain lock, and back to the owner word if it wins the gate,
  are counted by pc (at most 18 of `LOSS_OWN`'s 24); from the
  chain's wait to the link's last store the rank is the chain
  ranking's (gatelock2_bound.lean, `ranked`), at most `SLOW`
  (`rank_acq_le`, `rank_le`). The chain ranking awaits the thread
  itself wherever it does not wait unserved (`law_self`).
* `len_step`: the queue grows by one at most and only at a link
  into it; `links_any`: such a link by another is an arrival the
  budget counts, a walk's link being of some other thread because
  the thread holds the lock's chain once it is enrolled. At the
  first sleeper's enrolment (84) the turnstile given holds nobody
  (`don_view`, turnstile2's `don_empty` through the view).

From the link's last store, or from the gate won with the owner
word clear, W5's measure (gatelock2_bounded.lean, `BMeas`): at the
link the threads ahead are at most the queue less the thread itself
(`placed_lt`, `not_moved`), and with the gate nobody else can take
the lock (`Quiet`), so the start is within `(c + A + 2)` rounds
either way. W5's budget is the loss's from there on, and where the
loss's charges more the measure only falls (`loss_lock`,
`bmeas_anti`); every reached state is reached under W5's budget
from some start of it (`preach_lock`). The wait does not go back to
the way (W3, `waiter_exit`).

## What is not said

OF AWAITED STEPS. HOW OFTEN THE LOCK IS TAKEN PAST THE THREAD
BETWEEN ITS LOSS AND ITS LINK IS NOT COUNTED AND HAS NO BOUND:
threads that find the gate free take and release the lock without
queueing, and on that stretch only the chain ranking's CPU is
awaited. The waiter's own spin steps while it waits unserved for
its chain lock are not counted. A thread that wins the gate with
the owner word set is, by the statement's definitions, no longer
waiting (it stands at the compare-and-swap, neither on the way nor
handed), and nothing is said of it from there. From the acquire's
entry to the loss nothing is said. The bound is far from tight.
C1 to C3 are NOT PROVED here.

## What was run

Before this proof (gatelock2_sim.py): `sched=lossspin`, the cycle
of four of the thread's own steps that the first wording counted
(`w5plit` fails there; as corrected none of the four is counted);
and `w5p`, on random runs, the awaited steps of every stretch from
a loss to the link against `LOSS_OWN + SLOW` (W5':; 15,000,000
steps on 8 CPUs in five modes, 9,324 stretches, at most 585 awaited
steps in one, where the bound for 8 CPUs is 3,979,554). No new
invariant is used: `don_view` is turnstile2's `don_empty`, chain
exclusion is `chain_exclusive`. Read against the listing and not
run: the pcs of `wr`, `walkP`, `wBusy`, `cq`, `linksQ` and of the
tables here, which `decide` checks against the 598 instructions.
No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE WAKING)
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n}

/-! ## The queue's length -/

/-- At the donation (84) the lock names no turnstile and the
blocker's own holds nobody (turnstile2's `don_empty` through the
view). -/
theorem don_view (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 84) :
    s.g "lts" ((s.cpu k).l "l") = 0 ∧
    ∀ j, j < Concurrency.Turnstile2.NPRIO →
      level s ((s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + j) = [] := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have h2 : phiA (s.cpu k).pc = 23 := by rw [hp]; decide
  rw [← (hR.cpu k).apc] at h2
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by rw [hp]; decide)
  have ets : (s2.cpu (aI k)).l "ts" = (s.cpu k).l "tq" := by
    simpa [ρa] using (hR.cpu k).la "tq" (by rw [hp]; decide)
  obtain ⟨-, a0⟩ := (hC2 (aI k)).tsOwn h2
  obtain ⟨e1, -⟩ := Concurrency.Turnstile2.don_empty hT hL hC2 (aI k) h2
  rw [el, hR.lts] at a0
  refine ⟨a0, fun j hj => ?_⟩
  rw [level_view hR hL, ← ets]
  exact e1 j hj

theorem len_better (s : Sys n) (l : Nat) :
    (waiters s l).length = better s l Concurrency.Turnstile2.NPRIO := by
  unfold waiters better
  rw [List.length_flatten, List.map_map]
  rfl

theorem better_zero_of {l : Nat} : ∀ q : Nat,
    (∀ j, j < q → level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + j) = []) →
    better s l q = 0
  | 0, _ => by unfold better; simp
  | q + 1, h => by
    rw [better_succ, better_zero_of q (fun j hj => h j (by omega)), h q (by omega)]; rfl

/-- A list grows by one at most, and only at the index a link
appends to. -/
theorem lstep_len (k : Fin n) (i : Nat) :
    (lstep s k i).length ≤ (level s i).length + 1 ∧
    (¬ ((s.cpu k).l "tq" * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p" = i ∧
        ((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ linkM (s.cpu k).pc)) →
      (lstep s k i).length ≤ (level s i).length) := by
  unfold lstep
  split
  · rename_i hc
    exact ⟨by simp, fun h => absurd ⟨hc.1, by omega⟩ h⟩
  split
  · rename_i hc
    exact ⟨by simp, fun h => absurd ⟨hc.1, by omega⟩ h⟩
  split
  · have := List.length_erase_le (a := (s.cpu k).l "t") (l := level s i)
    exact ⟨by omega, fun _ => this⟩
  split
  · have := List.length_erase_le (a := (s.cpu k).l "o") (l := level s i)
    exact ⟨by omega, fun _ => this⟩
  · exact ⟨by omega, fun _ => Nat.le_refl _⟩

/-- CPU `k`'s next step links a thread into lock `l`'s queue. -/
def linksQ (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) ∧ (s.cpu k).l "l" = l) ∨
  (linkM (s.cpu k).pc ∧ (s.cpu k).l "l2" = l)

private theorem better4 (s : Sys n) (l : Nat) :
    better s l Concurrency.Turnstile2.NPRIO =
      (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 0)).length +
      (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 1)).length +
      (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 2)).length +
      (level s (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 3)).length := by
  show better s l (0 + 1 + 1 + 1 + 1) = _
  rw [better_succ, better_succ, better_succ, better_succ]
  have : better s l 0 = 0 := by unfold better; simp
  omega

/-- **The queue grows by one at most, and only at a link into it.** -/
theorem len_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (l : Nat) (k : Fin n)
    (v : Nat) (x : Nat) (hx : linksQ l s k → 1 ≤ x) :
    (waiters (step prog s k v) l).length ≤ (waiters s l).length + x := by
  rw [len_better, len_better]
  have hlev : ∀ i, level (step prog s k v) i = lstep s k i := level_step hn hr k v
  by_cases h84 : (s.cpu k).pc = 84
  · obtain ⟨hz, hemp⟩ := don_view hn hr k h84
    have hsame : ∀ i, level (step prog s k v) i = level s i := fun i => by
      rw [hlev, lstep_same k i (by unfold linkM unlinkM; omega)]
    by_cases e : (s.cpu k).l "l" = l
    · have e1 : (step prog s k v).g "lts" l = (s.cpu k).l "tq" := by
        step_simp h84 prog_eq; simp [e]
      rw [better_zero_of (s := step prog s k v) _ (fun j hj => by rw [e1, hsame]; exact hemp j hj)]
      omega
    · have e1 : (step prog s k v).g "lts" l = s.g "lts" l := by
        step_simp h84 prog_eq; simp [Ne.symm e, e]
      rw [better_eq_of e1 (fun j _ => hsame _)]; omega
  by_cases h488 : (s.cpu k).pc = 488
  · have hsame : ∀ i, level (step prog s k v) i = level s i := fun i => by
      rw [hlev, lstep_same k i (by unfold linkM unlinkM; omega)]
    by_cases e : (s.cpu k).l "l" = l
    · have e1 : (step prog s k v).g "lts" l = 0 := by
        step_simp h488 prog_eq; simp [e]
      rw [better_zero_of (s := step prog s k v) _
        (fun j hj => lts0_empty hn (hr.next k v) e1 hj)]
      omega
    · have e1 : (step prog s k v).g "lts" l = s.g "lts" l := by
        step_simp h488 prog_eq; simp [Ne.symm e, e]
      rw [better_eq_of e1 (fun j _ => hsame _)]; omega
  have e1 : (step prog s k v).g "lts" = s.g "lts" := lts_step hr k v ⟨h84, h488⟩
  rw [better4, better4, e1, hlev, hlev, hlev, hlev]
  have h0 := lstep_len (s := s) k (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 0)
  have h1 := lstep_len (s := s) k (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 1)
  have h2 := lstep_len (s := s) k (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 2)
  have h3 := lstep_len (s := s) k (s.g "lts" l * Concurrency.Turnstile2.NPRIO + 3)
  by_cases hlink : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ linkM (s.cpu k).pc
  · have hp := p_lt hn hr k hlink
    have hN : Concurrency.Turnstile2.NPRIO = 4 := rfl
    by_cases ht : (s.cpu k).l "tq" = s.g "lts" l
    · have hq : linksQ l s k := by
        by_cases h91 : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93
        · obtain ⟨a1, a2⟩ := tq_own hn hr k (by omega)
          exact Or.inl ⟨h91, lts_inj hn hr (by rw [a1]; exact a2) (by rw [a1, ht])⟩
        · have hL : linkM (s.cpu k).pc := by omega
          obtain ⟨a1, a2⟩ := tq_move hn hr k (by unfold linkM at hL; omega)
          exact Or.inr ⟨hL, lts_inj hn hr (by rw [a1]; exact a2) (by rw [a1, ht])⟩
      have := hx hq
      rw [hN] at h0 h1 h2 h3 ⊢
      omega
    · rw [hN] at h0 h1 h2 h3 ⊢
      have a0 := h0.2 (fun h => by omega)
      have a1 := h1.2 (fun h => by omega)
      have a2 := h2.2 (fun h => by omega)
      have a3 := h3.2 (fun h => by omega)
      omega
  · have a0 := h0.2 (fun h => hlink h.2)
    have a1 := h1.2 (fun h => hlink h.2)
    have a2 := h2.2 (fun h => hlink h.2)
    have a3 := h3.2 (fun h => hlink h.2)
    omega

/-! ## The way from the loss to the link -/

/-- The pcs of `LostWalking`. -/
abbrev walkP (p : Nat) : Prop := (21 ≤ p ∧ p ≤ 94) ∨ p = 253

/-- Of them, those under the chain ranking: the wait for the lock's
chain and the section under it. -/
abbrev wBusy (p : Nat) : Prop := (34 ≤ p ∧ p ≤ 50) ∨ (54 ≤ p ∧ p ≤ 94)

/-- The rank of a thread on its way from its loss to its link: its
chain ranking where it has one, and its own steps elsewhere. `go`
says whether it has won the gate and is on its way to the owner word;
`gt` at 23 what its compare-and-swap of the gate read. -/
noncomputable def wr (n : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if (34 ≤ c.pc ∧ c.pc ≤ 50) ∨ (54 ≤ c.pc ∧ c.pc ≤ 94) then rank DEPTH s c + 6
  else if c.pc = 51 then 5
  else if c.pc = 52 then 4
  else if c.pc = 53 then (if c.l "go" ≠ 0 then 3 else ACQ_SLOW n + 16)
  else if c.pc = 24 then 4
  else if c.pc = 25 then (if c.l "go" ≠ 0 then 3 else ACQ_SLOW n + 16)
  else if c.pc = 253 then (if c.l "go" ≠ 0 then 2 else ACQ_SLOW n + 15)
  else if c.pc = 21 then (if c.l "go" ≠ 0 then 1 else ACQ_SLOW n + 14)
  else if c.pc = 22 then ACQ_SLOW n + 13
  else if c.pc = 23 then
    (if c.l "gt" = 0 ∨ c.l "gt" = c.l "self" then 5 else ACQ_SLOW n + 12)
  else if c.pc = 26 then ACQ_SLOW n + 11
  else if c.pc = 27 then ACQ_SLOW n + 10
  else if c.pc = 28 then ACQ_SLOW n + 18
  else if c.pc = 29 then ACQ_SLOW n + 17
  else if c.pc = 30 then ACQ_SLOW n + 16
  else if c.pc = 31 then ACQ_SLOW n + 9
  else if c.pc = 32 then ACQ_SLOW n + 8
  else if c.pc = 33 then ACQ_SLOW n + 8
  else 0

theorem wr_busy {c : Cpu} (h : wBusy c.pc) : wr n s c = rank DEPTH s c + 6 := by
  unfold wr; simp only [h, ↓reduceIte]

theorem wr_idle {s' : Sys n} {c : Cpu} (h : ¬ wBusy c.pc) : wr n s' c = wr n s c := by
  unfold wr; simp only [h, ↓reduceIte]

/-- The chain ranking awaits the thread itself wherever it does not
wait unserved. -/
theorem law_self {j m : Fin n} (hu : ¬ unserved s.g (s.cpu j)) : LAw j s m ↔ m = j := by
  show aw (NCLASS + 1) s j m ↔ _
  simp only [aw, hu, ↓reduceIte]

set_option maxRecDepth 100000 in
private theorem tblBusy : allPcs progL.1 598
    (fun p => !(rg 34 49 p || rg 54 94 p))
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q => rg 34 50 q || rg 54 95 q) = true := by
  decide +kernel

/-- **The rank of the way falls.** No step raises it while the
thread stays on its way, and every step of the CPU its chain ranking
awaits lowers it. -/
theorem wr_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (w k : Fin n) (v : Nat)
    (hlo : (s.cpu w).l "lo" ≠ 0) (hw : walkP (s.cpu w).pc)
    (hw' : walkP ((step prog s k v).cpu w).pc) :
    wr n (step prog s k v) ((step prog s k v).cpu w) ≤ wr n s (s.cpu w) ∧
    (LAw w s k → wr n (step prog s k v) ((step prog s k v).cpu w) < wr n s (s.cpu w)) := by
  have hr' := hr.next k v
  by_cases hb : wBusy (s.cpu w).pc
  · by_cases h50 : k = w ∧ (s.cpu w).pc = 50
    · obtain ⟨rfl, hp⟩ := h50
      have hpos := rank_pos DEPTH s (c := s.cpu k) (Or.inl ⟨by omega, by omega⟩)
      have hp' : ((step prog s k v).cpu k).pc = 51 := by step_simp hp prog_eq; simp
      have e1 : wr n (step prog s k v) ((step prog s k v).cpu k) = 5 := by
        unfold wr; simp [hp']
      rw [e1, wr_busy hb]
      exact ⟨by omega, fun _ => by omega⟩
    · have hb' : wBusy ((step prog s k v).cpu w).pc := by
        by_cases hk : w = k
        · subst hk
          have hN := pc_lt_598 hr w
          obtain ⟨ins, hi, ho⟩ := allPcs_get tblBusy hN (by
            unfold wBusy at hb; simp [rg]; omega)
          rw [← progL.2] at hi
          simp only [Bool.and_eq_true, List.all_eq_true] at ho
          have hcpu : (step prog s w v).cpu w = (execInstr s.g (s.cpu w) v ins).2 := by
            rw [step_execOK hi ho.1]; simp only [upd_same]
          have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu w) v ins)
          rw [← hcpu] at hq
          simp [rg] at hq
          unfold walkP at hw'; unfold wBusy; omega
        · rw [step_other k w v hk]; exact hb
      obtain ⟨m', hm', hle, hlt⟩ := (ranked hn w (fun s => wBusy (s.cpu w).pc)
        (fun s h => by unfold wBusy at h; unfold busyP; omega)).step k v hr hb
        (show LMeas w s (rank DEPTH s (s.cpu w)) from Nat.le_refl _) hb'
      unfold LMeas at hm'
      rw [wr_busy hb, wr_busy hb']
      exact ⟨by omega, fun h => by have := hlt h; omega⟩
  · by_cases hk : w = k
    rotate_left
    · rw [step_other k w v hk, wr_idle (s := s) hb]
      refine ⟨Nat.le_refl _, fun h => ?_⟩
      have hu : ¬ unserved s.g (s.cpu w) := fun hu => by
        have := hu.1; unfold waitP at this; unfold wBusy walkP at *; omega
      exact absurd ((law_self hu).1 h).symm hk
    subst hk
    suffices h : wr n (step prog s w v) ((step prog s w v).cpu w) < wr n s (s.cpu w) from
      ⟨by omega, fun _ => h⟩
    have hcase : (s.cpu w).pc = 21 ∨ (s.cpu w).pc = 22 ∨ (s.cpu w).pc = 23 ∨ (s.cpu w).pc = 24 ∨
        (s.cpu w).pc = 25 ∨ (s.cpu w).pc = 26 ∨ (s.cpu w).pc = 27 ∨ (s.cpu w).pc = 28 ∨
        (s.cpu w).pc = 29 ∨ (s.cpu w).pc = 30 ∨ (s.cpu w).pc = 31 ∨ (s.cpu w).pc = 32 ∨
        (s.cpu w).pc = 33 ∨ (s.cpu w).pc = 51 ∨ (s.cpu w).pc = 52 ∨ (s.cpu w).pc = 53 ∨
        (s.cpu w).pc = 253 := by unfold wBusy walkP at *; omega
    have h23 : ∀ (s : Sys n) (c : Cpu), c.pc = 23 → wr n s c ≤ ACQ_SLOW n + 12 := fun s c h => by
      unfold wr; simp [h]; split <;> omega
    have h253 : ∀ (s : Sys n) (c : Cpu), c.pc = 253 → wr n s c ≤ ACQ_SLOW n + 15 := fun s c h => by
      unfold wr; simp [h]; split <;> omega
    have hslow : ∀ c : Cpu, c.pc = 34 → c = (step prog s w v).cpu w →
        wr n (step prog s w v) c ≤ ACQ_SLOW n + 6 := fun c h e => by
      subst e
      have := rank_acq_le hn hr' w ⟨by omega, by omega⟩
      rw [wr_busy (Or.inl ⟨by omega, by omega⟩)]; omega
    rcases hcase with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp
    · -- 21
      by_cases hgo : (s.cpu w).l "go" = 0
      · have hp' : ((step prog s w v).cpu w).pc = 22 := by step_simp hp prog_eq; simp [hgo]
        have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 14 := by unfold wr; simp [hp, hgo]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 13 := by
          unfold wr; simp [hp']
        omega
      · exfalso
        have hp' : ((step prog s w v).cpu w).pc = 254 := by step_simp hp prog_eq; simp [hgo]
        unfold walkP at hw'; omega
    · -- 22
      have hp' : ((step prog s w v).cpu w).pc = 23 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 13 := by unfold wr; simp [hp]
      have := h23 (step prog s w v) _ hp'
      omega
    · -- 23
      by_cases hwin : (s.cpu w).l "gt" = 0 ∨ (s.cpu w).l "gt" = (s.cpu w).l "self"
      · have hp' : ((step prog s w v).cpu w).pc = 24 := by
          step_simp hp prog_eq; rcases hwin with h | h <;> simp [h]
        have e0 : wr n s (s.cpu w) = 5 := by unfold wr; simp [hp, hwin]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 4 := by
          unfold wr; simp [hp']
        omega
      · have hp' : ((step prog s w v).cpu w).pc = 26 := by
          step_simp hp prog_eq; simp at hwin; simp [hwin]
        have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 12 := by unfold wr; simp [hp, hwin]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 11 := by
          unfold wr; simp [hp']
        omega
    · -- 24
      have hp' : ((step prog s w v).cpu w).pc = 25 := by step_simp hp prog_eq; simp
      have hg' : ((step prog s w v).cpu w).l "go" = 1 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = 4 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 3 := by
        unfold wr; simp [hp', hg']
      omega
    · -- 25
      have hp' : ((step prog s w v).cpu w).pc = 253 := by step_simp hp prog_eq; simp
      have hg' : ((step prog s w v).cpu w).l "go" = (s.cpu w).l "go" := by
        step_simp hp prog_eq; simp
      by_cases hgo : (s.cpu w).l "go" = 0
      · have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 16 := by unfold wr; simp [hp, hgo]
        have := h253 (step prog s w v) _ hp'
        omega
      · have e0 : wr n s (s.cpu w) = 3 := by unfold wr; simp [hp, hgo]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 2 := by
          unfold wr; simp [hp', hg', hgo]
        omega
    · -- 26
      have hp' : ((step prog s w v).cpu w).pc = 27 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 11 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 10 := by
        unfold wr; simp [hp']
      omega
    · -- 27
      have hp' : ((step prog s w v).cpu w).pc = 31 := by step_simp hp prog_eq; simp [hlo]
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 10 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 9 := by
        unfold wr; simp [hp']
      omega
    · -- 28
      have hp' : ((step prog s w v).cpu w).pc = 29 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 18 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 17 := by
        unfold wr; simp [hp']
      omega
    · -- 29
      have hp' : ((step prog s w v).cpu w).pc = 30 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 17 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 16 := by
        unfold wr; simp [hp']
      omega
    · -- 30
      have hp' : ((step prog s w v).cpu w).pc = 253 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 16 := by unfold wr; simp [hp]
      have := h253 (step prog s w v) _ hp'
      omega
    · -- 31
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 9 := by unfold wr; simp [hp]
      have hp' : ((step prog s w v).cpu w).pc = 32 ∨ ((step prog s w v).cpu w).pc = 33 := by
        step_simp hp prog_eq
        by_cases hsp : (s.cpu w).l "sp" < 3 <;> simp [hsp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 8 := by
        unfold wr; rcases hp' with h | h <;> simp [h]
      omega
    · -- 32
      have hp' : ((step prog s w v).cpu w).pc = 34 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 8 := by unfold wr; simp [hp]
      have := hslow _ hp' rfl
      omega
    · -- 33
      have hp' : ((step prog s w v).cpu w).pc = 34 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 8 := by unfold wr; simp [hp]
      have := hslow _ hp' rfl
      omega
    · -- 51
      have hp' : ((step prog s w v).cpu w).pc = 52 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = 5 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 4 := by
        unfold wr; simp [hp']
      omega
    · -- 52
      have hp' : ((step prog s w v).cpu w).pc = 53 := by step_simp hp prog_eq; simp
      have hg' : ((step prog s w v).cpu w).l "go" = 1 := by step_simp hp prog_eq; simp
      have e0 : wr n s (s.cpu w) = 4 := by unfold wr; simp [hp]
      have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 3 := by
        unfold wr; simp [hp', hg']
      omega
    · -- 53
      have hp' : ((step prog s w v).cpu w).pc = 253 := by step_simp hp prog_eq; simp
      have hg' : ((step prog s w v).cpu w).l "go" = (s.cpu w).l "go" := by
        step_simp hp prog_eq; simp
      by_cases hgo : (s.cpu w).l "go" = 0
      · have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 16 := by unfold wr; simp [hp, hgo]
        have := h253 (step prog s w v) _ hp'
        omega
      · have e0 : wr n s (s.cpu w) = 3 := by unfold wr; simp [hp, hgo]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 2 := by
          unfold wr; simp [hp', hg', hgo]
        omega
    · -- 253
      have hp' : ((step prog s w v).cpu w).pc = 21 := by step_simp hp prog_eq; simp
      have hg' : ((step prog s w v).cpu w).l "go" = (s.cpu w).l "go" := by
        step_simp hp prog_eq; simp
      by_cases hgo : (s.cpu w).l "go" = 0
      · have e0 : wr n s (s.cpu w) = ACQ_SLOW n + 15 := by unfold wr; simp [hp, hgo]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = ACQ_SLOW n + 14 := by
          unfold wr; simp [hp', hg', hgo]
        omega
      · have e0 : wr n s (s.cpu w) = 2 := by unfold wr; simp [hp, hgo]
        have e1 : wr n (step prog s w v) ((step prog s w v).cpu w) = 1 := by
          unfold wr; simp [hp', hg', hgo]
        omega

private theorem walk_cases {p : Nat} (hw : walkP p) (hb : ¬ wBusy p) :
    p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨
    p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 253 := by
  unfold wBusy walkP at *; omega

theorem wr_bounds {c : Cpu} (hw : walkP c.pc) (hb : ¬ wBusy c.pc) :
    0 < wr n s c ∧ wr n s c ≤ ACQ_SLOW n + 18 := by
  rcases walk_cases hw hb with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp <;> unfold wr <;> simp only [hp] <;> simp <;> (try split) <;> omega

theorem wr_pos {c : Cpu} (hw : walkP c.pc) : 0 < wr n s c := by
  by_cases hb : wBusy c.pc
  · rw [wr_busy hb]; omega
  · exact (wr_bounds hw hb).1

/-- The rank of the way is within the statement's `LOSS_OWN + SLOW`. -/
theorem wr_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (w : Fin n)
    (hw : walkP (s.cpu w).pc) : wr n s (s.cpu w) ≤ LOSS_OWN + ACQ_SLOW n := by
  have hI := inv_reach hr
  by_cases hb : wBusy (s.cpu w).pc
  · rw [wr_busy hb]
    have : rank DEPTH s (s.cpu w) ≤ ACQ_SLOW n := by
      by_cases h48 : (s.cpu w).pc ≤ 48
      · exact rank_acq_le hn hr w ⟨by unfold wBusy at hb; omega, h48⟩
      · have hout : outerP (s.cpu w).pc := by unfold wBusy at hb; unfold outerP; omega
        have hoc := (hI.cpu w).ocK (Or.inl (by unfold outerP at hout; omega))
        have h1 := rank_le hn hr DEPTH w ((s.cpu w).l "oc") (Or.inl ⟨Or.inl hout, rfl⟩)
        have h2 := ten_anti n (a := 1) (b := (s.cpu w).l "oc") (by omega)
        unfold ACQ_SLOW; omega
    unfold LOSS_OWN; omega
  · have := (wr_bounds (n := n) (s := s) hw hb).2
    unfold LOSS_OWN; omega

/-! ## The two budgets -/

/-- Every reached state is reached under W5's budget from some
start of it: the budget only counts. -/
theorem preach_lock (l : Nat) (w : Fin n) (hr : Reach prog (init n) s) :
    ∀ A, ∃ A0, PReach prog (lockPrio l w) A0 (init n) A s := by
  induction hr with
  | refl => exact fun A => ⟨A, .refl⟩
  | @next s0 k v _ ih =>
    intro A
    by_cases ha : arrives l (s0.g "tpri" (w.val + 1)) (w.val + 1) s0 k
    · obtain ⟨A0, h⟩ := ih (A + 1)
      exact ⟨A0, h.next k v (fun _ => by omega) ⟨fun _ => rfl, fun h' => absurd ha h'⟩⟩
    · obtain ⟨A0, h⟩ := ih A
      exact ⟨A0, h.next k v (fun h' => absurd h' ha) ⟨fun h' => absurd h' ha, fun _ => rfl⟩⟩

/-- While the thread waits having lost, a step the budget from the
loss allows W5's budget allows, and leaves no less of. -/
theorem loss_lock (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w k : Fin n}
    {A A' v : Nat} (hP : WaitsLost s l w) (hok : (lossPrio l w).ok A s k v)
    (hnx : (lossPrio l w).next A s k v A') :
    ∃ A'', (lockPrio l w).ok A s k v ∧ (lockPrio l w).next A s k v A'' ∧ A' ≤ A'' := by
  simp only [lossPrio] at hok hnx
  simp only [lockPrio]
  by_cases hLW : LostWalking s l w
  · have key : arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k →
        k ≠ w ∧ arrivesAny l w s k := fun ha => by
      have hpc : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 ∨ linkM (s.cpu k).pc := by
        rcases ha.1 with h | h
        · have := h.1; omega
        · have := h.1; unfold linkM; omega
      refine ⟨fun e => ?_, ha.1, p_lt hn hr k hpc⟩
      subst e
      have h1 := waits_not_enrol hn hr hP
      have h2 := hLW.2.2
      unfold linkM at hpc; omega
    by_cases ha : arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k
    · obtain ⟨hkw, hany⟩ := key ha
      have h0 := hok.1 hLW hkw hany
      have h1 := hnx.1 (Or.inl ⟨hLW, hkw, hany⟩)
      exact ⟨A - 1, fun _ => h0, ⟨fun _ => by omega, fun h => absurd ha h⟩, by omega⟩
    · refine ⟨A, fun h => absurd h ha, ⟨fun h => absurd h ha, fun _ => rfl⟩, ?_⟩
      by_cases hch : (LostWalking s l w ∧ k ≠ w ∧ arrivesAny l w s k) ∨
          (¬ LostWalking s l w ∧ arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k)
      · have := hnx.1 hch; omega
      · have := hnx.2 hch; omega
  · refine ⟨A', hok.2 hLW, ⟨fun ha => hnx.1 (Or.inr ⟨hLW, ha⟩), fun ha => hnx.2 ?_⟩, Nat.le_refl _⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hLW h
    · exact ha h

theorem bmeas_anti {S D l : Nat} {w : Fin n} {A A' r : Nat} (h : A' ≤ A)
    (hm : BMeas S D l w A s r) : BMeas S D l w A' s r := by
  obtain ⟨T, r1, ⟨a, u, hA, hu, hle⟩, hph, hb⟩ := hm
  exact ⟨T, r1, ⟨a, u, hA, hu, by omega⟩, hph, hb⟩

/-- W5's measure where the wait stands, from the threads ahead. -/
theorem bmeas_of (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    {w : Fin n} (hP : WaitsLost s l w ∧ GoodOp s ∧ NoNest s l) {a u : Nat} (A : Nat)
    (hA : Ahead s l w a) (hu : Quiet s l w ∨ u = 1) :
    BMeas S D l w A s ((a + u + A + 1) * (ACQ_OWED_MAX n S D + 1)) := by
  have hph : ∃ r1, Ph S D l s r1 ∧ r1 ≤ ACQ_OWED_MAX n S D + 1 := by
    by_cases hacq : acq s l
    · exact ⟨_, Or.inr ⟨hacq, rfl⟩, Nat.le_refl _⟩
    · obtain ⟨r1, h1, h2⟩ := ameas_init hn hr true S D (waits_want hn hr hP hacq)
      exact ⟨r1, Or.inl ⟨waits_want hn hr hP hacq, h1, h2⟩, by unfold ACQ_OWED_MAX; omega⟩
  obtain ⟨r1, hph1, hr1⟩ := hph
  refine ⟨a + u + A + 1, r1, ⟨a, u, hA, hu, Nat.le_refl _⟩, hph1, ?_⟩
  have e : (a + u + A + 1) * (ACQ_OWED_MAX n S D + 1) =
      (a + u + A) * (ACQ_OWED_MAX n S D + 1) + (ACQ_OWED_MAX n S D + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e2 : a + u + A + 1 - 1 = a + u + A := by omega
  rw [e, e2]; omega

/-! ## The threads ahead, from the queue's length -/

theorem placed_lt {l q τ p : Nat} (h : Placed s l q τ p) :
    p + better s l q + 1 ≤ (waiters s l).length := by
  obtain ⟨hq, pre, post, e, hp⟩ := h
  have h1 := upto_le_waiters s l hq
  unfold upto at h1
  rw [e] at h1
  simp at h1
  omega

/-- Nobody is ahead of a waiter beyond the whole queue. -/
theorem ahead_len (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (l : Nat) (w : Fin n) :
    Ahead s l w (waiters s l).length :=
  ⟨fun q p h => by have := placed_lt h; omega,
   fun m hm => upto_le_waiters s l (p_lt_move hn hr m (by have := hm.1; omega))⟩

/-- A thread under its own lock's chain is not being moved. -/
theorem not_moved (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w : Fin n}
    (hwl : (s.cpu w).l "l" = l) (hout : 54 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 95) (m : Fin n) :
    ¬ movingW (s.cpu m) (w.val + 1) l := fun hm => by
  have hI := inv_reach hr
  have h1 := outHolds hI (c := w) (Or.inr ⟨hout.1, by omega⟩)
  obtain ⟨h2, -⟩ := move_holds hn hr m (by have := hm.1; omega)
  rw [hm.2.2] at h2; rw [hwl] at h1
  have e := chain_exclusive hr w m _ h1 h2
  subst e
  have := hm.1; omega

/-! ## The ranking from the loss -/

set_option maxRecDepth 100000 in
private theorem tbl92 : allPcs progL.1 598 (fun p => p == 5 || rg 91 93 p)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q => q != 92 && q != 94) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem tbl95 : allPcs progL.1 598 (fun p => !((rg 21 93 p || p == 253)))
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q => !(rg 95 250 q)) = true := by
  decide +kernel

/-- The thread comes to stand at 92 or 94 from its link only. -/
theorem into92 (hr : Reach prog (init n) s) (w : Fin n) (v : Nat) (h5 : (s.cpu w).pc ≠ 5)
    (hp : ¬ (91 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 93)) :
    ¬ (((step prog s w v).cpu w).pc = 92 ∨ ((step prog s w v).cpu w).pc = 94) := by
  have hN := pc_lt_598 hr w
  obtain ⟨ins, hi, ho⟩ := allPcs_get tbl92 hN (by simp [rg, h5]; omega)
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true, List.all_eq_true] at ho
  have hcpu : (step prog s w v).cpu w = (execInstr s.g (s.cpu w) v ins).2 := by
    rw [step_execOK hi ho.1]; simp only [upd_same]
  have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu w) v ins)
  rw [← hcpu] at hq
  simp [rg] at hq
  omega

/-- On its way the thread comes to its sleep from its link's last
store only. -/
theorem into95 (hr : Reach prog (init n) s) (w : Fin n) (v : Nat) (hw : walkP (s.cpu w).pc)
    (hp : (s.cpu w).pc ≠ 94) :
    ¬ (95 ≤ ((step prog s w v).cpu w).pc ∧ ((step prog s w v).cpu w).pc ≤ 250) := by
  have hN := pc_lt_598 hr w
  obtain ⟨ins, hi, ho⟩ := allPcs_get tbl95 hN (by unfold walkP at hw; simp [rg]; omega)
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true, List.all_eq_true] at ho
  have hcpu : (step prog s w v).cpu w = (execInstr s.g (s.cpu w) v ins).2 := by
    rw [step_execOK hi ho.1]; simp only [upd_same]
  have hq := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu w) v ins)
  rw [← hcpu] at hq
  simp [rg] at hq
  omega

/-- A link into the queue by another, while the thread is on its
way, is an arrival the budget from the loss counts: a walk's link is
not of the thread itself, which holds the lock's chain once it is
enrolled. -/
theorem links_any (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {w k : Fin n}
    (hLW : LostWalking s l w) (hkw : k ≠ w) (hq : linksQ l s k) : arrivesAny l w s k := by
  have hI := inv_reach hr
  rcases hq with ⟨hpc, hl⟩ | ⟨hL, hl2⟩
  · exact ⟨Or.inl ⟨hpc, hl⟩, p_lt hn hr k (by omega)⟩
  · refine ⟨Or.inr ⟨by unfold linkM at hL; omega, hl2, fun ho => ?_⟩,
      p_lt hn hr k (Or.inr (Or.inr hL))⟩
    obtain ⟨h2, hon⟩ := move_holds hn hr k (by unfold linkM at hL; omega)
    rw [ho, hl2] at hon
    have hl1 : 1 ≤ l := by
      rw [← hLW.1]; exact ((hI.cpu w).lRange (by have := hLW.2.2; omega)).1
    obtain ⟨⟨h57, h250⟩, -⟩ := asleep_above hn hr w (by rw [hon]; omega)
    have h1 := outHolds hI (c := w) (Or.inr ⟨by omega, by have := hLW.2.2; omega⟩)
    rw [hLW.1] at h1; rw [hl2] at h2
    exact hkw (chain_exclusive hr w k _ h1 h2).symm

/-- The queue, less the thread itself between its link and its
link's last store. -/
noncomputable def cq (s : Sys n) (l : Nat) (w : Fin n) : Nat :=
  (waiters s l).length - (if (s.cpu w).pc = 92 ∨ (s.cpu w).pc = 94 then 1 else 0)

theorem cq_in {l : Nat} {w : Fin n} (h : (s.cpu w).pc = 92 ∨ (s.cpu w).pc = 94) :
    cq s l w = (waiters s l).length - 1 := by
  unfold cq; simp only [h, ↓reduceIte]

theorem cq_out {l : Nat} {w : Fin n} (h : ¬ ((s.cpu w).pc = 92 ∨ (s.cpu w).pc = 94)) :
    cq s l w = (waiters s l).length := by
  unfold cq; simp only [h, ↓reduceIte]; omega

/-- The measure W5' descends by: on the way to the queue, the rank of
the way and a whole W5 from the queue as it may stand at the link;
then W5's. -/
def LMs (S D l : Nat) (w : Fin n) (A : Nat) (s : Sys n) (r : Nat) : Prop :=
  (LostWalking s l w ∧ ¬ Handed s l w ∧ ∃ a, cq s l w ≤ a ∧
      wr n s (s.cpu w) + (a + A + 2) * (ACQ_OWED_MAX n S D + 1) ≤ r) ∨
  (WaitsLost s l w ∧ BMeas S D l w A s r)

theorem lost_ranked (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D) (l : Nat)
    (w : Fin n) (A0 : Nat) :
    PRanked prog (lossPrio l w) A0 (init n)
      (fun s => WaitsFromLoss s l w ∧ GoodOp s ∧ NoNest s l)
      (WAw' LAw (AAw S D l) l w) (LMs S D l w) where
  pos := by
    rintro A s r hpr hP (⟨hLW, -, a, -, hle⟩ | ⟨hWL, hBM⟩)
    · have := wr_pos (n := n) (s := s) (c := s.cpu w) hLW.2.2; omega
    · obtain ⟨A00, h⟩ := preach_lock l w hpr.reach A
      exact (bounded_ranked hn hS hD l w A00).pos h ⟨hWL, hP.2⟩ hBM
  step := by
    rintro A A' s r k v hpr hP hM hok hnext hP'
    have hr := hpr.reach
    have hr' := hr.next k v
    have hn8 : n ≤ WS_MAX_CPUS := by unfold WS_MAX_CPUS; unfold MAX_CPUS at hn; exact hn
    rcases hM with ⟨hLW, hnH, a, hca, hle⟩ | ⟨hWL, hBM⟩
    rotate_left
    · -- waiting on the queue or handed: W5's ranking
      have hWL' : WaitsLost (step prog s k v) l w := by
        by_cases h : WaitsLost (step prog s k v) l w
        · exact h
        · exfalso
          obtain ⟨hkw, hp, -⟩ := waiter_exit n hn8 s hr w l k v hWL h
          subst hkw
          rcases hP'.1 with h' | h'
          · have hp' : ((step prog s k v).cpu k).pc = 255 := by step_simp hp prog_eq; simp
            have := h'.2.2; omega
          · exact h h'
      obtain ⟨A'', hok2, hnx2, hAle⟩ := loss_lock hn hr hWL hok hnext
      obtain ⟨A00, hpr2⟩ := preach_lock l w hr A
      obtain ⟨r', hM', hle', hlt'⟩ := (bounded_ranked hn hS hD l w A00).step k v hpr2
        ⟨hWL, hP.2⟩ hBM hok2 hnx2 ⟨hWL', hP'.2⟩
      refine ⟨r', Or.inr ⟨hWL', bmeas_anti hAle hM'⟩, hle', fun haw => hlt' ?_⟩
      rcases haw with ⟨hLW, hnH, -⟩ | ⟨-, h⟩
      · exfalso
        rcases hWL with h | h
        · have := hLW.2.2; have := h.2.1; have := h.2.2.1; omega
        · exact hnH h
      · exact h
    · -- on the way
      have hlo := hLW.2.1
      have hwp : walkP (s.cpu w).pc := hLW.2.2
      have hpos := wr_pos (n := n) (s := s) (c := s.cpu w) hwp
      simp only [lossPrio] at hnext
      have hA' : A' ≤ A := by
        by_cases hch : (LostWalking s l w ∧ k ≠ w ∧ arrivesAny l w s k) ∨
            (¬ LostWalking s l w ∧ arrives l (s.g "tpri" (w.val + 1)) (w.val + 1) s k)
        · have := hnext.1 hch; omega
        · have := hnext.2 hch; omega
      have hc1 : (waiters s l).length ≤ cq s l w + 1 := by unfold cq; split <;> omega
      -- the queue against the budget, after the step
      have hF : (waiters (step prog s k v) l).length + A' ≤ a + A + 1 ∧
          (walkP ((step prog s k v).cpu w).pc → cq (step prog s k v) l w + A' ≤ a + A) := by
        by_cases hk : k = w
        · subst hk
          by_cases hq : linksQ l s k
          · have hpc : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 := by
              rcases hq with h | h
              · exact h.1
              · have := h.1; unfold linkM at this; unfold walkP at hwp; omega
            have hlen := len_step hn hr l k v 1 (fun _ => Nat.le_refl _)
            have hc0 := cq_out (s := s) (l := l) (w := k) (by omega)
            have hp' : ((step prog s k v).cpu k).pc = 92 ∨ ((step prog s k v).cpu k).pc = 94 := by
              rcases hpc with h | h
              · have : ((step prog s k v).cpu k).pc = 92 := by step_simp h prog_eq; simp
                omega
              · have : ((step prog s k v).cpu k).pc = 94 := by step_simp h prog_eq; simp
                omega
            have hc' := cq_in (s := step prog s k v) (l := l) (w := k) hp'
            exact ⟨by omega, fun _ => by omega⟩
          · have hlen := len_step hn hr l k v 0 (fun h => absurd h hq)
            refine ⟨by omega, fun hw' => ?_⟩
            by_cases h92 : (s.cpu k).pc = 92
            · have hp' : ((step prog s k v).cpu k).pc = 94 := by step_simp h92 prog_eq; simp
              have hc' := cq_in (s := step prog s k v) (l := l) (w := k) (by omega)
              have hc0 := cq_in (s := s) (l := l) (w := k) (by omega)
              omega
            · by_cases h94 : (s.cpu k).pc = 94
              · exfalso
                have hp' : ((step prog s k v).cpu k).pc = 95 := by step_simp h94 prog_eq; simp
                unfold walkP at hw'; omega
              · have hno : ¬ (91 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 93) := fun h => by
                  have : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 := by omega
                  exact hq (Or.inl ⟨this, hLW.1⟩)
                have hn92 := into92 hr k v (by unfold walkP at hwp; omega) hno
                have hc' := cq_out (s := step prog s k v) (l := l) (w := k) hn92
                have hc0 := cq_out (s := s) (l := l) (w := k) (by omega)
                omega
        · have hpcw : ((step prog s k v).cpu w).pc = (s.cpu w).pc := by
            rw [step_other k w v (fun e => hk e.symm)]
          have hcc : ∀ x, (waiters (step prog s k v) l).length ≤ (waiters s l).length + x →
              cq (step prog s k v) l w ≤ cq s l w + x := fun x hx => by
            by_cases hin : (s.cpu w).pc = 92 ∨ (s.cpu w).pc = 94
            · rw [cq_in hin, cq_in (s := step prog s k v) (by rw [hpcw]; exact hin)]; omega
            · rw [cq_out hin, cq_out (s := step prog s k v) (by rw [hpcw]; exact hin)]; omega
          by_cases hq : linksQ l s k
          · have hany := links_any hn hr hLW hk hq
            have hb := hnext.1 (Or.inl ⟨hLW, hk, hany⟩)
            have hlen := len_step hn hr l k v 1 (fun _ => Nat.le_refl _)
            have := hcc 1 hlen
            exact ⟨by omega, fun _ => by omega⟩
          · have hlen := len_step hn hr l k v 0 (fun h => absurd h hq)
            have := hcc 0 hlen
            exact ⟨by omega, fun _ => by omega⟩
      by_cases hWL' : WaitsLost (step prog s k v) l w
      · -- the link's last store, or the gate won: W5's measure starts
        have hmul : ∀ T, T ≤ a + A + 2 →
            T * (ACQ_OWED_MAX n S D + 1) < r := fun T hT => by
          have := Nat.mul_le_mul_right (ACQ_OWED_MAX n S D + 1) hT
          omega
        by_cases hH' : Handed (step prog s k v) l w
        · have hb := bmeas_of hn hr' S D ⟨hWL', hP'.2⟩ A' (ahead_len hn hr' l w) (u := 0)
            (Or.inl (Or.inr (Or.inl hH'.2.1)))
          have := hmul ((waiters (step prog s k v) l).length + 0 + A' + 1) (by omega)
          exact ⟨_, Or.inr ⟨hWL', hb⟩, by omega, fun _ => this⟩
        · have hLA' : LostAsleep (step prog s k v) l w := by
            rcases hWL' with h | h
            · exact h
            · exact absurd h hH'
          have hkw : k = w := by
            apply Classical.byContradiction
            intro hk
            have := hLA'.2.1; have := hLA'.2.2.1
            rw [step_other k w v (fun e => hk e.symm)] at *
            unfold walkP at hwp; omega
          subst hkw
          have h94 : (s.cpu k).pc = 94 := by
            apply Classical.byContradiction
            intro h
            exact into95 hr k v hwp h ⟨hLA'.2.1, hLA'.2.2.1⟩
          have hp' : ((step prog s k v).cpu k).pc = 95 := by step_simp h94 prog_eq; simp
          have hnm := not_moved hn hr' hLA'.1 ⟨by omega, by omega⟩
          have hAh : Ahead (step prog s k v) l k ((waiters (step prog s k v) l).length - 1) :=
            ⟨fun q p h => by have := placed_lt h; omega, fun m hm => absurd hm (hnm m)⟩
          have hb := bmeas_of hn hr' S D ⟨hWL', hP'.2⟩ A' hAh (u := 1) (Or.inr rfl)
          have hlen := len_step hn hr l k v 0 (fun h => by
            rcases h with h | h
            · have := h.1; omega
            · have := h.1; unfold linkM at this; omega)
          have hc0 := cq_in (s := s) (l := l) (w := k) (by omega)
          have := hmul ((waiters (step prog s k v) l).length - 1 + 1 + A' + 1) (by omega)
          exact ⟨_, Or.inr ⟨hWL', hb⟩, by omega, fun _ => this⟩
      · have hLW' : LostWalking (step prog s k v) l w := by
          rcases hP'.1 with h | h
          · exact h
          · exact absurd h hWL'
        have hnH' : ¬ Handed (step prog s k v) l w := fun h => hWL' (Or.inr h)
        obtain ⟨hwr1, hwr2⟩ := wr_step hn hr w k v hlo hwp hLW'.2.2
        have hq := hF.2 hLW'.2.2
        have hm := Nat.mul_le_mul_right (ACQ_OWED_MAX n S D + 1)
          (show cq (step prog s k v) l w + A' + 2 ≤ a + A + 2 by omega)
        refine ⟨_, Or.inl ⟨hLW', hnH', _, Nat.le_refl _, Nat.le_refl _⟩, by omega, fun haw => ?_⟩
        have hlaw : LAw w s k := by
          rcases haw with ⟨-, -, h⟩ | ⟨h, -⟩
          · exact h
          · rcases h with h | h
            · exact absurd hLW h
            · exact absurd h hnH
        have := hwr2 hlaw
        omega

/-- **W5'. The bound for a thread that has lost once, from the
loss**, at its instance:
`LostBounded n LAw AAw (LEND_WAIT n 1 + LEND_SECTION_MAX n 1)
(ACQ_OWED_MAX n)` of concurrency/gatelock2_ws.lean. From the step
that sets `lo` to the thread's taking of the lock, `GoodOp` and
`NoNest` holding, those awaited take at most
`LOSS_OWN + SLOW + WAITER_MAX (ACQ_OWED_MAX n S D) R A` steps between
them. -/
theorem lost_bounded (n : Nat) :
    LostBounded n LAw AAw (LEND_WAIT n 1 + LEND_SECTION_MAX n 1) (ACQ_OWED_MAX n) := by
  intro hn8 S D hS hD l w A0 A R s hpr hAL σ c hpaced haw
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  have hr := hpr.reach
  by_cases hP : WaitsFromLoss s l w ∧ GoodOp s ∧ NoNest s l
  · by_cases hWL : WaitsLost s l w
    · have hA : Ahead s l w R := by
        refine ⟨hAL.2.1, fun m hm => ?_⟩
        obtain ⟨-, hon⟩ := move_holds hn hr m (by have := hm.1; omega)
        rw [hm.2.1, hm.2.2] at hon
        have h1 := hAL.2.2 hon (fun q p => moving_not_placed hn hr hm l q p)
        have h2 := upto_le_waiters s l (p_lt_move hn hr m (by have := hm.1; omega))
        omega
      have hb := bmeas_of hn hr S D ⟨hWL, hP.2⟩ A hA (u := 1) (Or.inr rfl)
      have := (lost_ranked hn hS hD l w A0).bound hpr (Or.inr ⟨hWL, hb⟩) hpaced haw
      unfold WAITER_MAX
      have e : R + 1 + A + 1 = R + A + 2 := by omega
      rw [e] at this; omega
    · have hLW : LostWalking s l w := by
        rcases hP.1 with h | h
        · exact h
        · exact absurd h hWL
      have hnH : ¬ Handed s l w := fun h => hWL (Or.inr h)
      have h1 := wr_le hn hr w hLW.2.2
      have h2 : cq s l w ≤ R := by
        have := hAL.1 hLW; unfold cq; omega
      have := (lost_ranked hn hS hD l w A0).bound hpr
        (Or.inl ⟨hLW, hnH, R, h2, Nat.le_refl _⟩) hpaced haw
      unfold WAITER_MAX; unfold ACQ_SLOW at h1
      omega
  · have := haw.zero_of_done hP; omega

/-- info: 'Concurrency.GateLock2.lost_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lost_bounded

end Concurrency.GateLock2
