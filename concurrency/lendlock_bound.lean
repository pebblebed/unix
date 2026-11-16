-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_rank
import concurrency.lendlock_wake
import model.Progress

/-!
# concurrency/lendlock_bound.lean

The lending lock's liveness bound, of concurrency/lendlock.lean's
listing (PLAN.md, "G8m"; "G8g", what switching lending on needs, (d)
and the order's (4)): a chain lock's section, the walk in it, is
bounded; a waiter for a chain is served within a ranking by the
locks' rank; a popper finishes; the move is bounded; and a released
lock's wake is made within their sum. Proof-only: the listing is a
model and nothing is printed.

concurrency/adaptive_bound.lean bounds the FIFO's wake over
adaptive.lean's abstract turnstile: one chain lock held, no other
taken, a tenure of at most CHAIN = 19 steps. The listing's block
path holds its lock's chain across the walk, and the walk takes a
second chain at every hop, above every chain it holds
(concurrency/lendlock_order.lean, `lock_order`). So a tenure waits,
and what it waits for is a tenure of a higher chain that may wait
again. The count is in model/Progress.lean's form, the ranking by
recursion on that order.

The rank (`rank d s c`). A CPU's own rank (concurrency/
lendlock_rank.lean, `own`) and, while it waits for a chain with a
ticket not yet served (`unserved`), the cost of every CPU ahead of
it there (`cost`): the rank of the chain's holder, or of the waiter
whose ticket is being served; a whole tenure, `LEND_SECTION_MAX n b`,
for each CPU waiting with an earlier ticket. `d` is the depth of
waits counted; a chain of waits ascends, so `DEPTH = NLOCKS + 1`
counts them all.

Whom a CPU waits on (`aw`): itself; or, waiting unserved, whom the
CPU with the ticket being served at its chain waits on.

What is proved, of every state the listing reaches on at most
MAX_CPUS CPUs (`n ≤ MAX_CPUS`, the family's bound) and of every
trace from such a state, under SC:

* `rank_step`: no step of any CPU raises the rank of a busy CPU, and
  a step of a CPU it waits on lowers it. By induction on the depth:
  `cost_step`, the same of each CPU's cost to a waiter, over the four
  kinds of step (`step_facts`).
* `rank_le`: a CPU that holds chain `b`, or has the ticket being
  served there, has rank at most `LEND_SECTION_MAX n b` (`own_le`:
  its own rank and the wait it is in fit under the tenure, because
  the chain it waits for is above `b`).
* `tickets_held` (`Tk`): the ticket being served at a chain and every
  ticket drawn after it are held, by a waiter or by the holder; so
  `awaited_exists`: a busy CPU waits on some CPU that is not itself
  waiting unserved. The bounds are not met by standing still.
* `tenure_bounded` (the walk's section): while a CPU holds chain `b`
  or has the ticket served there, the CPUs it waits on take at most
  `LEND_SECTION_MAX n b` steps between them.
* `wait_bounded` (the wait for a chain): while a CPU waits unserved
  for chain `b`, at most `LEND_WAIT n b`.
* `pop_bounded` (the popper): from the serve of its ticket (248) to
  its release of the chain (343), the wake's compare-and-swap (335)
  on the way, a releaser takes at most `LEND_POP` steps, all its own
  (`pop_awaits`).
* `move_bounded`: the move (189 to 212) is at most `LEND_MOVE` steps
  of the mover.
* `wake_bounded`, the stand-in for adaptive_bound.lean's theorem of
  that name: from a releaser's clear of the owner word of lock `b`
  to its wake's compare-and-swap, the CPUs it waits on take at most
  `LEND_WAIT n b + LEND_POP` steps between them.

What the last is and is not. It is of a release begun. The FIFO's
theorem counts from "a thread is enrolled" through the holder's
section `S` and its stretch off its CPU `D`; adaptive.lean's test
holds a lock for one label, and this listing's test holds it for as
long as it chooses, taking locks above it and going off its CPU in
between, which no state bounds. So the hypothesis that the lock is
released is the caller's here, as it is in concurrency/
lendlock_wake.lean's `woken_within`, which counts the releases a
sleeper waits through; this module bounds each. The FIFO's other
hypothesis, a good pick, is not needed: the pop takes the queue's
head (concurrency/lendlock_fifo.lean, `pop_first`). And "woken" is
the compare-and-swap at 335, which finds its thread BLOCKED
(concurrency/lendlock_lists.lean, `wake_finds_blocked`); with a
thread queued on the lock the release does not leave by the fast
path or with no turnstile (`flight_keep`).

Counted as model/Progress.lean counts (`Awaited`): steps of the CPUs
waited on while the goal is pending. The model has no scheduler, so
that a CPU waited on runs is the scheduler's: in the kernel a chain
lock's section runs with preemption off, and a releaser between its
clear and its `preempt_disable` (236 to 240) can be preempted, which
the listing's test does not do and this bound does not count.

Assumptions beyond the model: the listing's (one thread a CPU; the
test nests locks upward; a level below NPRIO); at most MAX_CPUS
CPUs; sequential consistency
(the bounds are counts over traces and are stated of this semantics'
traces only).

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

instance (c : Cpu) (b : Nat) : Decidable (Holds c b) := by unfold Holds; infer_instance
instance (g : Store) (c : Cpu) : Decidable (unserved g c) := by unfold unserved; infer_instance

/-- Has the ticket being served at chain `b`: holds the chain, or
waits for it with the ticket its owner word shows. -/
def serving (g : Store) (c : Cpu) (b : Nat) : Prop :=
  Holds c b ∨ (waitP c.pc ∧ wch c = b ∧ g "lk_owner" b = c.l "tk")

/-- What a CPU of rank `ρ` costs a waiter for chain `b` with ticket
`t`: its rank while it holds `b` or has the ticket being served, a
whole tenure while it waits with an earlier ticket, else nothing. -/
def cost (n : Nat) (g : Store) (ρ : Cpu → Nat) (b t : Nat) (ck : Cpu) : Nat :=
  if Holds ck b then ρ ck
  else if waitP ck.pc ∧ wch ck = b ∧ ck.l "tk" < t then
    (if g "lk_owner" b = ck.l "tk" then ρ ck else LEND_SECTION_MAX n b)
  else 0

/-- **The rank.** A CPU's own rank and, while it waits unserved for
a chain, the cost of every CPU ahead of it there; `d` bounds the
depth of the waits counted. -/
def rank : Nat → Sys n → Cpu → Nat
  | 0, s, c => own n s.g c
  | d + 1, s, c => own n s.g c +
      if unserved s.g c then cpuSum s.cpu (cost n s.g (rank d s) (wch c) (c.l "tk")) else 0

/-- **Whom CPU `j` waits on**: itself, or, while it waits unserved,
whom the CPU with the ticket being served at its chain waits on. -/
def aw : Nat → Sys n → Fin n → Fin n → Prop
  | 0, s, j, m => ¬ unserved s.g (s.cpu j) ∧ m = j
  | d + 1, s, j, m =>
      if unserved s.g (s.cpu j) then
        ∃ k, serving s.g (s.cpu k) (wch (s.cpu j)) ∧ aw d s k m
      else m = j

theorem rank_ge_own (d : Nat) (s : Sys n) (c : Cpu) : own n s.g c ≤ rank d s c := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ d => unfold rank; omega

theorem Holds.busy {c : Cpu} {b : Nat} (h : Holds c b) : busyP c.pc := by
  unfold Holds outerP relP hopNewP hopOldP at h; unfold busyP; omega

theorem waitP_busy {p : Nat} (h : waitP p) : busyP p := by
  unfold waitP at h; unfold busyP; omega

theorem serving.busy {g : Store} {c : Cpu} {b : Nat} (h : serving g c b) : busyP c.pc :=
  h.elim Holds.busy (fun h => waitP_busy h.1)

theorem own_pos {g : Store} {c : Cpu} (h : busyP c.pc) : 0 < own n g c := by
  rw [own_busy h]
  have := st_pos c.pc (by unfold busyP at h; omega) (busyB_iff.2 h)
  omega

theorem rank_pos (d : Nat) (s : Sys n) {c : Cpu} (h : busyP c.pc) : 0 < rank d s c :=
  Nat.lt_of_lt_of_le (own_pos h) (rank_ge_own d s c)

theorem wch_hop {c : Cpu} (h : hopP c.pc) : wch c = c.l "ch" := by
  unfold wch; simp [h]

theorem wch_own {c : Cpu} (h : ¬ hopP c.pc) : wch c = c.l "b" := by
  unfold wch; simp [h]

/-! ## The bound of a tenure -/

theorem tScan_le (k hi lo : Nat) : tScan k hi lo ≤ LVL * hi := by
  unfold tScan
  (repeat' split) <;> first | exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) | omega

theorem tHop_cases (n : Nat) (c : Cpu) :
    (22 ≤ c.pc ∧ c.pc ≤ 81 → tHop n (kH c.pc) c = hopG n (c.l "l")) ∧
    ((82 ≤ c.pc ∧ c.pc ≤ 170) ∨ c.pc = 214 → tHop n (kH c.pc) c = hopG n (c.l "x")) ∧
    (171 ≤ c.pc ∧ c.pc ≤ 213 → tHop n (kH c.pc) c = hopG n (c.l "l2")) ∧
    (c.pc < 22 ∨ 215 ≤ c.pc → tHop n (kH c.pc) c = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold tHop kH <;>
    (repeat' split) <;> omega

theorem ten_anti (n : Nat) {a b : Nat} (h : a ≤ b) :
    LEND_SECTION_MAX n b ≤ LEND_SECTION_MAX n a :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem hopG_le (n lo : Nat) : hopG n lo + LEND_OWN ≤ 768 + LEND_SECTION_MAX n lo := by
  have h1 := ten_ge n lo
  have h2 : LEND_HOP * (NLOCKS - lo) ≤ 768 := by
    have : NLOCKS - lo ≤ 3 := by unfold NLOCKS; omega
    calc LEND_HOP * (NLOCKS - lo) ≤ LEND_HOP * 3 := Nat.mul_le_mul_left _ this
      _ = 768 := by unfold LEND_HOP; omega
  unfold hopG fut
  omega

/-- What stands in a tenure's own rank beside its place in the walk:
the table, four scans and a spin's exit. -/
theorem dyn_parts (hI : Inv s) (hP : PLe s) (j : Fin n) (hb : busyP (s.cpu j).pc) :
    st (s.cpu j).pc + tScan (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q") +
      tScan (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") +
      tBest (kC (s.cpu j).pc) ((s.cpu j).l "q") +
      tScan (kD (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") +
      tSpin (kS (s.cpu j).pc) s.g (s.cpu j) + 768 ≤ LEND_OWN := by
  have hC := hI.cpu j
  have hNP : NPRIO = 4 := rfl
  have hst := st_le (s.cpu j).pc (by unfold busyP at hb; omega)
  have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
  have hA : tScan (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kA (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : 52 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 60 := by
        unfold kA at h0; (repeat' split at h0) <;> omega
      have := hC.bB (by omega)
      have := tScan_le (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q")
      unfold LVL at this; omega
  have hB : tScan (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kB (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : 82 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 107 := by
        unfold kB at h0; (repeat' split at h0) <;> omega
      have := hC.pB (by omega)
      have := tScan_le (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q")
      unfold LVL at this; omega
  have hCc : tBest (kC (s.cpu j).pc) ((s.cpu j).l "q") ≤ 64 := by
    unfold tBest LVL; split <;> omega
  have hD : tScan (kD (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kD (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : pleP (s.cpu j).pc := by
        unfold kD at h0; unfold pleP; (repeat' split at h0) <;> omega
      have := hP j hr
      have := tScan_le (kD (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q")
      unfold LVL at this; omega
  unfold LEND_OWN
  omega

/-- **A tenure's rank is within its bound**, the waits ahead of it
at their worst: a CPU that holds chain `b`, or has the ticket being
served there, has own rank at most `LEND_SECTION_MAX n b`, less the
waits of `n` CPUs for the chain it waits for unserved. -/
theorem own_le (hI : Inv s) (hO : OInv s) (hP : PLe s) (j : Fin n) (b : Nat)
    (hs : serving s.g (s.cpu j) b) :
    own n s.g (s.cpu j) +
      (if unserved s.g (s.cpu j) then LEND_WAIT n (wch (s.cpu j)) else 0) ≤
    LEND_SECTION_MAX n b := by
  have hb := hs.busy
  have hC := hI.cpu j
  have hOj := hO j
  have hparts := dyn_parts hI hP j hb
  obtain ⟨t1, t2, t3, t4⟩ := tHop_cases n (s.cpu j)
  have hP0 : tPre n (kP (s.cpu j).pc) (s.cpu j) = 0 := by
    have : kP (s.cpu j).pc = 0 := by
      rcases hs with hh | hh
      · unfold Holds outerP relP hopNewP hopOldP at hh; unfold kP; split <;> omega
      · have := hh.1; unfold waitP at this; unfold kP; split <;> omega
    rw [this]; rfl
  have hOWN := ten_ge n b
  rw [own_busy hb]
  unfold dyn
  rw [hP0]
  by_cases hu : unserved s.g (s.cpu j)
  · -- waiting unserved for a hop's chain, its own lock's held
    simp only [hu, ↓reduceIte]
    have hw := hu.1
    rcases hs with hh | hh
    · have hpc : 171 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 175 := by
        unfold Holds outerP relP hopNewP hopOldP at hh; unfold waitP at hw; omega
      have hbl : b = (s.cpu j).l "l" := by
        unfold Holds outerP relP hopNewP hopOldP at hh; omega
      have hwc : wch (s.cpu j) = (s.cpu j).l "l2" := by
        rw [wch_hop (by unfold hopP; omega)]; exact hC.chHop (by omega)
      have hx := hOj.xAbove (by omega)
      have hl2 := hOj.l2Above (by omega)
      have hl2p := hC.l2Pos (by omega)
      have hl2b := hC.l2B (by omega)
      have hstep := ten_step n (x := b) (b := (s.cpu j).l "l2") (by omega) hl2b
      have hG := hopG_le n ((s.cpu j).l "l2")
      rw [t3 (by omega), hwc]
      rw [Nat.add_mul, Nat.one_mul] at hstep
      unfold LEND_WAIT
      omega
    · exact absurd hh.2.2 (by rw [← hh.2.1]; exact hu.2)
  · simp only [hu, ↓reduceIte, Nat.add_zero]
    by_cases r1 : 22 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 81
    · have hbl : b = (s.cpu j).l "l" := by
        rcases hs with hh | hh
        · unfold Holds outerP relP hopNewP hopOldP at hh; omega
        · have := hh.1; unfold waitP at this
          rw [← hh.2.1, wch_own (by unfold hopP; omega)]; exact hC.chB (by omega)
      have hG := hopG_le n ((s.cpu j).l "l")
      rw [t1 r1, hbl]; omega
    by_cases r2 : (82 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 170) ∨ (s.cpu j).pc = 214
    · have hx := hOj.xAbove (by omega)
      have hbx : b ≤ (s.cpu j).l "x" := by
        rcases hs with hh | hh
        · unfold Holds outerP relP hopNewP hopOldP at hh; omega
        · have := hh.1; unfold waitP at this; omega
      have hG := hopG_le n ((s.cpu j).l "x")
      have := ten_anti n hbx
      rw [t2 r2]; omega
    by_cases r3 : 171 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 213
    · have hx := hOj.xAbove (by omega)
      have hl2 := hOj.l2Above (by omega)
      have hl2p := hC.l2Pos (by omega)
      have hbx : b ≤ (s.cpu j).l "l2" := by
        rcases hs with hh | hh
        · unfold Holds outerP relP hopNewP hopOldP at hh; omega
        · have := hh.1; unfold waitP at this
          rw [← hh.2.1, wch_hop (by unfold hopP; omega)]
          exact Nat.le_of_eq (hC.chHop (by omega))
      have hG := hopG_le n ((s.cpu j).l "l2")
      have := ten_anti n hbx
      rw [t3 r3]; omega
    · rw [t4 (by unfold busyP at hb; omega)]; omega

/-! ## The rank of a tenure -/

theorem rank_zero (s : Sys n) (c : Cpu) : rank 0 s c = own n s.g c := rfl

theorem rank_succ (d : Nat) (s : Sys n) (c : Cpu) :
    rank (d + 1) s c = own n s.g c +
      if unserved s.g c then cpuSum s.cpu (cost n s.g (rank d s) (wch c) (c.l "tk")) else 0 :=
  rfl

theorem cost_le {g : Store} {ρ : Cpu → Nat} {b t : Nat} {ck : Cpu}
    (h : serving g ck b → ρ ck ≤ LEND_SECTION_MAX n b) :
    cost n g ρ b t ck ≤ LEND_SECTION_MAX n b := by
  unfold cost
  split
  · rename_i hh; exact h (Or.inl hh)
  · split
    · split
      · rename_i hw he; exact h (Or.inr ⟨hw.1, hw.2.1, he⟩)
      · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- **A tenure is within `LEND_SECTION_MAX`.** A CPU that holds
chain `b`, or has the ticket being served there, has rank at most
`LEND_SECTION_MAX n b`, whatever the depth counted. -/
theorem rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) :
    ∀ (d : Nat) (j : Fin n) (b : Nat), serving s.g (s.cpu j) b →
      rank d s (s.cpu j) ≤ LEND_SECTION_MAX n b := by
  have hI := inv_reach hr
  have hO := ord_reach hn hr
  have hP := ple_reach hr
  intro d
  induction d with
  | zero =>
    intro j b hs
    have h0 := own_le hI hO hP j b hs
    rw [rank_zero]; omega
  | succ d ih =>
    intro j b hs
    have h0 := own_le hI hO hP j b hs
    rw [rank_succ]
    by_cases hu : unserved s.g (s.cpu j)
    · simp only [hu, ↓reduceIte] at h0 ⊢
      have := cpuSum_le_mul (cpu := s.cpu)
        (h := cost n s.g (rank d s) (wch (s.cpu j)) ((s.cpu j).l "tk"))
        (B := LEND_SECTION_MAX n (wch (s.cpu j))) (fun k => cost_le (fun hk => ih k _ hk))
      unfold LEND_WAIT at h0; omega
    · simp only [hu, ↓reduceIte] at h0 ⊢; omega

/-! ## A step and the ranks -/

theorem spin_wch {c : Cpu} (h : waitP c.pc) : spinCh (kS c.pc) c = wch c := by
  unfold waitP at h
  unfold spinCh kS wch hopP
  (repeat' split) <;> omega

theorem kS_zero {p : Nat} (h : ¬ waitP p) : kS p = 0 := by
  unfold waitP at h; unfold kS; (repeat' split) <;> omega

/-- A CPU's own rank reads the store only at the owner word of the
chain it waits for: with that word as it was, or the CPU unserved
before, the rank is not raised. -/
theorem own_g {g g' : Store} {c : Cpu}
    (h : waitP c.pc → g' "lk_owner" (wch c) = g "lk_owner" (wch c) ∨ unserved g c) :
    own n g' c ≤ own n g c := by
  by_cases hb : busyP c.pc
  · rw [own_busy hb, own_busy hb]
    unfold dyn
    suffices hS : tSpin (kS c.pc) g' c ≤ tSpin (kS c.pc) g c by omega
    by_cases hw : waitP c.pc
    · unfold tSpin
      rw [spin_wch hw]
      rcases h hw with e | u
      · rw [e]; exact Nat.le_refl _
      · have h6 := notice_le (kS c.pc) c
        have hne := u.2
        simp only [hne, ↓reduceIte]
        (repeat' split) <;> omega
    · rw [kS_zero hw]; exact Nat.le_refl _
  · rw [own_idle hb, own_idle hb]; exact Nat.le_refl _

theorem step_other (m k : Fin n) (v : Nat) (hk : k ≠ m) :
    (step prog s m v).cpu k = s.cpu k :=
  Model.step_cpu_other prog s m k v hk

/-- The owner word of the chain another CPU waits for is as it was,
or that CPU was unserved: a chain's release serves no ticket while
it is held. -/
theorem owner_other (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (v : Nat) (j : Fin n) (hj : j ≠ m) (hw : waitP (s.cpu j).pc) :
    (step prog s m v).g "lk_owner" (wch (s.cpu j)) = s.g "lk_owner" (wch (s.cpu j)) ∨
      unserved s.g (s.cpu j) := by
  have hI := inv_reach hr
  rcases step_facts hn hr m v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
  · exact Or.inl (by rw [K.lo])
  · exact Or.inl (by rw [D.lo])
  · exact Or.inl (by rw [E.lo])
  · by_cases e : wch (s.cpu j) = b0
    · exact Or.inr ⟨hw, fun e' =>
        hI.chains.tkNot m j b0 S.h0 hw e (by rw [← e]; exact e'.symm)⟩
    · exact Or.inl (by rw [S.lo]; simp [e])

/-- **A step and the cost of a CPU ahead.** For a CPU `j` that waits
unserved, what each CPU costs it is not raised by a step, and is
lowered by a step of the CPU awaited through the one serving. -/
theorem cost_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (v : Nat) (d : Nat)
    (ih : ∀ k : Fin n, busyP (s.cpu k).pc →
      rank d (step prog s m v) ((step prog s m v).cpu k) ≤ rank d s (s.cpu k) ∧
      (aw d s k m → rank d (step prog s m v) ((step prog s m v).cpu k) < rank d s (s.cpu k)))
    (j : Fin n) (hu : unserved s.g (s.cpu j)) (k : Fin n) :
    cost n (step prog s m v).g (rank d (step prog s m v)) (wch (s.cpu j)) ((s.cpu j).l "tk")
        ((step prog s m v).cpu k) ≤
      cost n s.g (rank d s) (wch (s.cpu j)) ((s.cpu j).l "tk") (s.cpu k) ∧
    (serving s.g (s.cpu k) (wch (s.cpu j)) → aw d s k m →
      cost n (step prog s m v).g (rank d (step prog s m v)) (wch (s.cpu j)) ((s.cpu j).l "tk")
          ((step prog s m v).cpu k) <
        cost n s.g (rank d s) (wch (s.cpu j)) ((s.cpu j).l "tk") (s.cpu k)) := by
  have hI := inv_reach hr
  have hjt := hI.chains.tk j hu.1
  have hne := hu.2
  have hlt : s.g "lk_owner" (wch (s.cpu j)) < (s.cpu j).l "tk" := by omega
  by_cases hkm : k = m
  · subst hkm
    have ihk := ih k
    rcases step_facts hn hr k v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
    · -- the chains kept
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (K.holds _).2 hH
        simp only [hH, hH', ↓reduceIte]
        exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
          hH ((K.holds _).1 h)
        simp only [hH, hH', ↓reduceIte]
        by_cases hw : waitP (s.cpu k).pc
        · obtain ⟨e1, e2⟩ := K.tk hw
          have hw' := K.wt.2 hw
          rw [e1, e2, K.lo]
          simp only [hw, hw', true_and]
          by_cases hA : wch (s.cpu k) = wch (s.cpu j) ∧ (s.cpu k).l "tk" < (s.cpu j).l "tk"
          · simp only [hA, and_self, ↓reduceIte]
            by_cases hsv : s.g "lk_owner" (wch (s.cpu j)) = (s.cpu k).l "tk"
            · simp only [hsv, ↓reduceIte]
              exact ⟨(ihk (waitP_busy hw)).1, fun _ ha => (ihk (waitP_busy hw)).2 ha⟩
            · simp only [hsv, ↓reduceIte]
              exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
                (fun h => absurd h.2.2 hsv)⟩
          · simp only [hA, ↓reduceIte]
            exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
              (fun h => absurd ⟨h.2.1, by rw [← h.2.2]; exact hlt⟩ hA)⟩
        · have hw' : ¬ waitP ((step prog s k v).cpu k).pc := fun h => hw (K.wt.1 h)
          simp only [hw, hw', false_and, ↓reduceIte]
          exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
            (fun h => absurd h.1 hw)⟩
    · -- a ticket drawn: the last of its chain
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (D.holds _).2 hH
        simp only [hH, hH', ↓reduceIte]
        exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
          hH ((D.holds _).1 h)
        have hA : ¬ (waitP ((step prog s k v).cpu k).pc ∧
            wch ((step prog s k v).cpu k) = wch (s.cpu j) ∧
            ((step prog s k v).cpu k).l "tk" < (s.cpu j).l "tk") := fun ⟨_, e, l⟩ => by
          rw [D.ch] at e; rw [D.tk, e] at l; omega
        simp only [hH, hH', hA, D.w0, false_and, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
          (fun h => absurd h.1 D.w0)⟩
    · -- the chain entered
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (E.holds _).2 (Or.inl hH)
        simp only [hH, hH', ↓reduceIte]
        exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · by_cases hb0 : wch (s.cpu j) = wch (s.cpu k)
        · have hH' := (E.holds _).2 (Or.inr hb0)
          have hsv : s.g "lk_owner" (wch (s.cpu j)) = (s.cpu k).l "tk" := by rw [hb0]; exact E.sv
          have hA : waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk" :=
            ⟨E.w0, hb0.symm, by rw [← hsv]; exact hlt⟩
          simp only [hH, hH', hA, and_self, hsv, ↓reduceIte]
          exact ⟨(ihk (waitP_busy E.w0)).1, fun _ ha => (ihk (waitP_busy E.w0)).2 ha⟩
        · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            ((E.holds _).1 h).elim hH hb0
          have hA : ¬ (waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk") := fun h => hb0 h.2.1.symm
          simp only [hH, hH', hA, E.w1, false_and, ↓reduceIte]
          exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
            (fun h => absurd h.2.1.symm hb0)⟩
    · -- a chain released
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · by_cases e : wch (s.cpu j) = b0
        · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            ((S.holds _).1 h).2 e
          simp only [hH, hH', S.w1, false_and, ↓reduceIte]
          exact ⟨Nat.zero_le _, fun _ _ => rank_pos d s hH.busy⟩
        · have hH' := (S.holds _).2 ⟨hH, e⟩
          simp only [hH, hH', ↓reduceIte]
          exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
          hH ((S.holds _).1 h).1
        simp only [hH, hH', S.w0, S.w1, false_and, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
          (fun h => absurd h.1 S.w0)⟩
  · -- another CPU's step: `k` is where it was
    have ihk := ih k
    rw [step_other m k v hkm] at ihk ⊢
    unfold cost
    by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
    · simp only [hH, ↓reduceIte]
      exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
    · simp only [hH, ↓reduceIte]
      by_cases hA : waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
          (s.cpu k).l "tk" < (s.cpu j).l "tk"
      · simp only [hA, and_self, ↓reduceIte]
        have hown := owner_other hn hr m v k hkm hA.1
        rw [hA.2.1] at hown
        by_cases hsv : s.g "lk_owner" (wch (s.cpu j)) = (s.cpu k).l "tk"
        · have e := hown.resolve_right (fun u => u.2 (by rw [hA.2.1]; exact hsv))
          simp only [e, hsv, ↓reduceIte]
          exact ⟨(ihk (waitP_busy hA.1)).1, fun _ ha => (ihk (waitP_busy hA.1)).2 ha⟩
        · simp only [hsv, ↓reduceIte]
          refine ⟨?_, fun hs => hs.elim (fun h => absurd h hH) (fun h => absurd h.2.2 hsv)⟩
          split
          · rename_i he
            have := rank_le hn (hr.next m v) d k (wch (s.cpu j))
              (Or.inr (by rw [step_other m k v hkm]; exact ⟨hA.1, hA.2.1, he⟩))
            rw [step_other m k v hkm] at this
            exact this
          · exact Nat.le_refl _
      · simp only [hA, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
          (fun h => absurd ⟨h.1, h.2.1, by rw [← h.2.2]; exact hlt⟩ hA)⟩

/-- **No step raises a rank, and the awaited CPU's step lowers it.**
Of a CPU `j` busy before the step of `m`: its rank after is at most
its rank before, and less if `m` is whom `j` waits on. -/
theorem rank_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m : Fin n) (v : Nat) : ∀ (d : Nat) (j : Fin n), busyP (s.cpu j).pc →
      rank d (step prog s m v) ((step prog s m v).cpu j) ≤ rank d s (s.cpu j) ∧
      (aw d s j m → rank d (step prog s m v) ((step prog s m v).cpu j) < rank d s (s.cpu j)) := by
  intro d
  induction d with
  | zero =>
    intro j hb
    simp only [rank_zero]
    by_cases hjm : j = m
    · subst hjm
      rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
      · by_cases hu : unserved s.g (s.cpu j)
        · exact ⟨K.rkU hu, fun ha => absurd hu ha.1⟩
        · have := K.rk hb hu
          exact ⟨Nat.le_of_lt this, fun _ => this⟩
      · have := D.rk
        exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨Nat.le_of_lt E.rk, fun _ => E.rk⟩
      · exact ⟨Nat.le_of_lt S.rk, fun _ => S.rk⟩
    · rw [step_other m j v hjm]
      exact ⟨own_g (fun hw => owner_other hn hr m v j hjm hw), fun ha => absurd ha.2.symm hjm⟩
  | succ d ih =>
    intro j hb
    rw [rank_succ, rank_succ]
    by_cases hjm : j = m
    · subst hjm
      by_cases hu : unserved s.g (s.cpu j)
      · -- a step of the spin
        rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
        · obtain ⟨e1, e2⟩ := K.tk hu.1
          have hw' := K.wt.2 hu.1
          have hu' : unserved (step prog s j v).g ((step prog s j v).cpu j) :=
            ⟨hw', by rw [e1, e2, K.lo]; exact hu.2⟩
          simp only [hu, hu', ↓reduceIte]
          rw [e1, e2]
          have hc := cost_step hn hr j v d ih j hu
          have h1 := cpuSum_mono (cpu := s.cpu) (cpu' := (step prog s j v).cpu)
            (fun k => (hc k).1)
          have h0 := K.rkU hu
          refine ⟨by omega, fun ha => ?_⟩
          simp only [aw, hu, ↓reduceIte] at ha
          obtain ⟨k, hk, hak⟩ := ha
          have h2 := cpuSum_lt (cpu := s.cpu) (cpu' := (step prog s j v).cpu)
            (fun k => (hc k).1) k ((hc k).2 hk hak)
          omega
        · exact absurd hu.1 D.w0
        · exact absurd E.sv hu.2
        · exact absurd hu.1 S.w0
      · -- the CPU's own step
        simp only [hu, ↓reduceIte, Nat.add_zero]
        suffices h : own n (step prog s j v).g ((step prog s j v).cpu j) +
            (if unserved (step prog s j v).g ((step prog s j v).cpu j) then
              cpuSum (step prog s j v).cpu (cost n (step prog s j v).g (rank d (step prog s j v))
                (wch ((step prog s j v).cpu j)) (((step prog s j v).cpu j).l "tk")) else 0) <
            own n s.g (s.cpu j) from ⟨Nat.le_of_lt h, fun _ => h⟩
        rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
        · have h0 := K.rk hb hu
          have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) := fun u => by
            obtain ⟨e1, e2⟩ := K.tk (K.wt.1 u.1)
            have h2 := u.2
            rw [e1, e2, K.lo] at h2
            exact hu ⟨K.wt.1 u.1, h2⟩
          simp only [hu', ↓reduceIte]; omega
        · have h0 := D.rk
          have hsum : (if unserved (step prog s j v).g ((step prog s j v).cpu j) then
              cpuSum (step prog s j v).cpu (cost n (step prog s j v).g (rank d (step prog s j v))
                (wch ((step prog s j v).cpu j)) (((step prog s j v).cpu j).l "tk")) else 0) ≤
              LEND_WAIT n b0 := by
            split
            · rw [D.ch]
              exact cpuSum_le_mul (fun k => cost_le (fun hk =>
                rank_le hn (hr.next j v) d k b0 hk))
            · exact Nat.zero_le _
          omega
        · have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) :=
            fun u => E.w1 u.1
          simp only [hu', ↓reduceIte]; exact E.rk
        · have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) :=
            fun u => S.w1 u.1
          simp only [hu', ↓reduceIte]; exact S.rk
    · -- another CPU's step
      rw [step_other m j v hjm]
      have hown := own_g (n := n) (g := s.g) (g' := (step prog s m v).g) (c := s.cpu j)
        (fun hw => owner_other hn hr m v j hjm hw)
      by_cases hu : unserved s.g (s.cpu j)
      · simp only [hu, ↓reduceIte]
        have hc := cost_step hn hr m v d ih j hu
        have h1 := cpuSum_mono (cpu := s.cpu) (cpu' := (step prog s m v).cpu)
          (fun k => (hc k).1)
        refine ⟨?_, fun ha => ?_⟩
        · split <;> omega
        · simp only [aw, hu, ↓reduceIte] at ha
          obtain ⟨k, hk, hak⟩ := ha
          have h2 := cpuSum_lt (cpu := s.cpu) (cpu' := (step prog s m v).cpu)
            (fun k => (hc k).1) k ((hc k).2 hk hak)
          split <;> omega
      · have hu' : ¬ unserved (step prog s m v).g (s.cpu j) := fun u => by
          rcases owner_other hn hr m v j hjm u.1 with e | u0
          · exact hu ⟨u.1, by rw [← e]; exact u.2⟩
          · exact hu u0
        simp only [hu, hu', ↓reduceIte, Nat.add_zero]
        exact ⟨hown, fun ha => by
          simp only [aw, hu, ↓reduceIte] at ha
          exact absurd ha.symm hjm⟩

/-! ## Every ticket has its CPU -/

/-- The ticket being served at a chain and every ticket drawn after
it are held: by a CPU waiting with it, or, the one being served, by
the chain's holder. -/
def Tk (s : Sys n) : Prop :=
  ∀ b t, s.g "lk_owner" b ≤ t → t < s.g "lk_next" b →
    ∃ c : Fin n, (waitP (s.cpu c).pc ∧ wch (s.cpu c) = b ∧ (s.cpu c).l "tk" = t) ∨
      (t = s.g "lk_owner" b ∧ Holds (s.cpu c) b)

theorem tk_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (hT : Tk s) (m : Fin n) (v : Nat) : Tk (step prog s m v) := by
  intro b t h1 h2
  rcases step_facts hn hr m v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
  · rw [K.lo] at h1 ⊢; rw [K.ln] at h2
    obtain ⟨c, hc⟩ := hT b t h1 h2
    refine ⟨c, ?_⟩
    by_cases e : c = m
    · subst e
      rcases hc with ⟨hw, hb, ht⟩ | ⟨ht, hh⟩
      · obtain ⟨e1, e2⟩ := K.tk hw
        exact Or.inl ⟨K.wt.2 hw, by rw [e1]; exact hb, by rw [e2]; exact ht⟩
      · exact Or.inr ⟨ht, (K.holds b).2 hh⟩
    · rw [step_other m c v e]; exact hc
  · rw [D.lo] at h1 ⊢; rw [D.ln] at h2
    by_cases e0 : b = b0 ∧ t = s.g "lk_next" b0
    · exact ⟨m, Or.inl ⟨D.w1, by rw [D.ch]; exact e0.1.symm,
        by rw [D.tk]; exact e0.2.symm⟩⟩
    · have h2' : t < s.g "lk_next" b := by
        by_cases eb : b = b0
        · subst eb; simp only [↓reduceIte] at h2; omega
        · simpa [eb] using h2
      obtain ⟨c, hc⟩ := hT b t h1 h2'
      refine ⟨c, ?_⟩
      by_cases e : c = m
      · subst e
        rcases hc with ⟨hw, -, -⟩ | ⟨ht, hh⟩
        · exact absurd hw D.w0
        · exact Or.inr ⟨ht, (D.holds b).2 hh⟩
      · rw [step_other m c v e]; exact hc
  · rw [E.lo] at h1 ⊢; rw [E.ln] at h2
    obtain ⟨c, hc⟩ := hT b t h1 h2
    refine ⟨c, ?_⟩
    by_cases e : c = m
    · subst e
      rcases hc with ⟨hw, hb, ht⟩ | ⟨ht, hh⟩
      · exact Or.inr ⟨by rw [← ht, ← hb]; exact E.sv.symm, (E.holds b).2 (Or.inr hb.symm)⟩
      · exact Or.inr ⟨ht, (E.holds b).2 (Or.inl hh)⟩
    · rw [step_other m c v e]; exact hc
  · rw [S.ln] at h2
    rw [S.lo] at h1 ⊢
    by_cases eb : b = b0
    · subst eb
      simp only [↓reduceIte] at h1 ⊢
      obtain ⟨c, hc⟩ := hT b t (by omega) h2
      refine ⟨c, ?_⟩
      rcases hc with ⟨hw, hb, ht⟩ | ⟨ht, hh⟩
      · have e : c ≠ m := fun e => S.w0 (e ▸ hw)
        rw [step_other m c v e]; exact Or.inl ⟨hw, hb, ht⟩
      · omega
    · simp only [eb, ↓reduceIte] at h1 ⊢
      obtain ⟨c, hc⟩ := hT b t h1 h2
      refine ⟨c, ?_⟩
      by_cases e : c = m
      · subst e
        rcases hc with ⟨hw, -, -⟩ | ⟨ht, hh⟩
        · exact absurd hw S.w0
        · exact Or.inr ⟨ht, (S.holds b).2 ⟨hh, eb⟩⟩
      · rw [step_other m c v e]; exact hc

theorem tk_init : Tk (init n) := fun b t h1 h2 => by
  simp [init] at h2

/-- **Every ticket has its CPU**, of every reachable state. -/
theorem tickets_held (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) :
    Tk s := by
  induction hr with
  | refl => exact tk_init
  | next i v hr ih => exact tk_step hn hr ih i v

/-- A CPU that waits unserved waits on someone: the CPU with the
ticket being served at its chain. -/
theorem served_exists (hn : n ≤ MAX_CPUS)
    (hr : Reach prog (init n) s) (j : Fin n) (hu : unserved s.g (s.cpu j)) :
    ∃ k, serving s.g (s.cpu k) (wch (s.cpu j)) := by
  have hI := inv_reach hr
  have hjt := hI.chains.tk j hu.1
  obtain ⟨c, hc⟩ := tickets_held hn hr (wch (s.cpu j)) (s.g "lk_owner" (wch (s.cpu j)))
    (Nat.le_refl _) (by omega)
  rcases hc with ⟨hw, hb, ht⟩ | ⟨-, hh⟩
  · exact ⟨c, Or.inr ⟨hw, hb, ht.symm⟩⟩
  · exact ⟨c, Or.inl hh⟩

/-- The depth of waits counted: a chain of waits ascends in the
locks' rank, so NLOCKS + 1 CPUs end it. -/
def DEPTH : Nat := NLOCKS + 1

theorem wch_le (hI : Inv s) (j : Fin n) (hw : waitP (s.cpu j).pc) : wch (s.cpu j) ≤ NLOCKS := by
  have hC := hI.cpu j
  have hw' := hw
  unfold waitP at hw'
  by_cases hh : hopP (s.cpu j).pc
  · rw [wch_hop hh]
    unfold hopP at hh
    rw [hC.chHop (by omega)]; exact hC.l2B (by omega)
  · rw [wch_own hh]
    unfold hopP at hh
    rw [hC.chB (by omega)]
    rcases hw' with h | h | h
    · exact (hC.lRange (by omega)).2
    · omega
    · rw [(hC.relL (by omega)).1]; exact hC.topB

/-- **Someone is awaited.** While a CPU is in a tenure or a wait,
the chain of waits from it ends at a CPU that is not waiting
unserved: the bound below is not met by standing still. -/
theorem awaited_some (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) :
    ∀ (d : Nat) (j : Fin n), (unserved s.g (s.cpu j) → NLOCKS < wch (s.cpu j) + d) →
      ∃ m, aw d s j m := by
  have hI := inv_reach hr
  have hLO := lock_order hn hr
  intro d
  induction d with
  | zero =>
    intro j hd
    refine ⟨j, fun hu => ?_, rfl⟩
    have := wch_le hI j hu.1
    have := hd hu
    omega
  | succ d ih =>
    intro j hd
    by_cases hu : unserved s.g (s.cpu j)
    · obtain ⟨k, hk⟩ := served_exists hn hr j hu
      obtain ⟨m, hm⟩ := ih k (fun huk => by
        rcases hk with hh | hh
        · have := hLO k huk.1 _ hh
          have := hd hu
          omega
        · exact absurd hh.2.2 (by rw [← hh.2.1]; exact huk.2))
      exact ⟨m, by simp only [aw, hu, ↓reduceIte]; exact ⟨k, hk, hm⟩⟩
    · exact ⟨j, by simp only [aw, hu, ↓reduceIte]⟩

theorem awaited_exists (hn : n ≤ MAX_CPUS)
    (hr : Reach prog (init n) s) (j : Fin n) : ∃ m, aw DEPTH s j m :=
  awaited_some hn hr DEPTH j (fun _ => by unfold DEPTH; omega)

/-! ## The bounds -/

/-- The CPUs awaited for CPU `j`: the end of its chain of waits. -/
abbrev LAw (j : Fin n) (s : Sys n) (m : Fin n) : Prop := aw DEPTH s j m

/-- The ranking of CPU `j`. -/
def LMeas (j : Fin n) (s : Sys n) (r : Nat) : Prop := rank DEPTH s (s.cpu j) ≤ r

/-- **The ranking.** While CPU `j` is in any stretch `P` of its
tenures and waits, its rank is positive, no step raises it and every
step of a CPU it waits on lowers it. -/
theorem ranked (hn : n ≤ MAX_CPUS) (j : Fin n) (P : Sys n → Prop)
    (hP : ∀ s, P s → busyP (s.cpu j).pc) :
    Ranked prog (init n) P (LAw j) (LMeas j) where
  pos := fun _ hp hm => Nat.lt_of_lt_of_le (rank_pos DEPTH _ (hP _ hp)) hm
  step := fun k v hr hp hm _ => by
    obtain ⟨h1, h2⟩ := rank_step hn hr k v DEPTH j (hP _ hp)
    exact ⟨_, Nat.le_refl _, Nat.le_trans h1 hm, fun ha => Nat.lt_of_lt_of_le (h2 ha) hm⟩

/-- **The walk's section is bounded.** While CPU `j` holds chain `b`
or has the ticket being served there, the CPUs it waits on take at
most `LEND_SECTION_MAX n b` steps between them: its own, through the
block path, the walk and its hops, or the release; and, while it
waits for a hop's chain, those of the holders ahead of it there, each
within its own tenure of a chain above `b`. -/
theorem tenure_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => serving s.g (s.cpu j) b) (LAw j) s σ c) :
    c ≤ LEND_SECTION_MAX n b := by
  by_cases hP : serving s.g (s.cpu j) b
  · exact (ranked hn j _ (fun _ h => h.busy)).bound hr (rank_le hn hr DEPTH j b hP) ha
  · have := ha.zero_of_done hP; omega

/-! ### The wait for a chain -/

/-- What the CPUs ahead of `j` at its chain cost it. -/
def WMeas (j : Fin n) (s : Sys n) (r : Nat) : Prop :=
  cpuSum s.cpu (cost n s.g (rank NLOCKS s) (wch (s.cpu j)) ((s.cpu j).l "tk")) ≤ r

theorem aw_depth (s : Sys n) (j m : Fin n) (hu : unserved s.g (s.cpu j)) :
    aw DEPTH s j m ↔ ∃ k, serving s.g (s.cpu k) (wch (s.cpu j)) ∧ aw NLOCKS s k m := by
  show aw (NLOCKS + 1) s j m ↔ _
  simp only [aw, hu, ↓reduceIte]

theorem ranked_wait (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat) :
    Ranked prog (init n) (fun s => unserved s.g (s.cpu j) ∧ wch (s.cpu j) = b)
      (LAw j) (WMeas j) where
  pos := by
    intro s m hr ⟨hu, _⟩ hm
    have hI := inv_reach hr
    have hjt := hI.chains.tk j hu.1
    have hne := hu.2
    obtain ⟨k, hk⟩ := served_exists hn hr j hu
    have hpos : 0 < cost n s.g (rank NLOCKS s) (wch (s.cpu j)) ((s.cpu j).l "tk") (s.cpu k) := by
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · simp only [hH, ↓reduceIte]; exact rank_pos _ _ hH.busy
      · rcases hk with hh | ⟨hw, hb', he⟩
        · exact absurd hh hH
        · have hA : waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk" := ⟨hw, hb', by omega⟩
          simp only [hH, hA, and_self, he, ↓reduceIte]
          exact rank_pos _ _ (waitP_busy hw)
    have := cpuSum_lt (cpu := s.cpu) (cpu' := s.cpu) (h' := fun _ => 0)
      (fun _ => Nat.zero_le _) k hpos
    unfold WMeas at hm
    omega
  step := by
    intro s m k v hr ⟨hu, _⟩ hm ⟨hu', _⟩
    have e : wch ((step prog s k v).cpu j) = wch (s.cpu j) ∧
        ((step prog s k v).cpu j).l "tk" = (s.cpu j).l "tk" := by
      by_cases hjk : j = k
      · subst hjk
        rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
        · exact K.tk hu.1
        · exact absurd hu.1 D.w0
        · exact absurd E.sv hu.2
        · exact absurd hu.1 S.w0
      · rw [step_other k j v hjk]; exact ⟨rfl, rfl⟩
    have hc := cost_step hn hr k v NLOCKS (rank_step hn hr k v NLOCKS) j hu
    have h1 := cpuSum_mono (cpu := s.cpu) (cpu' := (step prog s k v).cpu) (fun i => (hc i).1)
    unfold WMeas at hm ⊢
    rw [e.1, e.2]
    refine ⟨_, Nat.le_refl _, Nat.le_trans h1 hm, fun ha => ?_⟩
    obtain ⟨k0, hk0, hak⟩ := (aw_depth s j k hu).1 ha
    have h2 := cpuSum_lt (cpu := s.cpu) (cpu' := (step prog s k v).cpu) (fun i => (hc i).1) k0
      ((hc k0).2 hk0 hak)
    omega

/-- **A waiter for a chain lock is served within a ranking by
rank.** While CPU `j` waits for chain `b` with a ticket not yet
served, the CPUs it waits on take at most `LEND_WAIT n b = n *
LEND_SECTION_MAX n b` steps between them: a tenure of `b` for each
CPU ahead of it, each tenure with its own waits for the chains above
`b`. -/
theorem wait_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => unserved s.g (s.cpu j) ∧ wch (s.cpu j) = b) (LAw j) s σ c) :
    c ≤ LEND_WAIT n b := by
  by_cases hP : unserved s.g (s.cpu j) ∧ wch (s.cpu j) = b
  · refine (ranked_wait hn j b).bound hr ?_ ha
    unfold WMeas LEND_WAIT
    rw [hP.2]
    exact cpuSum_le_mul (fun k => cost_le (fun hk => rank_le hn hr NLOCKS k b hk))
  · have := ha.zero_of_done hP; omega

/-! ### The release: the popper, and the wake -/

/-- A popper's own steps under the chain, at most: the release's
section and two scans of the levels. -/
def LEND_POP : Nat := 192 + 2 * LEND_SCAN

theorem tHop_zero (n : Nat) (c : Cpu) : tHop n 0 c = 0 := by simp [tHop]
theorem tBest_zero (q : Nat) : tBest 0 q = 0 := by simp [tBest]
theorem tSpin_zero (g : Store) (c : Cpu) : tSpin 0 g c = 0 := by simp [tSpin]
theorem tPre_zero (n : Nat) (c : Cpu) : tPre n 0 c = 0 := by simp [tPre]
theorem tPre_one (n : Nat) (c : Cpu) : tPre n 1 c = LEND_WAIT n (c.l "l") := by simp [tPre]

theorem st_rel : ∀ p, p < 351 → 248 ≤ p → st p ≤ 192 := by decide +kernel

theorem own_rel {g : Store} {c : Cpu} (hp : 236 ≤ c.pc ∧ c.pc ≤ 343) :
    own n g c = st c.pc + tBest (kC c.pc) (c.l "q") + tScan (kD c.pc) (c.l "p") (c.l "q") +
      tSpin (kS c.pc) g c + tPre n (kP c.pc) c := by
  have hb : busyP c.pc := Or.inr (Or.inr hp)
  have e1 : kA c.pc = 0 := by unfold kA; (repeat' split) <;> omega
  have e2 : kB c.pc = 0 := by unfold kB; (repeat' split) <;> omega
  have e3 : kH c.pc = 0 := by unfold kH; (repeat' split) <;> omega
  rw [own_busy hb]
  unfold dyn
  rw [e1, e2, e3, tScan_zero, tScan_zero, tHop_zero]
  omega

theorem rank_served {c : Cpu} (hu : ¬ unserved s.g c) : rank DEPTH s c = own n s.g c := by
  show rank (NLOCKS + 1) s c = _
  rw [rank_succ]; simp only [hu, ↓reduceIte, Nat.add_zero]

theorem scanD_le (hP : PLe s) (j : Fin n) :
    tScan (kD (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") ≤ LEND_SCAN := by
  have hNP : NPRIO = 4 := rfl
  unfold LEND_SCAN
  by_cases h0 : kD (s.cpu j).pc = 0
  · rw [h0, tScan_zero]; exact Nat.zero_le _
  · have hr : pleP (s.cpu j).pc := by
      unfold kD at h0; unfold pleP; (repeat' split at h0) <;> omega
    have := hP j hr
    exact Nat.le_trans (tScan_le _ _ _) (Nat.mul_le_mul_left _ this)

theorem tBest_le (k q : Nat) : tBest k q ≤ LEND_SCAN := by
  unfold tBest LEND_SCAN; split
  · exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · exact Nat.zero_le _

/-- Under the chain a releaser's rank is its own, within `LEND_POP`. -/
theorem own_pop_le (hP : PLe s) (j : Fin n) (hp : relP (s.cpu j).pc) :
    own n s.g (s.cpu j) ≤ LEND_POP := by
  unfold relP at hp
  have hst := st_rel (s.cpu j).pc (by omega) (by omega)
  have hC := tBest_le (kC (s.cpu j).pc) ((s.cpu j).l "q")
  have hD := scanD_le hP j
  have e1 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
  have e2 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
  rw [own_rel (by omega), e1, e2, tSpin_zero, tPre_zero]
  unfold LEND_POP
  omega

/-- **A popper finishes.** From the serve of its ticket (248) to its
release of the chain (343), the wake's compare-and-swap (335) on the
way, a releaser takes at most `LEND_POP` steps, all its own: it waits
on no other CPU. -/
theorem pop_bounded (hn : n ≤ MAX_CPUS) (j : Fin n)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => relP (s.cpu j).pc) (LAw j) s σ c) : c ≤ LEND_POP := by
  by_cases hP : relP (s.cpu j).pc
  · refine (ranked hn j _ (fun _ h => Or.inr (Or.inr (by unfold relP at h; omega)))).bound hr
      ?_ ha
    have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; unfold relP at hP; omega
    unfold LMeas
    rw [rank_served hu]
    exact own_pop_le (ple_reach hr) j hP
  · have := ha.zero_of_done hP; omega

/-- A popper waits on itself alone. -/
theorem pop_awaits (j m : Fin n) (hp : relP (s.cpu j).pc) : LAw j s m ↔ m = j := by
  have hu : ¬ unserved s.g (s.cpu j) := fun u => by
    have := u.1; unfold waitP at this; unfold relP at hp; omega
  show aw (NLOCKS + 1) s j m ↔ _
  simp only [aw, hu, ↓reduceIte]

/-- A release's rank, from its clear of the owner word: the wait for
its lock's chain and the popper's section. -/
theorem rank_rel_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (j : Fin n) (hp : 236 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 343) :
    rank DEPTH s (s.cpu j) ≤ LEND_WAIT n ((s.cpu j).l "l") + LEND_POP := by
  have hI := inv_reach hr
  have hP := ple_reach hr
  have hNP : NPRIO = 4 := rfl
  have hst := st_le (s.cpu j).pc (by omega)
  by_cases r1 : (s.cpu j).pc ≤ 242
  · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    have e1 : kC (s.cpu j).pc = 0 := by unfold kC; (repeat' split) <;> omega
    have e2 : kD (s.cpu j).pc = 0 := by unfold kD; (repeat' split) <;> omega
    have e3 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
    have e4 : kP (s.cpu j).pc = 1 := by unfold kP; (repeat' split) <;> omega
    rw [rank_served hu, own_rel hp, e1, e2, e3, e4, tScan_zero, tBest_zero, tSpin_zero, tPre_one]
    unfold LEND_POP LEND_SCAN LVL
    omega
  by_cases r2 : (s.cpu j).pc ≤ 247
  · have hw : waitP (s.cpu j).pc := by unfold waitP; omega
    have hwc : wch (s.cpu j) = (s.cpu j).l "l" := by
      rw [wch_own (by unfold hopP; omega)]; exact (hI.cpu j).chB (by omega)
    have e1 : kC (s.cpu j).pc = 0 := by unfold kC; (repeat' split) <;> omega
    have e2 : kD (s.cpu j).pc = 0 := by unfold kD; (repeat' split) <;> omega
    have e4 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
    have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
    have hsum : (if unserved s.g (s.cpu j) then cpuSum s.cpu (cost n s.g (rank NLOCKS s)
        (wch (s.cpu j)) ((s.cpu j).l "tk")) else 0) ≤ LEND_WAIT n ((s.cpu j).l "l") := by
      split
      · rw [hwc]
        exact cpuSum_le_mul (fun k => cost_le (fun hk => rank_le hn hr NLOCKS k _ hk))
      · exact Nat.zero_le _
    show rank (NLOCKS + 1) s (s.cpu j) ≤ _
    rw [rank_succ, own_rel hp, e1, e2, e4, tScan_zero, tBest_zero, tPre_zero]
    unfold LEND_POP LEND_SCAN LVL
    omega
  · have hrel : relP (s.cpu j).pc := by unfold relP; omega
    have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    rw [rank_served hu]
    have := own_pop_le (n := n) hP j hrel
    omega

/-- **A released lock's wake is made within a bound**: the stand-in
for adaptive_bound.lean's `wake_bounded`. From a releaser's clear of
the owner word of lock `b` (235) to its wake's compare-and-swap
(335), the CPUs it waits on take at most `LEND_WAIT n b + LEND_POP`
steps between them: its own, the tenures of the holders of `b`'s
chain ahead of it, and, where one of those is a walker waiting for a
chain above, the tenures there. -/
theorem wake_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => (236 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 335) ∧
      (s.cpu j).l "l" = b) (LAw j) s σ c) :
    c ≤ LEND_WAIT n b + LEND_POP := by
  by_cases hP : (236 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 335) ∧ (s.cpu j).l "l" = b
  · refine (ranked hn j _ (fun _ h => Or.inr (Or.inr (by omega)))).bound hr ?_ ha
    unfold LMeas
    rw [← hP.2]
    exact rank_rel_le hn hr j (by omega)
  · have := ha.zero_of_done hP; omega

/-! ### The move -/

/-- The walk's move of a sleeper, in instructions. -/
def LEND_MOVE : Nat := 24

def mvOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.nextPcs p).all fun q => !rg 189 212 q || decide (p < q)

set_option maxRecDepth 100000 in
theorem tblMv : allPcs progL.1 351 (fun p => !rg 189 212 p) mvOK = true := by
  decide +kernel

theorem ranked_move (j : Fin n) :
    Ranked prog (init n) (fun s => 189 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212)
      (fun _ m => m = j) (fun s r => 213 - (s.cpu j).pc ≤ r) where
  pos := by intro s m _ hp hm; omega
  step := by
    intro s m k v _ hp hm hp'
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblMv (p := (s.cpu k).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [mvOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨hpl, hq⟩ := ho
      rw [step_plain hi hpl] at hp' ⊢
      simp only [upd_same] at hp' ⊢
      have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      simp only [rg, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h1
      exact ⟨_, Nat.le_refl _, by omega, fun _ => by omega⟩
    · rw [step_other k j v (fun e => hkj e.symm)]
      exact ⟨_, hm, Nat.le_refl _, fun e => absurd e hkj⟩

/-- **The move is bounded.** turnstile_change_pri's unlink and link
(189 to 212) are at most `LEND_MOVE` steps of the mover, which waits
on no CPU in them. -/
theorem move_bounded (j : Fin n) {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => 189 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212)
      (fun _ m => m = j) s σ c) : c ≤ LEND_MOVE := by
  by_cases hP : 189 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212
  · have := (ranked_move j).bound hr (m := 213 - (s.cpu j).pc) (Nat.le_refl _) ha
    unfold LEND_MOVE; omega
  · have := ha.zero_of_done hP; omega

/-! ### The sleeper at the best level -/

/-- Nothing arrives at a level better than the best. -/
theorem no_arrival_best (l : Nat) (s : Sys n) (k : Fin n) : ¬ arrives l 0 s k := fun h => by
  have := h.2; omega

theorem awaited_no_arrival {P : Sys n → Prop} {Aw0 : Sys n → Fin n → Prop} (l : Nat)
    {σ : Trace n} {r : Nat} (h : Awaited prog P Aw0 s σ r) :
    Awaited prog P (arrives l 0) s σ 0 := by
  induction h with
  | nil s => exact Awaited.nil s
  | hit hP _ _ ih => exact Awaited.miss hP (no_arrival_best l _ _) ih
  | miss hP _ _ ih => exact Awaited.miss hP (no_arrival_best l _ _) ih

open Concurrency.Turnstile2 (Placed better) in
/-- **What bounds a wait where nothing may overtake.** concurrency/
lendlock_wake.lean's `woken_within` counts, beside the threads ahead,
the arrivals at better levels, which nothing bounds. At the best
level there are none: while thread `τ` is at place `p` of level 0 of
lock `l`, at most `p + 1 + n` releases of `l` are begun, whatever
arrives; and no move takes it from that level (a move is to a better
one, concurrency/lendlock_move.lean). Each of those releases makes
its wake within `wake_bounded`. -/
theorem woken_within_best (hn : n ≤ MAX_CPUS) (l τ : Nat)
    {σ : Trace n} {p r c : Nat} (hr : Reach prog (init n) s) (hq : Placed s l 0 τ p)
    (hx : Awaited prog (OnLevel l 0 τ) (releases l) s σ r)
    (hc : Awaited prog (OnLevel l 0 τ) (popsOf l) s σ c) : r ≤ p + 1 + n := by
  have h := woken_within hn l 0 τ hr hq hx hc (awaited_no_arrival l hx)
  have e : better s l 0 = 0 := by simp [better]
  omega

/-- info: 'Concurrency.LendLock.rank_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rank_step
/-- info: 'Concurrency.LendLock.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded
/-- info: 'Concurrency.LendLock.wait_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_bounded
/-- info: 'Concurrency.LendLock.pop_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_bounded
/-- info: 'Concurrency.LendLock.wake_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded
/-- info: 'Concurrency.LendLock.move_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_bounded
/-- info: 'Concurrency.LendLock.awaited_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awaited_exists
/-- info: 'Concurrency.LendLock.woken_within_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woken_within_best

end Concurrency.LendLock
