-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_rank
import concurrency.gatelock2_wake
import model.Progress

/-!
# concurrency/gatelock2_bound.lean

The lending lock's liveness bounds, of `concurrency/gatelock2.lean`'s
listing, on every state reached on at most `MAX_CPUS = 8` CPUs under SC:

* `rank_step`: no step of any CPU raises the rank of a busy CPU, and
  a step of a CPU it waits on (`aw`) lowers it.
* `rank_le`: a CPU serving chain `b` on its own lock (`ownServ`) has
  rank at most `LEND_SECTION_MAX n b`; a CPU serving chain `b` on a
  walk hop (`hopServ`) has hop-rank `hopOwn` at most `LEND_OWN ≤ LEND_SECTION_MAX n b`.
* `tickets_held`, `awaited_exists`: every ticket in `[lk_owner, lk_next)`
  has a CPU, so a busy CPU always waits on some CPU not waiting unserved.
* `tenure_bounded`: while a CPU serves chain `b` (`serving`), awaited
  steps are at most `LEND_SECTION_MAX n b`.
* `wait_bounded`: while a CPU waits unserved for chain `b`, awaited
  steps are at most `LEND_WAIT n b`.
* `wake_bounded`, `release_bounded`: a release from its clear of
  the owner word; below.
* `pop_bounded`, `pop_awaits`: a release on the pop's side (`461` to
  `555`) takes at most `LEND_POP` steps, all its own. NOT OF A
  RELEASE THAT LOST ITS RETAKE.
* `move_bounded`, `move_bounded2`: `turnstile_change_pri` in either
  walk (`215..238`, `434..457`) is at most `LEND_MOVE = 24` steps.
* `woken_within_best`: at priority level `0`, at most `p + 1 + n` releases pass.

concurrency/gatelock_bound.lean at the twin listing's pcs (Linear
PEB-1144), and not a copy where a release is concerned.

WHAT CHANGES IN KIND. In gatelock.lean a release under its lock's
chain only pops: `LEND_POP` steps, all its own, and it waits for
nobody. Here a release that loses its retake of the gate walks the
chain from the gate's thread (313 to 460): it is bounded as a
blocker under that chain is, by `tenure_bounded` (awaited steps at
most `LEND_SECTION_MAX n b`), because it may wait once for the chain
lock of each higher class it hops to. Only a release that freed the
gate on its fast path having read the flag clear, found the flag
set on its second look, and lost the retake, pays this.

WHAT DOES NOT. `LEND_OWN` is `1530` and `LEND_HOP` `256`, as there:
the largest own rank is still the block path's, and `own_le` shows a
release that walks inside `LEND_SECTION_MAX n b` with them. `rank_le`,
`tenure_bounded` and `wait_bounded` are word for word. `LEND_POP` is
`205 + 2 * LEND_SCAN` (there `198 +`): the retake's seven
instructions.

"Holds the gate" in `pop_bounded` and `pop_awaits` is BY PC: the
pop's side is entered only with the gate in hand. A release from
its clear of the owner word to its retake (272 to 312) has in its
rank the walk it may yet make.

A RELEASE FROM ITS CLEAR OF THE OWNER WORD (the first family's
`wake_bounded`) parts in two.

* `wake_bounded`: a release that keeps or retakes the gate, from
  its clear of the owner word (`271`) through its wake's
  compare-and-swap (`547`), is awaited at most
  `LEND_WAIT n (cls[b] + 1) + LEND_POP` steps: the first family's
  bound in form. Its states are `keepP`: before the test that parts
  the losing release from the pop (272 to 312), or on the pop's
  side (461 to 547). The plain rank cannot give this, for before
  the retake it carries the walk the release may yet make; the
  measure is the rank LESS THAT TERM (`KMeas`, `preHop`), which is
  a constant of the lock there, and the one step that crosses to
  the pop's side (312 to 461) drops the rank by more than it
  (`ranked_keep`).
* `release_bounded`: any release, to its chain let go, at most
  `LEND_WAIT n (cls[b] + 1) + LEND_SECTION_MAX n (cls[b] + 1)`.
  This is the bound of the release that LOSES its retake. It makes
  no wake: the wake is made by the thread it lost the gate to, at
  that thread's own release, bounded by `wake_bounded` if that one
  keeps or retakes the gate and by this if it loses in its turn.
  `rank_rel_le` is the same of the rank, for the progress layer.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

instance (c : Cpu) (b : Nat) : Decidable (Holds c b) := by unfold Holds; infer_instance
instance (g : Store) (c : Cpu) : Decidable (unserved g c) := by unfold unserved; infer_instance

/-- Has the ticket being served at chain `b`: holds the chain, or waits
for it with the ticket its owner word shows. -/
def serving (g : Store) (c : Cpu) (b : Nat) : Prop :=
  Holds c b ∨ (waitP c.pc ∧ wch c = b ∧ g "lk_owner" b = c.l "tk")

/-- Serving chain `b` as the CPU's own lock's chain (`outerP ∨ relP`, or
waiting served at `42..46` / `290..294`). -/
def ownServ (g : Store) (c : Cpu) (b : Nat) : Prop :=
  ((outerP c.pc ∨ relP c.pc) ∧ c.l "oc" = b) ∨
  (((42 ≤ c.pc ∧ c.pc ≤ 46) ∨ (290 ≤ c.pc ∧ c.pc ≤ 294)) ∧ wch c = b ∧ g "lk_owner" b = c.l "tk")

/-- Serving chain `b` as a walk hop's chain (`holdsHop`, or waiting
served at `197..201`). -/
def hopServ (g : Store) (c : Cpu) (b : Nat) : Prop :=
  holdsHop c b ∨ (((197 ≤ c.pc ∧ c.pc ≤ 201) ∨ (416 ≤ c.pc ∧ c.pc ≤ 420)) ∧ wch c = b ∧
    g "lk_owner" b = c.l "tk")

instance (g : Store) (c : Cpu) (b : Nat) : Decidable (hopServ g c b) := by
  unfold hopServ; infer_instance

theorem serving_iff {g : Store} {c : Cpu} {b : Nat} :
    serving g c b ↔ ownServ g c b ∨ hopServ g c b := by
  unfold serving ownServ hopServ Holds holdsHop waitP
  constructor
  · rintro ((⟨hp, rfl⟩ | ⟨⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩⟩) | ⟨hw, hwc, hlo⟩)
    · exact Or.inl (Or.inl ⟨hp, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hp, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hp, hch, rfl⟩))
    · rcases hw with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inr ⟨Or.inl h1, hwc, hlo⟩)
      · exact Or.inr (Or.inr ⟨Or.inl h2, hwc, hlo⟩)
      · exact Or.inl (Or.inr ⟨Or.inr h3, hwc, hlo⟩)
      · exact Or.inr (Or.inr ⟨Or.inr h4, hwc, hlo⟩)
  · rintro ((⟨hp, rfl⟩ | ⟨hw, hwc, hlo⟩) | ((⟨hp, rfl⟩ | ⟨hp, hch, rfl⟩) | ⟨hw, hwc, hlo⟩))
    · exact Or.inl (Or.inl ⟨hp, rfl⟩)
    · exact Or.inr ⟨hw.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h))), hwc, hlo⟩
    · exact Or.inl (Or.inr (Or.inl ⟨hp, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hp, hch, rfl⟩))
    · exact Or.inr ⟨hw.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))), hwc, hlo⟩

theorem hopServ_not_unserved {g : Store} {c : Cpu} {b : Nat} (h : hopServ g c b) :
    ¬ unserved g c := fun hu => by
  rcases h with (⟨hp, _⟩ | ⟨hp, _, _⟩) | ⟨hw, hwc, hlo⟩
  · have := hu.1; unfold hopNewP at hp; unfold waitP at this; omega
  · have := hu.1; unfold hopOldP at hp; unfold waitP at this; omega
  · unfold unserved at hu; rw [hwc] at hu; exact hu.2 hlo

theorem holdsHop_busy {c : Cpu} {b : Nat} (h : holdsHop c b) : hopBusyP c.pc := by
  rcases h with ⟨hp, _⟩ | ⟨hp, _, _⟩
  · unfold hopNewP at hp; unfold hopBusyP; omega
  · unfold hopOldP at hp; unfold hopBusyP; omega

theorem holdsHop_not_unserved {g : Store} {c : Cpu} {b : Nat} (h : holdsHop c b) :
    ¬ unserved g c := hopServ_not_unserved (Or.inl h)

theorem hopServ_busy {g : Store} {c : Cpu} {b : Nat} (h : hopServ g c b) : hopBusyP c.pc := by
  rcases h with h1 | ⟨hw, _, _⟩
  · exact holdsHop_busy h1
  · unfold hopBusyP; omega

theorem ownServ_not_hopServ (hI : Inv s) {j : Fin n} {b : Nat}
    (ho : ownServ s.g (s.cpu j) b) (hh : hopServ s.g (s.cpu j) b) : False := by
  rcases ho with ⟨hp1, hoc⟩ | ⟨hw1, _, _⟩
  · rcases hh with (⟨hp2, hch⟩ | ⟨hp2, hnz, hch⟩) | ⟨hw2, hwc, _⟩
    · have hpos := (hI.cpu j).chPos (by unfold hopNewP at hp2; omega)
      have ha := (hI.cpu j).chAbove (by unfold hopNewP at hp2; omega) hpos
      omega
    · have ha := (hI.cpu j).chAbove (by unfold hopOldP at hp2; omega) hnz
      omega
    · have hpos := (hI.cpu j).chPos (by omega)
      have ha := (hI.cpu j).chAbove (by omega) hpos
      have hwc' : wch (s.cpu j) = (s.cpu j).l "ch" := by
        unfold wch hopP
        simp [show (185 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 214) ∨
          (404 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 433) by omega]
      omega
  · rcases hh with (⟨hp2, _⟩ | ⟨hp2, _, _⟩) | ⟨hw2, _, _⟩
    · unfold hopNewP at hp2; omega
    · unfold hopOldP at hp2; omega
    · omega

/-- What a CPU costs a waiter for chain `b` with ticket `t`. -/
def cost (n : Nat) (g : Store) (ρ : Cpu → Nat) (b t : Nat) (ck : Cpu) : Nat :=
  if Holds ck b then
    (if holdsHop ck b then hopOwn g ck else ρ ck)
  else if waitP ck.pc ∧ wch ck = b ∧ ck.l "tk" < t then
    (if g "lk_owner" b = ck.l "tk" then
      (if hopP ck.pc then hopOwn g ck else ρ ck)
     else LEND_SECTION_MAX n b)
  else 0

/-- **The rank.** -/
noncomputable def rank : Nat → Sys n → Cpu → Nat
  | 0, s, c => own n s c
  | d + 1, s, c => own n s c +
      if unserved s.g c then cpuSum s.cpu (cost n s.g (rank d s) (wch c) (c.l "tk")) else 0

/-- **Whom CPU `j` waits on.** -/
def aw : Nat → Sys n → Fin n → Fin n → Prop
  | 0, s, j, m => ¬ unserved s.g (s.cpu j) ∧ m = j
  | d + 1, s, j, m =>
      if unserved s.g (s.cpu j) then
        ∃ k, serving s.g (s.cpu k) (wch (s.cpu j)) ∧ aw d s k m
      else m = j

theorem rank_ge_own (d : Nat) (s : Sys n) (c : Cpu) : own n s c ≤ rank d s c := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ d => unfold rank; omega

theorem Holds.busy {c : Cpu} {b : Nat} (h : Holds c b) : busyP c.pc := by
  unfold Holds outerP relP hopNewP hopOldP at h; unfold busyP; omega

theorem waitP_busy {p : Nat} (h : waitP p) : busyP p := by
  unfold waitP at h; unfold busyP; omega

theorem serving.busy {g : Store} {c : Cpu} {b : Nat} (h : serving g c b) : busyP c.pc :=
  h.elim Holds.busy (fun h => waitP_busy h.1)

theorem ownServ.busy {g : Store} {c : Cpu} {b : Nat} (h : ownServ g c b) : busyP c.pc :=
  (serving_iff.2 (Or.inl h)).busy

theorem own_pos {s : Sys n} {c : Cpu} (h : busyP c.pc) : 0 < own n s c := by
  rw [own_busy h]
  have := st_pos c.pc (by unfold busyP at h; omega) (busyB_iff.2 h)
  omega

theorem hopOwn_pos {g : Store} {c : Cpu} (h : hopBusyP c.pc) : 0 < hopOwn g c := by
  rw [hopOwn_busy h]
  have := hopSt_pos c.pc (by unfold hopBusyP at h; omega) (hopBusyB_iff.2 h)
  omega

theorem rank_pos (d : Nat) (s : Sys n) {c : Cpu} (h : busyP c.pc) : 0 < rank d s c :=
  Nat.lt_of_lt_of_le (own_pos h) (rank_ge_own d s c)

theorem wch_hop {c : Cpu} (h : hopP c.pc) : wch c = c.l "ch" := by
  unfold wch; simp [h]

theorem wch_own {c : Cpu} (h : ¬ hopP c.pc) : wch c = c.l "b" := by
  unfold wch; simp [h]

/-! ## Bounds on `hopOwn`, `own`, and `rank` -/

theorem tScan_le (k hi lo : Nat) : tScan k hi lo ≤ LVL * hi := by
  unfold tScan
  (repeat' split) <;> first | exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) | omega

theorem hopOwn_le (hI : Inv s) (hP : PLe s) (j : Fin n) (hb : hopBusyP (s.cpu j).pc) :
    hopOwn s.g (s.cpu j) ≤ LEND_OWN := by
  rw [hopOwn_busy hb]
  have hst := hopSt_le (s.cpu j).pc (by unfold hopBusyP at hb; omega)
  have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
  have hB : tScan (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kB (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : (101 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 125) ∨
          (320 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 344) := by
        unfold kB at h0; (repeat' split at h0) <;> omega
      have hpB : (s.cpu j).l "p" ≤ NPRIO := by
        rcases hr with hr | hr
        · exact Nat.le_of_lt ((hI.cpu j).pB (by omega))
        · exact hP j (by unfold pleP; omega)
      have hNP : NPRIO = 4 := rfl
      have := tScan_le (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q")
      unfold LVL at this; omega
  unfold LEND_OWN; omega

theorem fut_anti (n : Nat) {a b : Nat} (h : a ≤ b) : fut n b ≤ fut n a := by
  by_cases he : a = b
  · subst he; exact Nat.le_refl _
  · by_cases hlt : a < NCLASS
    · have hts := ten_step n hlt
      have ha := ten_anti n (a := a + 1) (b := b) (by omega)
      have h1 := own_failW_le n b
      have hfw : failW n a = n * LEND_SECTION_MAX n (a + 1) := by
        unfold failW LEND_WAIT; simp [hlt]
      have hmul : (2 * n + 1) * LEND_SECTION_MAX n (a + 1) =
          LEND_SECTION_MAX n (a + 1) + n * LEND_SECTION_MAX n (a + 1) +
          n * LEND_SECTION_MAX n (a + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
      unfold fut
      rw [hts, hfw, hmul]
      omega
    · have hge : NCLASS ≤ b := by omega
      have hfb : fut n b = 0 := by
        unfold fut LEND_SECTION_MAX failW
        have : NCLASS - b = 0 := by omega
        simp [this, show ¬ (b < NCLASS) by omega]
      rw [hfb]; exact Nat.zero_le _

theorem st_plus_192_le (p : Nat) (h : p < 598) (c : Cpu) (hp : c.pc = p) :
    st c.pc + t192 c ≤ 244 := by
  by_cases h192 : c.pc = 192
  · unfold t192; rw [h192, st_192, st_195]; split <;> omega
  by_cases h411 : c.pc = 411
  · unfold t192; rw [h411, st_411, st_195]; split <;> omega
  · unfold t192; simp only [h192, h411, false_or, false_and, ↓reduceIte, Nat.add_zero]
    rw [hp]; exact st_le p h

theorem dyn_parts (hI : Inv s) (hP : PLe s) (j : Fin n) (hb : busyP (s.cpu j).pc) :
    st (s.cpu j).pc + t192 (s.cpu j) +
      tScan (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q") +
      tScan (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") +
      tBest (kC (s.cpu j).pc) ((s.cpu j).l "q") +
      tScan (kD (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") +
      tSpin (kS (s.cpu j).pc) s.g (s.cpu j) + 4 * LEND_HOP ≤ LEND_OWN := by
  have hC := hI.cpu j
  have hNP : NPRIO = 4 := rfl
  have hst := st_plus_192_le (s.cpu j).pc (by unfold busyP at hb; omega) (s.cpu j) rfl
  have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
  have hA : tScan (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kA (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : 70 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 78 := by
        unfold kA at h0; (repeat' split at h0) <;> omega
      have := hC.bB (by omega)
      have := tScan_le (kA (s.cpu j).pc) ((s.cpu j).l "b") ((s.cpu j).l "q")
      unfold LVL at this; omega
  have hB : tScan (kB (s.cpu j).pc) ((s.cpu j).l "p") ((s.cpu j).l "q") ≤ 64 := by
    by_cases h0 : kB (s.cpu j).pc = 0
    · rw [h0, tScan_zero]; omega
    · have hr : (101 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 125) ∨
          (320 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 344) := by
        unfold kB at h0; (repeat' split at h0) <;> omega
      have hpB : (s.cpu j).l "p" ≤ NPRIO := by
        rcases hr with hr | hr
        · exact Nat.le_of_lt (hC.pB (by omega))
        · exact hP j (by unfold pleP; omega)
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
  unfold LEND_OWN LEND_HOP
  omega

theorem hopG_failB_le (n oc lo : Nat) (hle : oc ≤ lo) :
    hopG n lo + failB n oc ≤ 4 * LEND_HOP + fut n oc + failW n oc := by
  have hfa := fut_anti n hle
  have hnc : NCLASS - lo ≤ 3 := by unfold NCLASS; omega
  have h1 : LEND_HOP * (NCLASS - lo) ≤ 3 * LEND_HOP := by
    calc LEND_HOP * (NCLASS - lo) ≤ LEND_HOP * 3 := Nat.mul_le_mul_left _ hnc
      _ = 3 * LEND_HOP := Nat.mul_comm _ _
  have h2 : failB n oc ≤ failW n oc + LEND_HOP := by
    unfold failB failW; split <;> omega
  unfold hopG
  omega

theorem hopG_wait_failB_le (n oc ch : Nat) (hlt : oc < ch) (hch : ch ≤ NCLASS) :
    hopG n ch + failB n oc + LEND_WAIT n ch + LEND_OWN ≤ 4 * LEND_HOP + LEND_SECTION_MAX n oc := by
  have hoc : oc < NCLASS := by omega
  have hts := ten_step n hoc
  have ha := ten_anti n (a := oc + 1) (b := ch) (by omega)
  have hwa := wait_anti n (a := oc + 1) (b := ch) (by omega)
  have h1 := own_failW_le n ch
  have hnc : NCLASS - ch ≤ 3 := by unfold NCLASS; omega
  have h2 : LEND_HOP * (NCLASS - ch) ≤ 3 * LEND_HOP := by
    calc LEND_HOP * (NCLASS - ch) ≤ LEND_HOP * 3 := Nat.mul_le_mul_left _ hnc
      _ = 3 * LEND_HOP := Nat.mul_comm _ _
  have hfb : failB n oc = LEND_WAIT n (oc + 1) + LEND_HOP := by
    unfold failB; simp [hoc]
  have hmul : (2 * n + 1) * LEND_SECTION_MAX n (oc + 1) =
      LEND_SECTION_MAX n (oc + 1) + LEND_WAIT n (oc + 1) + LEND_WAIT n (oc + 1) := by
    unfold LEND_WAIT
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
  unfold hopG fut
  rw [hts, hfb, hmul]
  omega

/-- **An own-chain tenure's rank fits in `LEND_SECTION_MAX n b`.** -/
theorem own_le (hI : Inv s) (hP : PLe s) (j : Fin n) (b : Nat)
    (hs : ownServ s.g (s.cpu j) b) :
    own n s (s.cpu j) +
      (if unserved s.g (s.cpu j) then LEND_WAIT n (wch (s.cpu j)) else 0) ≤
    LEND_SECTION_MAX n b := by
  have hb := hs.busy
  have hC := hI.cpu j
  have hparts := dyn_parts hI hP j hb
  have hocEq : (s.cpu j).l "oc" = b := by
    rcases hs with ⟨_, hoc⟩ | ⟨hw, hwc, _⟩
    · exact hoc
    · have hch : (s.cpu j).l "b" = (s.cpu j).l "oc" := by
        rcases hw with h | h
        · exact hC.chB (Or.inl (by omega))
        · exact hC.chB (Or.inr (by omega))
      have hnh : ¬ hopP (s.cpu j).pc := by unfold hopP; omega
      rw [wch_own hnh, hch] at hwc
      exact hwc
  have hP0 : tPre n (kP (s.cpu j).pc) s.g (s.cpu j) = 0 := by
    have : kP (s.cpu j).pc = 0 := by
      rcases hs with ⟨hp, _⟩ | ⟨hw, _, _⟩
      · unfold outerP relP at hp; unfold kP; split <;> omega
      · unfold kP; split <;> omega
    rw [this]; rfl
  have hOWN := own_failW_le n b
  have hge := ten_ge n b
  rw [own_busy hb]
  unfold dyn
  rw [hP0]
  by_cases hu : unserved s.g (s.cpu j)
  · -- waiting unserved at a hop (`197..201`) while holding `oc = b`
    simp only [hu, ↓reduceIte]
    have hw := hu.1
    rcases hs with ⟨hp, _⟩ | ⟨hw1, hwc, hlo⟩
    · have hpc : (197 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 201) ∨
          (416 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 420) := by
        unfold outerP relP at hp; unfold waitP at hw; omega
      have hwc : wch (s.cpu j) = (s.cpu j).l "ch" := wch_hop (by unfold hopP; omega)
      have hpos := hC.chPos (by omega)
      have ha := hC.chAbove (by omega) hpos
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) ≤
          hopG n ((s.cpu j).l "ch") + failB n b := by
        rcases hpc with hpc | hpc
        · have hkH : kH (s.cpu j).pc = 4 := by unfold kH; (repeat' split) <;> omega
          rw [hkH]; unfold tHop; simp [hocEq]; split <;> omega
        · have hkH : kH (s.cpu j).pc = 14 := by unfold kH; (repeat' split) <;> omega
          rw [hkH]; unfold tHop; simp [hocEq]; split <;> omega
      have hstep := hopG_wait_failB_le n b ((s.cpu j).l "ch") (by omega) ha.2
      rw [hwc]
      omega
    · exact absurd hlo (by rw [← hwc]; exact hu.2)
  · simp only [hu, ↓reduceIte, Nat.add_zero]
    by_cases hk1 : kH (s.cpu j).pc = 1
    · have hr : (34 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 50) ∨ (54 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 100) ∨
          (272 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 319) := by
        unfold kH at hk1; (repeat' split at hk1) <;> omega
      have hocK : (s.cpu j).l "oc" = s.g "cls" ((s.cpu j).l "l") + 1 := by
        rcases hs with ⟨hp, _⟩ | ⟨hw, _, _⟩
        · exact hC.ocK (by unfold outerP relP at hp; omega)
        · exact hC.ocK (by omega)
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = hopG n b + failB n b := by
        rw [hk1]; unfold tHop; simp [← hocK, hocEq]
      have hle := hopG_failB_le n b b (Nat.le_refl _)
      unfold fut at hle
      rw [htH]; omega
    by_cases hk2 : kH (s.cpu j).pc = 2
    · have hr : (101 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 189) ∨
          (320 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 408) := by
        unfold kH at hk2; (repeat' split at hk2) <;> omega
      have hcur : b ≤ curCh (s.cpu j) := by
        unfold curCh
        by_cases hch0 : (s.cpu j).l "ch" = 0
        · simp [hch0, hocEq]
        · simp only [hch0, ↓reduceIte]
          have := (hC.chAbove (by omega) hch0).1; omega
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = hopG n (curCh (s.cpu j)) + failB n b := by
        rw [hk2]; unfold tHop; simp [hocEq]
      have hle := hopG_failB_le n b (curCh (s.cpu j)) hcur
      unfold fut at hle
      rw [htH]; omega
    by_cases hk3 : kH (s.cpu j).pc = 3
    · have hr : (s.cpu j).pc = 190 ∨ (s.cpu j).pc = 192 ∨ (s.cpu j).pc = 195 ∨ (s.cpu j).pc = 196 := by
        unfold kH at hk3; (repeat' split at hk3) <;> omega
      by_cases hch0 : (s.cpu j).l "ch" = 0
      · have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = 0 := by
          rw [hk3]; unfold tHop; simp [hch0]
        rw [htH]; omega
      · have ha := hC.chAbove (by omega) hch0
        have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) ≤
            hopG n ((s.cpu j).l "ch") + failB n b + LEND_WAIT n ((s.cpu j).l "ch") := by
          rw [hk3]; unfold tHop; simp [hch0, hocEq]; split <;> omega
        have hstep := hopG_wait_failB_le n b ((s.cpu j).l "ch") (by omega) ha.2
        omega
    by_cases hk4 : kH (s.cpu j).pc = 4
    · have hr : 197 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 204 := by
        unfold kH at hk4; (repeat' split at hk4) <;> omega
      have hpos := hC.chPos (by omega)
      have ha := hC.chAbove (by omega) hpos
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) ≤
          hopG n ((s.cpu j).l "ch") + failB n b := by
        rw [hk4]; unfold tHop; simp [hocEq]; split <;> omega
      have hle := hopG_failB_le n b ((s.cpu j).l "ch") (by omega)
      unfold fut at hle
      omega
    by_cases hk13 : kH (s.cpu j).pc = 13
    · have hr : (s.cpu j).pc = 409 ∨ (s.cpu j).pc = 411 ∨ (s.cpu j).pc = 414 ∨ (s.cpu j).pc = 415 := by
        unfold kH at hk13; (repeat' split at hk13) <;> omega
      by_cases hch0 : (s.cpu j).l "ch" = 0
      · have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = 0 := by
          rw [hk13]; unfold tHop; simp [hch0]
        rw [htH]; omega
      · have ha := hC.chAbove (by omega) hch0
        have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) ≤
            hopG n ((s.cpu j).l "ch") + failB n b + LEND_WAIT n ((s.cpu j).l "ch") := by
          rw [hk13]; unfold tHop; simp [hch0, hocEq]; split <;> omega
        have hstep := hopG_wait_failB_le n b ((s.cpu j).l "ch") (by omega) ha.2
        omega
    by_cases hk14 : kH (s.cpu j).pc = 14
    · have hr : 416 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 423 := by
        unfold kH at hk14; (repeat' split at hk14) <;> omega
      have hpos := hC.chPos (by omega)
      have ha := hC.chAbove (by omega) hpos
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) ≤
          hopG n ((s.cpu j).l "ch") + failB n b := by
        rw [hk14]; unfold tHop; simp [hocEq]; split <;> omega
      have hle := hopG_failB_le n b ((s.cpu j).l "ch") (by omega)
      unfold fut at hle
      omega
    by_cases hk5 : kH (s.cpu j).pc = 5
    · have hr : (209 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 212) ∨ (215 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 240) ∨
          (428 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 431) ∨ (434 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 459) := by
        unfold kH at hk5; (repeat' split at hk5) <;> omega
      have hpos := hC.chPos (by omega)
      have ha := hC.chAbove (by omega) hpos
      have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) =
          hopG n ((s.cpu j).l "ch") + failB n b := by
        rw [hk5]; unfold tHop; simp [hocEq]
      have hle := hopG_failB_le n b ((s.cpu j).l "ch") (by omega)
      unfold fut at hle
      rw [htH]; omega
    · have htH : tHop n (kH (s.cpu j).pc) s (s.cpu j) = 0 := by
        unfold tHop; simp [hk1, hk2, hk3, hk4, hk5, hk13, hk14]
      rw [htH]; omega

/-! ## `rank_le` -/

theorem rank_zero (s : Sys n) (c : Cpu) : rank 0 s c = own n s c := rfl

theorem rank_succ (d : Nat) (s : Sys n) (c : Cpu) :
    rank (d + 1) s c = own n s c +
      if unserved s.g c then cpuSum s.cpu (cost n s.g (rank d s) (wch c) (c.l "tk")) else 0 :=
  rfl

theorem cost_le (hI : Inv s) (hP : PLe s) {ρ : Cpu → Nat} {b t : Nat} {k : Fin n}
    (h : ownServ s.g (s.cpu k) b → ρ (s.cpu k) ≤ LEND_SECTION_MAX n b) :
    cost n s.g ρ b t (s.cpu k) ≤ LEND_SECTION_MAX n b := by
  unfold cost
  split
  · rename_i hh
    split
    · rename_i hhop
      exact Nat.le_trans (hopOwn_le hI hP k (holdsHop_busy hhop)) (ten_ge n b)
    · rename_i hnhop
      have ho : ownServ s.g (s.cpu k) b := by
        rcases hh with ⟨hp, rfl⟩ | hhh
        · exact Or.inl ⟨hp, rfl⟩
        · exact absurd hhh hnhop
      exact h ho
  · split
    · rename_i hw
      split
      · rename_i he
        split
        · rename_i hhp
          have h197 : (197 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 201) ∨
              (416 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 420) := by
            have := hw.1; unfold waitP at this; unfold hopP at hhp; omega
          exact Nat.le_trans (hopOwn_le hI hP k (by unfold hopBusyP; omega)) (ten_ge n b)
        · rename_i hnhp
          have ho : ownServ s.g (s.cpu k) b := by
            have h1 := hw.1; unfold waitP at h1; unfold hopP at hnhp
            exact Or.inr ⟨by omega, hw.2.1, he⟩
          exact h ho
      · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- **An own-chain tenure's recursive rank is within `LEND_SECTION_MAX n b`.** -/
theorem rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) :
    ∀ (d : Nat) (j : Fin n) (b : Nat), ownServ s.g (s.cpu j) b →
      rank d s (s.cpu j) ≤ LEND_SECTION_MAX n b := by
  have hI := inv_reach hr
  have hP := ple_reach hr
  intro d
  induction d with
  | zero =>
    intro j b hs
    have h0 := own_le hI hP j b hs
    rw [rank_zero]; omega
  | succ d ih =>
    intro j b hs
    have h0 := own_le hI hP j b hs
    rw [rank_succ]
    by_cases hu : unserved s.g (s.cpu j)
    · simp only [hu, ↓reduceIte] at h0 ⊢
      have := cpuSum_le_mul (cpu := s.cpu)
        (h := cost n s.g (rank d s) (wch (s.cpu j)) ((s.cpu j).l "tk"))
        (B := LEND_SECTION_MAX n (wch (s.cpu j))) (fun k => cost_le hI hP (fun hk => ih k _ hk))
      unfold LEND_WAIT at h0; omega
    · simp only [hu, ↓reduceIte] at h0 ⊢; omega

/-! ## Other-CPU monotonicity (`busy_keeps_cls`, `own_other`, `hopOwn_other`) -/

theorem spin_wch {c : Cpu} (h : waitP c.pc) : spinCh (kS c.pc) c = wch c := by
  unfold waitP at h
  unfold spinCh kS wch hopP
  (repeat' split) <;> omega

theorem kS_zero {p : Nat} (h : ¬ waitP p) : kS p = 0 := by
  unfold waitP at h; unfold kS; (repeat' split) <;> omega

theorem step_other (m k : Fin n) (v : Nat) (hk : k ≠ m) :
    (step prog s m v).cpu k = s.cpu k :=
  Model.step_cpu_other prog s m k v hk

theorem busy_alive (hI : Inv s) {j : Fin n} (hb : busyP (s.cpu j).pc) :
    s.g "gets" ((s.cpu j).l "l") % 2 = 0 := by
  unfold busyP at hb
  rcases hb with h1 | h2 | h3
  · exact inUse_alive hI (Or.inr (Or.inl (by omega)))
  · exact inUse_alive hI (Or.inr (Or.inl (by omega)))
  · exact inUse_alive hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

theorem busy_keeps_cls (hI : Inv s) (m j : Fin n) (v : Nat) (hb : busyP (s.cpu j).pc) :
    (step prog s m v).g "cls" ((s.cpu j).l "l") = s.g "cls" ((s.cpu j).l "l") := by
  have hal := busy_alive hI hb
  cases hx : ((s.cpu m).pc == 590 || (s.cpu m).pc == 594) with
  | false => exact step_keeps_w clsWTbl m v hx _
  | true =>
    have hx' : (s.cpu m).pc = 590 ∨ (s.cpu m).pc = 594 := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hx
    rcases hx' with hp | hp
    · have hdead := ((hI.cpu m).retB (by omega)).1
      have hne : (s.cpu j).l "l" ≠ (s.cpu m).l "rl" := fun e => by rw [e] at hal; omega
      rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
      simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne]
    · have hdead := ((hI.cpu m).retB (by omega)).1
      have hne : (s.cpu j).l "l" ≠ (s.cpu m).l "rl" := fun e => by rw [e] at hal; omega
      rw [step_plain (by rw [hp, prog_eq]; rfl) rfl]
      simp [execInstr, Ref.eval, Ref.at, Expr.eval, Store.set_def, hne]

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

theorem tSpin_other {g g' : Store} {c : Cpu}
    (h : waitP c.pc → g' "lk_owner" (wch c) = g "lk_owner" (wch c) ∨ unserved g c) :
    tSpin (kS c.pc) g' c ≤ tSpin (kS c.pc) g c := by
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

theorem own_other (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m j : Fin n) (v : Nat) (hjm : j ≠ m) (hb : busyP (s.cpu j).pc) :
    own n (step prog s m v) (s.cpu j) ≤ own n s (s.cpu j) := by
  have hI := inv_reach hr
  have hcls := busy_keeps_cls hI m j v hb
  have hS := tSpin_other (g := s.g) (g' := (step prog s m v).g) (c := s.cpu j)
    (fun hw => owner_other hn hr m v j hjm hw)
  have hP : tPre n (kP (s.cpu j).pc) (step prog s m v).g (s.cpu j) =
      tPre n (kP (s.cpu j).pc) s.g (s.cpu j) := by
    unfold tPre; split <;> simp [hcls]
  have hstM : staleHop s (s.cpu j) → staleHop (step prog s m v) (s.cpu j) := fun hs => by
    have := staleHop_step_other hI m j v hjm hs
    rwa [step_other m j v hjm] at this
  have hstM2 : staleHop2 s (s.cpu j) → staleHop2 (step prog s m v) (s.cpu j) := fun hs => by
    have := staleHop2_step_other hI m j v hjm hs
    rwa [step_other m j v hjm] at this
  have hH : tHop n (kH (s.cpu j).pc) (step prog s m v) (s.cpu j) ≤
      tHop n (kH (s.cpu j).pc) s (s.cpu j) := by
    unfold tHop
    by_cases h1 : kH (s.cpu j).pc = 1
    · simp only [h1, ↓reduceIte, hcls]; exact Nat.le_refl _
    by_cases h2 : kH (s.cpu j).pc = 2
    · simp only [h1, h2, ↓reduceIte]; exact Nat.le_refl _
    by_cases h3 : kH (s.cpu j).pc = 3
    · simp only [h3, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hch0 : (s.cpu j).l "ch" = 0
      · simp only [hch0, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hch0, ↓reduceIte]
        have hstI : @ite _ (staleHop (step prog s m v) (s.cpu j)) (Classical.propDecidable _) 0
            (hopG n ((s.cpu j).l "ch") + failB n ((s.cpu j).l "oc")) ≤
            @ite _ (staleHop s (s.cpu j)) (Classical.propDecidable _) 0
            (hopG n ((s.cpu j).l "ch") + failB n ((s.cpu j).l "oc")) := by
          by_cases hs : staleHop s (s.cpu j)
          · simp only [hs, hstM hs, ↓reduceIte]; exact Nat.le_refl _
          · by_cases hs' : staleHop (step prog s m v) (s.cpu j) <;> simp [hs, hs']
        omega
    by_cases h4 : kH (s.cpu j).pc = 4
    · simp only [h1, h2, h3, h4, ↓reduceIte]
      by_cases hs : staleHop s (s.cpu j)
      · simp only [hs, hstM hs, ↓reduceIte]; exact Nat.le_refl _
      · by_cases hs' : staleHop (step prog s m v) (s.cpu j) <;> simp [hs, hs']
    by_cases h13 : kH (s.cpu j).pc = 13
    · simp only [h13, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hch0 : (s.cpu j).l "ch" = 0
      · simp only [hch0, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hch0, ↓reduceIte]
        have hstI : @ite _ (staleHop2 (step prog s m v) (s.cpu j)) (Classical.propDecidable _) 0
            (hopG n ((s.cpu j).l "ch") + failB n ((s.cpu j).l "oc")) ≤
            @ite _ (staleHop2 s (s.cpu j)) (Classical.propDecidable _) 0
            (hopG n ((s.cpu j).l "ch") + failB n ((s.cpu j).l "oc")) := by
          by_cases hs : staleHop2 s (s.cpu j)
          · simp only [hs, hstM2 hs, ↓reduceIte]; exact Nat.le_refl _
          · by_cases hs' : staleHop2 (step prog s m v) (s.cpu j) <;> simp [hs, hs']
        omega
    by_cases h14 : kH (s.cpu j).pc = 14
    · simp only [h14, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hs : staleHop2 s (s.cpu j)
      · simp only [hs, hstM2 hs, ↓reduceIte]; exact Nat.le_refl _
      · by_cases hs' : staleHop2 (step prog s m v) (s.cpu j) <;> simp [hs, hs']
    · simp only [h1, h2, h3, h4, h13, h14, ↓reduceIte]; exact Nat.le_refl _
  rw [own_busy hb, own_busy hb]
  unfold dyn
  omega

theorem hopOwn_other (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (m j : Fin n) (v : Nat) (hjm : j ≠ m) :
    hopOwn (step prog s m v).g (s.cpu j) ≤ hopOwn s.g (s.cpu j) := by
  by_cases hhb : hopBusyP (s.cpu j).pc
  · rw [hopOwn_busy hhb, hopOwn_busy hhb]
    have hS := tSpin_other (g := s.g) (g' := (step prog s m v).g) (c := s.cpu j)
      (fun hw => owner_other hn hr m v j hjm hw)
    omega
  · rw [hopOwn_idle hhb, hopOwn_idle hhb]; exact Nat.le_refl _

/-! ## `cost_step` and `rank_step` -/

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
    · -- KeptF
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (K.holds _).2 hH
        simp only [hH, hH', ↓reduceIte]
        by_cases hhh : holdsHop (s.cpu k) (wch (s.cpu j))
        · have hhh' := (K.hopH _).2 hhh
          simp only [hhh, hhh', ↓reduceIte]
          have hhb : hopBusyP (s.cpu k).pc := holdsHop_busy hhh
          have hnu : ¬ unserved s.g (s.cpu k) := holdsHop_not_unserved hhh
          have hdrop := K.hopRk hhb hnu
          exact ⟨Nat.le_of_lt hdrop, fun _ _ => hdrop⟩
        · have hhh' : ¬ holdsHop ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            hhh ((K.hopH _).1 h)
          simp only [hhh, hhh', ↓reduceIte]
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
              by_cases hhp : hopP (s.cpu k).pc
              · have hhp' := (K.hp hw).2 hhp
                simp only [eq_true hhp, eq_true hhp', ↓reduceIte]
                have hhb : hopBusyP (s.cpu k).pc := by
                  unfold waitP at hw; unfold hopP at hhp; unfold hopBusyP; omega
                have hnu : ¬ unserved s.g (s.cpu k) := fun u => u.2 (by rw [hA.1]; exact hsv)
                have hdrop := K.hopRk hhb hnu
                exact ⟨Nat.le_of_lt hdrop, fun _ _ => hdrop⟩
              · have hhp' : ¬ hopP ((step prog s k v).cpu k).pc := fun h => hhp ((K.hp hw).1 h)
                simp only [eq_false hhp, eq_false hhp', ↓reduceIte]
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
    · -- DrawF
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (D.holds _).2 hH
        simp only [hH, hH', ↓reduceIte]
        by_cases hhh : holdsHop (s.cpu k) (wch (s.cpu j))
        · exfalso
          -- No DrawF pc (`41, 196, 289`) has `holdsHop`!
          have h1 := D.w0
          have h2 : ¬ hopNewP (s.cpu k).pc ∧ ¬ hopOldP (s.cpu k).pc := by
            have := D.rk
            -- Actually `holdsHop` implies `¬ waitP`, wait: we can check `D.hopH`? No, check `rank_le`!
            -- Wait: if `hhh`, `D` cannot happen at `holdsHop`? Let's prove `DrawF` has `¬ holdsHop`!
            -- Wait: we don't even need `¬ holdsHop` if `D.lo` keeps `lk_owner` and `holdsHop`? No, `hopOwn` could stay same!
            -- Let's add `noHop : ∀ x, ¬ holdsHop c x`? Wait: check `41, 196, 289`! NONE of `41, 196, 289` is in `hopNewP` or `hopOldP`!
            -- Even simpler: at `41, 196, 289`, `s.cpu k` is NOT in `hopNewP ∨ hopOldP` because `D.w1` is `waitP c'.pc`!
            -- WAIT: we know `Holds (s.cpu k) b` AND `waitP ((step prog s k v).cpu k).pc`, so `k` enters `waitP` while holding `b`!
            -- By `lock_order` on `hr.next k v` (`Holds c' b` and `waitP c'.pc`), `b < wch c'` AND by `two_chains_ascend` or `outerP`...
            -- Look at `Holds c' b` and `waitP c'.pc`: `c'.pc ∈ {42..46, 197..201, 290..294}`, NONE of which is in `hopNewP` or `hopOldP`!!
            -- SO `(D.hopH _).2 hhh` IMMEDIATELY CONTRADICTS `D.w1`!!
            have hhh' := (D.hopH _).2 hhh
            have hw1 := D.w1
            rcases hhh' with ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> unfold hopNewP hopOldP waitP at * <;> omega
          rcases hhh with ⟨h1, _⟩ | ⟨h1, _, _⟩
          · exact h2.1 h1
          · exact h2.2 h1
        · have hhh' : ¬ holdsHop ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            hhh ((D.hopH _).1 h)
          simp only [hhh, hhh', ↓reduceIte]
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
    · -- EnterF
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · have hH' := (E.holds _).2 (Or.inl hH)
        have hhh : ¬ holdsHop (s.cpu k) (wch (s.cpu j)) := fun h => by
          have hw := E.w0
          rcases h with ⟨h1, _⟩ | ⟨h1, _, _⟩
          · unfold hopNewP at h1; unfold waitP at hw; omega
          · unfold hopOldP at h1; unfold waitP at hw; omega
        have hhh' : ¬ holdsHop ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h => by
          rcases (E.hopH _).1 h with h1 | ⟨_, e⟩
          · exact hhh h1
          · exact hI.chains.tkNot k k (wch (s.cpu j)) hH E.w0 e.symm (by rw [e]; exact E.sv.symm)
        simp only [hH, hH', hhh, hhh', ↓reduceIte]
        exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · by_cases hb0 : wch (s.cpu j) = wch (s.cpu k)
        · have hH' := (E.holds _).2 (Or.inr hb0)
          have hsv : s.g "lk_owner" (wch (s.cpu j)) = (s.cpu k).l "tk" := by rw [hb0]; exact E.sv
          have hA : waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk" :=
            ⟨E.w0, hb0.symm, by rw [← hsv]; exact hlt⟩
          simp only [hH, hH', hA, and_self, hsv, ↓reduceIte]
          by_cases hhp : hopP (s.cpu k).pc
          · have hhh' := (E.hopH _).2 (Or.inr ⟨hhp, hb0⟩)
            simp only [eq_true hhp, hhh', ↓reduceIte]
            have hdrop := E.hopRk hhp
            exact ⟨Nat.le_of_lt hdrop, fun _ _ => hdrop⟩
          · have hhh' : ¬ holdsHop ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h => by
              rcases (E.hopH _).1 h with h1 | ⟨h1, _⟩
              · have hw := E.w0
                rcases h1 with ⟨ha, _⟩ | ⟨ha, _, _⟩
                · unfold hopNewP at ha; unfold waitP at hw; omega
                · unfold hopOldP at ha; unfold waitP at hw; omega
              · exact hhp h1
            simp only [eq_false hhp, hhh', ↓reduceIte]
            exact ⟨(ihk (waitP_busy E.w0)).1, fun _ ha => (ihk (waitP_busy E.w0)).2 ha⟩
        · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            ((E.holds _).1 h).elim hH hb0
          have hA : ¬ (waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk") := fun h => hb0 h.2.1.symm
          simp only [hH, hH', hA, E.w1, false_and, ↓reduceIte]
          exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
            (fun h => absurd h.2.1.symm hb0)⟩
    · -- ServeF b0
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · by_cases e : wch (s.cpu j) = b0
        · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            ((S.holds _).1 h).2 e
          simp only [hH, hH', S.w1, false_and, ↓reduceIte]
          refine ⟨Nat.zero_le _, fun _ _ => ?_⟩
          split
          · rename_i hhh; exact hopOwn_pos (holdsHop_busy hhh)
          · exact rank_pos d s hH.busy
        · have hH' := (S.holds _).2 ⟨hH, e⟩
          have hhh : ¬ holdsHop (s.cpu k) (wch (s.cpu j)) := S.noOtherHop _ e
          have hhh' : ¬ holdsHop ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
            hhh ((S.hopH _).1 h).1
          simp only [hH, hH', hhh, hhh', ↓reduceIte]
          exact ⟨(ihk hH.busy).1, fun _ ha => (ihk hH.busy).2 ha⟩
      · have hH' : ¬ Holds ((step prog s k v).cpu k) (wch (s.cpu j)) := fun h =>
          hH ((S.holds _).1 h).1
        simp only [hH, hH', S.w0, S.w1, false_and, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
          (fun h => absurd h.1 S.w0)⟩
  · -- k ≠ m
    have ihk := ih k
    rw [step_other m k v hkm] at ihk ⊢
    unfold cost
    by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
    · simp only [hH, ↓reduceIte]
      by_cases hhh : holdsHop (s.cpu k) (wch (s.cpu j))
      · simp only [hhh, ↓reduceIte]
        refine ⟨hopOwn_other hn hr m k v hkm, fun _ ha => ?_⟩
        exfalso
        have hnu : ¬ unserved s.g (s.cpu k) := hopServ_not_unserved (Or.inl hhh)
        have ekm : m = k := by
          cases d with
          | zero => exact ha.2
          | succ d => simp only [aw, hnu, ↓reduceIte] at ha; exact ha
        exact hkm ekm.symm
      · simp only [hhh, ↓reduceIte]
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
          by_cases hhp : hopP (s.cpu k).pc
          · simp only [eq_true hhp, ↓reduceIte]
            refine ⟨hopOwn_other hn hr m k v hkm, fun _ ha => ?_⟩
            exfalso
            have hnu : ¬ unserved s.g (s.cpu k) := fun u => u.2 (by rw [hA.2.1]; exact hsv)
            have ekm : m = k := by
              cases d with
              | zero => exact ha.2
              | succ d => simp only [aw, hnu, ↓reduceIte] at ha; exact ha
            exact hkm ekm.symm
          · simp only [eq_false hhp, ↓reduceIte]
            exact ⟨(ihk (waitP_busy hA.1)).1, fun _ ha => (ihk (waitP_busy hA.1)).2 ha⟩
        · simp only [hsv, ↓reduceIte]
          refine ⟨?_, fun hs => hs.elim (fun h => absurd h hH) (fun h => absurd h.2.2 hsv)⟩
          split
          · rename_i he
            split
            · rename_i hhp
              have h197 : (197 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 201) ∨
              (416 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 420) := by
                have := hA.1; unfold waitP at this; unfold hopP at hhp; omega
              have hI' := inv_reach (hr.next m v)
              have hle := hopOwn_le hI' (ple_reach (hr.next m v)) k (by rw [step_other m k v hkm]; unfold hopBusyP; omega)
              rw [step_other m k v hkm] at hle
              exact Nat.le_trans hle (ten_ge n _)
            · rename_i hnhp
              have hho : ownServ (step prog s m v).g ((step prog s m v).cpu k) (wch (s.cpu j)) := by
                rw [step_other m k v hkm]
                have h1 := hA.1; unfold waitP at h1; unfold hopP at hnhp
                exact Or.inr ⟨by omega, hA.2.1, he⟩
              have := rank_le hn (hr.next m v) d k (wch (s.cpu j)) hho
              rw [step_other m k v hkm] at this
              exact this
          · exact Nat.le_refl _
      · simp only [hA, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hs => hs.elim (fun h => absurd h hH)
          (fun h => absurd ⟨h.1, h.2.1, by rw [← h.2.2]; exact hlt⟩ hA)⟩

/-- **No step raises a rank, and the awaited CPU's step lowers it.** -/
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
      exact ⟨own_other hn hr m j v hjm hb, fun ha => absurd ha.2.symm hjm⟩
  | succ d ih =>
    intro j hb
    rw [rank_succ, rank_succ]
    by_cases hjm : j = m
    · subst hjm
      by_cases hu : unserved s.g (s.cpu j)
      · rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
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
      · simp only [hu, ↓reduceIte, Nat.add_zero]
        suffices h : own n (step prog s j v) ((step prog s j v).cpu j) +
            (if unserved (step prog s j v).g ((step prog s j v).cpu j) then
              cpuSum (step prog s j v).cpu (cost n (step prog s j v).g (rank d (step prog s j v))
                (wch ((step prog s j v).cpu j)) (((step prog s j v).cpu j).l "tk")) else 0) <
            own n s (s.cpu j) from ⟨Nat.le_of_lt h, fun _ => h⟩
        rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
        · have h0 := K.rk hb hu
          have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) := fun u => by
            obtain ⟨e1, e2⟩ := K.tk (K.wt.1 u.1)
            have h2 := u.2
            rw [e1, e2, K.lo] at h2
            exact hu ⟨K.wt.1 u.1, h2⟩
          simp only [hu', ↓reduceIte]; omega
        · have h0 := D.rk
          have hI' := inv_reach (hr.next j v)
          have hsum : (if unserved (step prog s j v).g ((step prog s j v).cpu j) then
              cpuSum (step prog s j v).cpu (cost n (step prog s j v).g (rank d (step prog s j v))
                (wch ((step prog s j v).cpu j)) (((step prog s j v).cpu j).l "tk")) else 0) ≤
              LEND_WAIT n b0 := by
            split
            · rw [D.ch]
              exact cpuSum_le_mul (fun k => cost_le hI' (ple_reach (hr.next j v)) (fun hk =>
                rank_le hn (hr.next j v) d k b0 hk))
            · exact Nat.zero_le _
          omega
        · have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) :=
            fun u => E.w1 u.1
          simp only [hu', ↓reduceIte]; exact E.rk
        · have hu' : ¬ unserved (step prog s j v).g ((step prog s j v).cpu j) :=
            fun u => S.w1 u.1
          simp only [hu', ↓reduceIte]; exact S.rk
    · rw [step_other m j v hjm]
      have hown := own_other hn hr m j v hjm hb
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

/-! ## Every ticket has its CPU (`Tk`, `awaited_exists`) -/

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

theorem tk_init : Tk (init n) := fun b t h1 h2 => by simp [init] at h2

theorem tickets_held (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : Tk s := by
  induction hr with
  | refl => exact tk_init
  | next i v hr ih => exact tk_step hn hr ih i v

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

def DEPTH : Nat := NCLASS + 1

theorem awaited_some (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) :
    ∀ (d : Nat) (j : Fin n), (unserved s.g (s.cpu j) → NCLASS < wch (s.cpu j) + d) →
      ∃ m, aw d s j m := by
  have hI := inv_reach hr
  have hLO := lock_order hr
  intro d
  induction d with
  | zero =>
    intro j hd
    refine ⟨j, fun hu => ?_, rfl⟩
    have := (wait_bound hI hu.1).2
    have := hd hu
    omega
  | succ d ih =>
    intro j hd
    by_cases hu : unserved s.g (s.cpu j)
    · obtain ⟨k, hk⟩ := served_exists hn hr j hu
      obtain ⟨m, hm⟩ := ih k (fun huk => by
        rcases hk with hh | hh
        · have := hLO k _ (Or.inr (Or.inr (Or.inr (Or.inr huk.1)))) hh
          have := hd hu
          omega
        · exact absurd hh.2.2 (by rw [← hh.2.1]; exact huk.2))
      exact ⟨m, by simp only [aw, hu, ↓reduceIte]; exact ⟨k, hk, hm⟩⟩
    · exact ⟨j, by simp only [aw, hu, ↓reduceIte]⟩

theorem awaited_exists (hn : n ≤ MAX_CPUS)
    (hr : Reach prog (init n) s) (j : Fin n) : ∃ m, aw DEPTH s j m :=
  awaited_some hn hr DEPTH j (fun _ => by unfold DEPTH; omega)

/-! ## The bounds -/

abbrev LAw (j : Fin n) (s : Sys n) (m : Fin n) : Prop := aw DEPTH s j m

def LMeas (j : Fin n) (s : Sys n) (r : Nat) : Prop := rank DEPTH s (s.cpu j) ≤ r

theorem ranked (hn : n ≤ MAX_CPUS) (j : Fin n) (P : Sys n → Prop)
    (hP : ∀ s, P s → busyP (s.cpu j).pc) :
    Ranked prog (init n) P (LAw j) (LMeas j) where
  pos := fun _ hp hm => Nat.lt_of_lt_of_le (rank_pos DEPTH _ (hP _ hp)) hm
  step := fun k v hr hp hm _ => by
    obtain ⟨h1, h2⟩ := rank_step hn hr k v DEPTH j (hP _ hp)
    exact ⟨_, Nat.le_refl _, Nat.le_trans h1 hm, fun ha => Nat.lt_of_lt_of_le (h2 ha) hm⟩

/-- Combined tenure measure: `hopOwn` while serving a hop chain, `rank DEPTH` while serving own chain. -/
noncomputable def TMeas (j : Fin n) (b : Nat) (s : Sys n) (r : Nat) : Prop :=
  (if hopServ s.g (s.cpu j) b then hopOwn s.g (s.cpu j) else rank DEPTH s (s.cpu j)) ≤ r

theorem ranked_tenure (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat) :
    Ranked prog (init n) (fun s => serving s.g (s.cpu j) b) (LAw j) (TMeas j b) where
  pos := by
    intro s r _ hs hm
    unfold TMeas at hm
    by_cases hh : hopServ s.g (s.cpu j) b
    · simp only [hh, ↓reduceIte] at hm
      exact Nat.lt_of_lt_of_le (hopOwn_pos (hopServ_busy hh)) hm
    · simp only [hh, ↓reduceIte] at hm
      exact Nat.lt_of_lt_of_le (rank_pos DEPTH s hs.busy) hm
  step := by
    intro s r k v hr hs hm hs'
    have hI := inv_reach hr
    have hI' := inv_reach (hr.next k v)
    -- `hopServ` cannot flip while `serving` stays true across one step!
    have hflip : hopServ (step prog s k v).g ((step prog s k v).cpu j) b ↔ hopServ s.g (s.cpu j) b := by
      by_cases hjk : j = k
      · subst hjk
        rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
        · constructor
          · rintro (hh | ⟨hw, hwc, hlo⟩)
            · exact Or.inl ((K.hopH _).1 hh)
            · have hw0 := K.wt.1 (by unfold waitP; omega)
              have hhp0 := (K.hp hw0).1 (by unfold hopP; omega)
              obtain ⟨e1, e2⟩ := K.tk hw0
              rw [e1] at hwc
              rw [K.lo, e2] at hlo
              exact Or.inr ⟨by unfold waitP at hw0; unfold hopP at hhp0; omega, hwc, hlo⟩
          · rintro (hh | ⟨hw, hwc, hlo⟩)
            · exact Or.inl ((K.hopH _).2 hh)
            · have hw0 : waitP (s.cpu j).pc := by unfold waitP; omega
              have hw1 := K.wt.2 hw0
              have hhp1 := (K.hp hw0).2 (by unfold hopP; omega)
              obtain ⟨e1, e2⟩ := K.tk hw0
              exact Or.inr ⟨by unfold waitP at hw1; unfold hopP at hhp1; omega,
                by rw [e1]; exact hwc, by rw [K.lo, e2]; exact hlo⟩
        · constructor
          · rintro (hh | ⟨hw, hwc, hlo⟩)
            · exact Or.inl ((D.hopH _).1 hh)
            · exfalso
              have hlt : s.g "lk_owner" b < s.g "lk_next" b := by
                rcases hs with hH | ⟨hw0, _, _⟩
                · exact hI.chains.held j b hH
                · exact absurd hw0 D.w0
              rw [D.lo, D.tk] at hlo
              rw [D.ch] at hwc; subst hwc; omega
          · rintro (hh | ⟨hw, _, _⟩)
            · exact Or.inl ((D.hopH _).2 hh)
            · exact absurd (by unfold waitP; omega) D.w0
        · constructor
          · rintro (hh | ⟨hw, _, _⟩)
            · rcases (E.hopH _).1 hh with h1 | ⟨hhp, e⟩
              · exact Or.inl h1
              · have hw0 := E.w0; unfold waitP at hw0; unfold hopP at hhp
                exact Or.inr ⟨by omega, e.symm, by rw [e]; exact E.sv⟩
            · exact absurd (by unfold waitP; omega) E.w1
          · rintro (hh | ⟨hw, hwc, _⟩)
            · exact Or.inl ((E.hopH _).2 (Or.inl hh))
            · exact Or.inl ((E.hopH _).2 (Or.inr ⟨by unfold hopP; omega, hwc.symm⟩))
        · constructor
          · rintro (hh | ⟨hw, _, _⟩)
            · exact Or.inl ((S.hopH _).1 hh).1
            · exact absurd (by unfold waitP; omega) S.w1
          · rintro (hh | ⟨hw, _, _⟩)
            · by_cases eb : b = b0
              · subst eb
                exfalso
                rcases hs' with hH' | ⟨hw', _, _⟩
                · exact ((S.holds _).1 hH').2 rfl
                · exact S.w1 hw'
              · exact Or.inl ((S.hopH _).2 ⟨hh, eb⟩)
            · exact absurd (by unfold waitP; omega) S.w0
      · rw [step_other k j v hjk]
        constructor
        · rintro (hh | ⟨hw, hwc, hlo⟩)
          · exact Or.inl hh
          · rcases owner_other hn hr k v j hjk (by unfold waitP; omega) with e | hu
            · rw [hwc] at e; exact Or.inr ⟨hw, hwc, by rw [← e]; exact hlo⟩
            · exfalso
              rcases hs with hH | ⟨_, hwc', hlo'⟩
              · have hlt := lock_order hr j b (Or.inr (Or.inr (Or.inr (Or.inr (by unfold waitP; omega))))) hH
                omega
              · unfold unserved at hu; rw [hwc'] at hu; exact hu.2 hlo'
        · rintro (hh | ⟨hw, hwc, hlo⟩)
          · exact Or.inl hh
          · rcases owner_other hn hr k v j hjk (by unfold waitP; omega) with e | hu
            · rw [hwc] at e; exact Or.inr ⟨hw, hwc, by rw [e]; exact hlo⟩
            · exact absurd hlo (by rw [← hwc]; exact hu.2)
    unfold TMeas at hm ⊢
    by_cases hh : hopServ s.g (s.cpu j) b
    · have hh' := hflip.2 hh
      simp only [hh, hh', ↓reduceIte] at hm ⊢
      have hnu : ¬ unserved s.g (s.cpu j) := hopServ_not_unserved hh
      by_cases hjk : j = k
      · subst hjk
        have hdrop : hopOwn (step prog s j v).g ((step prog s j v).cpu j) < hopOwn s.g (s.cpu j) := by
          rcases step_facts hn hr j v with K | ⟨b0, D⟩ | E | ⟨b0, S⟩
          · exact K.hopRk (hopServ_busy hh) hnu
          · rcases hh with h1 | ⟨hw, _, _⟩
            · have hh1 := (D.hopH _).2 h1; have hw1 := D.w1
              rcases hh1 with ⟨ha, _⟩ | ⟨ha, _, _⟩
              · unfold hopNewP at ha; unfold waitP at hw1; omega
              · unfold hopOldP at ha; unfold waitP at hw1; omega
            · exact absurd (by unfold waitP; omega) D.w0
          · rcases hh with h1 | ⟨hw, _, _⟩
            · have hw0 := E.w0
              rcases h1 with ⟨ha, _⟩ | ⟨ha, _, _⟩
              · unfold hopNewP at ha; unfold waitP at hw0; omega
              · unfold hopOldP at ha; unfold waitP at hw0; omega
            · exact E.hopRk (by unfold hopP; omega)
          · exfalso
            rcases hh with h1 | ⟨hw, _, _⟩
            · by_cases eb : b = b0
              · subst eb; rcases hs' with hH' | ⟨hw', _, _⟩
                · exact ((S.holds _).1 hH').2 rfl
                · exact S.w1 hw'
              · exact S.noOtherHop b eb h1
            · exact S.w0 (by unfold waitP; omega)
        exact ⟨_, Nat.le_refl _, by omega, fun _ => by omega⟩
      · rw [step_other k j v hjk]
        have hle := hopOwn_other hn hr k j v hjk
        refine ⟨_, Nat.le_refl _, by omega, fun ha => ?_⟩
        exfalso
        show False
        have hlaw : LAw j s k := ha
        unfold LAw DEPTH at hlaw
        simp only [aw, hnu, ↓reduceIte] at hlaw
        exact hjk hlaw.symm
    · have hh' : ¬ hopServ (step prog s k v).g ((step prog s k v).cpu j) b := fun h => hh (hflip.1 h)
      simp only [hh, hh', ↓reduceIte] at hm ⊢
      obtain ⟨h1, h2⟩ := rank_step hn hr k v DEPTH j hs.busy
      exact ⟨_, Nat.le_refl _, Nat.le_trans h1 hm, fun ha => Nat.lt_of_lt_of_le (h2 ha) hm⟩

/-- **The walk's section is bounded.** -/
theorem tenure_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => serving s.g (s.cpu j) b) (LAw j) s σ c) :
    c ≤ LEND_SECTION_MAX n b := by
  by_cases hP : serving s.g (s.cpu j) b
  · refine (ranked_tenure hn j b).bound hr ?_ ha
    unfold TMeas
    by_cases hh : hopServ s.g (s.cpu j) b
    · simp only [hh, ↓reduceIte]
      exact Nat.le_trans (hopOwn_le (inv_reach hr) (ple_reach hr) j (hopServ_busy hh)) (ten_ge n b)
    · simp only [hh, ↓reduceIte]
      have ho : ownServ s.g (s.cpu j) b := (serving_iff.1 hP).resolve_right hh
      exact rank_le hn hr DEPTH j b ho
  · have := ha.zero_of_done hP; omega

/-! ### The wait for a chain (`wait_bounded`) -/

noncomputable def WMeas (j : Fin n) (s : Sys n) (r : Nat) : Prop :=
  cpuSum s.cpu (cost n s.g (rank NCLASS s) (wch (s.cpu j)) ((s.cpu j).l "tk")) ≤ r

theorem aw_depth (s : Sys n) (j m : Fin n) (hu : unserved s.g (s.cpu j)) :
    aw DEPTH s j m ↔ ∃ k, serving s.g (s.cpu k) (wch (s.cpu j)) ∧ aw NCLASS s k m := by
  show aw (NCLASS + 1) s j m ↔ _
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
    have hpos : 0 < cost n s.g (rank NCLASS s) (wch (s.cpu j)) ((s.cpu j).l "tk") (s.cpu k) := by
      unfold cost
      by_cases hH : Holds (s.cpu k) (wch (s.cpu j))
      · simp only [hH, ↓reduceIte]
        split
        · rename_i hhh; exact hopOwn_pos (holdsHop_busy hhh)
        · exact rank_pos _ _ hH.busy
      · rcases hk with hh | ⟨hw, hb', he⟩
        · exact absurd hh hH
        · have hA : waitP (s.cpu k).pc ∧ wch (s.cpu k) = wch (s.cpu j) ∧
              (s.cpu k).l "tk" < (s.cpu j).l "tk" := ⟨hw, hb', by omega⟩
          simp only [hH, hA, and_self, he, ↓reduceIte]
          split
          · rename_i hhp
            exact hopOwn_pos (by unfold waitP at hw; unfold hopP at hhp; unfold hopBusyP; omega)
          · exact rank_pos _ _ (waitP_busy hw)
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
    have hc := cost_step hn hr k v NCLASS (rank_step hn hr k v NCLASS) j hu
    have h1 := cpuSum_mono (cpu := s.cpu) (cpu' := (step prog s k v).cpu) (fun i => (hc i).1)
    unfold WMeas at hm ⊢
    rw [e.1, e.2]
    refine ⟨_, Nat.le_refl _, Nat.le_trans h1 hm, fun ha => ?_⟩
    obtain ⟨k0, hk0, hak⟩ := (aw_depth s j k hu).1 ha
    have h2 := cpuSum_lt (cpu := s.cpu) (cpu' := (step prog s k v).cpu) (fun i => (hc i).1) k0
      ((hc k0).2 hk0 hak)
    omega

/-- **A waiter for a chain lock is served within `LEND_WAIT n b`.** -/
theorem wait_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => unserved s.g (s.cpu j) ∧ wch (s.cpu j) = b) (LAw j) s σ c) :
    c ≤ LEND_WAIT n b := by
  by_cases hP : unserved s.g (s.cpu j) ∧ wch (s.cpu j) = b
  · refine (ranked_wait hn j b).bound hr ?_ ha
    unfold WMeas LEND_WAIT
    rw [hP.2]
    exact cpuSum_le_mul (fun k => cost_le (inv_reach hr) (ple_reach hr) (fun hk => rank_le hn hr NCLASS k b hk))
  · have := ha.zero_of_done hP; omega

/-! ### The release: `pop_bounded` and `wake_bounded` -/

/-- The own steps, at most, of a release under its chain that holds
the gate: 205 at its ticket served (the first family's 198 and the
retake's 7) and the pop's two scans. -/
def LEND_POP : Nat := 205 + 2 * LEND_SCAN

theorem tHop_zero (n : Nat) (s : Sys n) (c : Cpu) : tHop n 0 s c = 0 := by simp [tHop]
theorem tBest_zero (q : Nat) : tBest 0 q = 0 := by simp [tBest]
theorem tSpin_zero (g : Store) (c : Cpu) : tSpin 0 g c = 0 := by simp [tSpin]
theorem tPre_zero (n : Nat) (g : Store) (c : Cpu) : tPre n 0 g c = 0 := by simp [tPre]
theorem tPre_one (n : Nat) (g : Store) (c : Cpu) :
    tPre n 1 g c = LEND_WAIT n (g "cls" (c.l "l") + 1) := by simp [tPre]

/-- From the walk's exit and on the pop's side a release's rank has no
hop term. NOT before: from its clear of the owner word to the end of
its walk (272 to 459) it has a walker's. -/
theorem own_rel {s : Sys n} {c : Cpu} (hp : 460 ≤ c.pc ∧ c.pc ≤ 555) :
    own n s c = st c.pc + tBest (kC c.pc) (c.l "q") + tScan (kD c.pc) (c.l "p") (c.l "q") +
      tSpin (kS c.pc) s.g c + tPre n (kP c.pc) s.g c := by
  have hb : busyP c.pc := Or.inr (Or.inr (by omega))
  have e1 : kA c.pc = 0 := by unfold kA; (repeat' split) <;> omega
  have e2 : kB c.pc = 0 := by unfold kB; (repeat' split) <;> omega
  have e3 : kH c.pc = 0 := by unfold kH; (repeat' split) <;> omega
  have e4 : t192 c = 0 := by
    unfold t192; simp [show c.pc ≠ 192 by omega, show c.pc ≠ 411 by omega]
  rw [own_busy hb]
  unfold dyn
  rw [e1, e2, e3, e4, tScan_zero, tScan_zero, tHop_zero]
  omega

theorem rank_served {c : Cpu} (hu : ¬ unserved s.g c) : rank DEPTH s c = own n s c := by
  show rank (NCLASS + 1) s c = _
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

theorem own_pop_le (hP : PLe s) (j : Fin n) (hp : 460 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) :
    own n s (s.cpu j) ≤ LEND_POP := by
  have hst := st_rel (s.cpu j).pc (by omega) (by omega)
  have hC := tBest_le (kC (s.cpu j).pc) ((s.cpu j).l "q")
  have hD := scanD_le hP j
  have e1 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
  have e2 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
  rw [own_rel hp, e1, e2, tSpin_zero, tPre_zero]
  unfold LEND_POP
  omega

/-- **A release on the pop's side finishes within `LEND_POP` steps,
all its own.** The pop's side is 461 to 555, which a release enters
only with the gate in hand (it never freed it, or it won the
retake), so "holds the gate" is by pc alone. NOT OF A RELEASE THAT
LOST ITS RETAKE: that one walks (313 to 460) and waits for the chain
of each lock it hops to; its bound is `tenure_bounded`'s, of every
holder of a chain. -/
theorem pop_bounded (hn : n ≤ MAX_CPUS) (j : Fin n)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => 461 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) (LAw j) s σ c) :
    c ≤ LEND_POP := by
  by_cases hP : 461 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555
  · refine (ranked hn j _ (fun _ h => Or.inr (Or.inr (by omega)))).bound hr ?_ ha
    have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    unfold LMeas
    rw [rank_served hu]
    exact own_pop_le (ple_reach hr) j (by omega)
  · have := ha.zero_of_done hP; omega

/-- On the pop's side a release awaits only itself. NOT OF A RELEASE
THAT LOST ITS RETAKE: in its walk it awaits whoever holds the chain
it waits for (`tenure_bounded`, `wait_bounded`). -/
theorem pop_awaits (j m : Fin n) (hp : 461 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) :
    LAw j s m ↔ m = j := by
  have hu : ¬ unserved s.g (s.cpu j) := fun u => by
    have := u.1; unfold waitP at this; omega
  show aw (NCLASS + 1) s j m ↔ _
  simp only [aw, hu, ↓reduceIte]

/-! ### A release from its clear of the owner word -/

/-- Before its walk a release's rank has the hop term a blocker's has
before its own: it may yet lose the retake and walk. -/
theorem own_pre {s : Sys n} {c : Cpu} (hp : 272 ≤ c.pc ∧ c.pc ≤ 319) :
    own n s c = st c.pc +
      (hopG n (s.g "cls" (c.l "l") + 1) + failB n (s.g "cls" (c.l "l") + 1)) +
      tSpin (kS c.pc) s.g c + tPre n (kP c.pc) s.g c := by
  have hb : busyP c.pc := Or.inr (Or.inr (by omega))
  have e1 : kA c.pc = 0 := by unfold kA; (repeat' split) <;> omega
  have e2 : kB c.pc = 0 := by unfold kB; (repeat' split) <;> omega
  have e3 : kH c.pc = 1 := by unfold kH; (repeat' split) <;> omega
  have e4 : t192 c = 0 := by
    unfold t192; simp [show c.pc ≠ 192 by omega, show c.pc ≠ 411 by omega]
  have e5 : kC c.pc = 0 := by unfold kC; (repeat' split) <;> omega
  have e6 : kD c.pc = 0 := by unfold kD; (repeat' split) <;> omega
  rw [own_busy hb]
  unfold dyn
  rw [e1, e2, e3, e4, e5, e6, tScan_zero, tScan_zero, tBest_zero]
  simp only [tHop, ↓reduceIte]
  omega

/-- The hop term of a CPU that has not started its walk fits in a
tenure of its chain, less its own steps. -/
theorem hop_pre_le (n b : Nat) :
    hopG n b + failB n b + LEND_OWN ≤ 4 * LEND_HOP + LEND_SECTION_MAX n b := by
  have h1 := hopG_failB_le n b b (Nat.le_refl _)
  have h2 := own_failW_le n b
  unfold fut at h1
  omega

/-- **A release's rank, from its clear of the owner word to its chain
let go**, whether it keeps the gate, retakes it or loses the retake:
its wait for its lock's chain and a tenure of it. -/
theorem rank_rel_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (j : Fin n) (hp : 272 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) :
    rank DEPTH s (s.cpu j) ≤ LEND_WAIT n (s.g "cls" ((s.cpu j).l "l") + 1) +
      LEND_SECTION_MAX n (s.g "cls" ((s.cpu j).l "l") + 1) := by
  have hI := inv_reach hr
  have hP := ple_reach hr
  have hpre := hop_pre_le n (s.g "cls" ((s.cpu j).l "l") + 1)
  by_cases r1 : (s.cpu j).pc ≤ 289
  · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
      have := u.1; unfold waitP at this; omega
    have hst := st_le (s.cpu j).pc (by omega)
    have e3 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
    have e4 : kP (s.cpu j).pc = 1 := by unfold kP; (repeat' split) <;> omega
    rw [rank_served hu, own_pre (by omega), e3, e4, tSpin_zero, tPre_one]
    unfold LEND_OWN LEND_HOP at hpre
    omega
  by_cases r2 : (s.cpu j).pc ≤ 294
  · have hw : waitP (s.cpu j).pc := by unfold waitP; omega
    have hwc : wch (s.cpu j) = s.g "cls" ((s.cpu j).l "l") + 1 := by
      rw [wch_own (by unfold hopP; omega), (hI.cpu j).chB (Or.inr (by omega))]
      exact (hI.cpu j).ocK (by omega)
    have hst := st_le (s.cpu j).pc (by omega)
    have e4 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
    have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
    have hsum : (if unserved s.g (s.cpu j) then cpuSum s.cpu (cost n s.g (rank NCLASS s)
        (wch (s.cpu j)) ((s.cpu j).l "tk")) else 0) ≤
        LEND_WAIT n (s.g "cls" ((s.cpu j).l "l") + 1) := by
      split
      · rw [hwc]
        exact cpuSum_le_mul (fun k => cost_le hI hP (fun hk => rank_le hn hr NCLASS k _ hk))
      · exact Nat.zero_le _
    show rank (NCLASS + 1) s (s.cpu j) ≤ _
    rw [rank_succ, own_pre (by omega), e4, tPre_zero]
    unfold LEND_OWN LEND_HOP at hpre
    omega
  · have hoc := (hI.cpu j).ocK (by omega)
    have := rank_le hn hr DEPTH j _ (Or.inl ⟨Or.inr (by unfold relP; omega), hoc⟩)
    omega

/-- **A release from its clear of the owner word to its chain let
go, whether or not it loses its retake**: those it awaits take at
most `LEND_WAIT n (cls[b] + 1) + LEND_SECTION_MAX n (cls[b] + 1)`
steps. This is the bound of A RELEASE THAT LOSES ITS RETAKE, which
walks and may wait for the chain of each lock it hops to. It makes
NO WAKE: the wake is made by the thread it lost the gate to, at that
thread's own release, which `wake_bounded` bounds if it keeps or
retakes the gate and this theorem if it loses in its turn.
HOW THE TWO FIT: both start at the same clear of the owner word.
Up to the fork (the retake's test, 312) `wake_bounded` holds of
every release, with the smaller bound; past it, a release on the
pop's side stays under `wake_bounded` to its wake, and one that
lost has only this. -/
theorem release_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => (272 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) ∧
      (s.cpu j).l "l" = b) (LAw j) s σ c) :
    c ≤ LEND_WAIT n (s.g "cls" b + 1) + LEND_SECTION_MAX n (s.g "cls" b + 1) := by
  by_cases hP : (272 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 555) ∧ (s.cpu j).l "l" = b
  · refine (ranked hn j _ (fun _ h => Or.inr (Or.inr (by omega)))).bound hr ?_ ha
    unfold LMeas
    rw [← hP.2]
    exact rank_rel_le hn hr j hP.1
  · have := ha.zero_of_done hP; omega

/-! ### A release that keeps or retakes the gate -/

/-- The walk's term in the rank of a release that has not reached the
pop's side: a constant of its lock while it stands before the
retake's test. -/
noncomputable def preHop (n : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if c.pc ≤ 319 then hopG n (s.g "cls" (c.l "l") + 1) + failB n (s.g "cls" (c.l "l") + 1) else 0

/-- A release of `b` from its clear of the owner word that has not
lost: before the test that parts the losing release from the pop
(272 to 312), or on the pop's side to its wake (461 to 547). A
release that loses its retake leaves this at 313. -/
def keepP (j : Fin n) (b : Nat) (s : Sys n) : Prop :=
  ((272 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 312) ∨ (461 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 547)) ∧
    (s.cpu j).l "l" = b

/-- The rank less the walk it may yet make. -/
def KMeas (j : Fin n) (s : Sys n) (r : Nat) : Prop :=
  rank DEPTH s (s.cpu j) ≤ r + preHop n s (s.cpu j)

/-- The only step from before the test to the pop's side is 312's,
to 461, and none leads back. -/
def crossOK (p : Nat) (ins : Instr) : Bool :=
  (!(rg 272 312 p || rg 461 547 p) || execOK ins) &&
  (ins.nextPcs p).all fun q =>
    (!(rg 272 312 p && rg 461 547 q) || (p == 312 && q == 461)) &&
    !(rg 461 547 p && rg 272 312 q)

theorem tblCross : allPcs progL.1 598 (fun _ => false) crossOK = true := by
  decide +kernel

theorem st_at_312 : st 312 = 190 := by decide +kernel
theorem st_at_461 : st 461 = 189 := by decide +kernel
theorem st_wait_rel : ∀ p, p < 598 → 290 ≤ p → st p ≤ 205 := by decide +kernel

theorem keep_pos (j : Fin n) (b : Nat) {m : Nat} (hp : keepP j b s) (hm : KMeas j s m) :
    0 < m := by
  unfold KMeas at hm
  have hge := rank_ge_own DEPTH s (s.cpu j)
  unfold keepP at hp
  by_cases h : (s.cpu j).pc ≤ 319
  · have hst := st_pos (s.cpu j).pc (by omega) (busyB_iff.2 (Or.inr (Or.inr (by omega))))
    rw [own_pre (by omega)] at hge
    simp only [preHop, h, ↓reduceIte] at hm
    omega
  · have := rank_pos DEPTH s (c := s.cpu j) (Or.inr (Or.inr (by omega)))
    simp only [preHop, h, ↓reduceIte] at hm; omega

theorem ranked_keep (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat) :
    Ranked prog (init n) (keepP j b) (LAw j) (KMeas j) where
  pos := fun _ hp hm => keep_pos j b hp hm
  step := by
    intro s m k v hr hp hm hp'
    have hI := inv_reach hr
    have hpos := keep_pos j b hp hm
    have hpc := hp.1
    have hpc' := hp'.1
    have hb : busyP (s.cpu j).pc := Or.inr (Or.inr (by omega))
    obtain ⟨h1, h2⟩ := rank_step hn hr k v DEPTH j hb
    unfold KMeas at hm ⊢
    by_cases hk : preHop n (step prog s k v) ((step prog s k v).cpu j) = preHop n s (s.cpu j)
    · rw [hk]
      by_cases haw : LAw j s k
      · have := h2 haw
        exact ⟨m - 1, by omega, by omega, fun _ => by omega⟩
      · exact ⟨m, Nat.le_trans h1 hm, Nat.le_refl _, fun a => absurd a haw⟩
    · -- the walk's term went: the step is 312's, to the pop's side
      have hkj : k = j := Classical.byContradiction fun hne => hk (by
        rw [step_other k j v (fun e => hne e.symm)]
        unfold preHop
        rw [busy_keeps_cls hI k j v hb])
      subst hkj
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblCross (p := (s.cpu k).pc) (by omega) rfl
      rw [← progL.2] at hi
      simp only [crossOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        rg, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff] at ho
      obtain ⟨hek, hq⟩ := ho
      have hek' : execOK ins = true := by
        rcases hek with hek | hek
        · omega
        · exact hek
      have hstep := step_execOK (s := s) (k := k) (v := v) hi hek'
      have hmem := Wait.exec_pc_mem s.g (s.cpu k) v ins
      have hq' := hq _ hmem
      have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
        rw [hstep]; simp only [upd_same]
      rw [← hcpu] at hq'
      have hcross : (s.cpu k).pc = 312 ∧ ((step prog s k v).cpu k).pc = 461 := by
        by_cases e1 : (s.cpu k).pc ≤ 312
        · by_cases e2 : ((step prog s k v).cpu k).pc ≤ 312
          · exfalso; apply hk
            unfold preHop
            simp only [show ((step prog s k v).cpu k).pc ≤ 319 by omega,
              show (s.cpu k).pc ≤ 319 by omega, ↓reduceIte]
            rw [hp'.2, ← hp.2, busy_keeps_cls hI k k v hb]
          · omega
        · by_cases e2 : ((step prog s k v).cpu k).pc ≤ 312
          · omega
          · exfalso; apply hk
            unfold preHop
            simp only [show ¬ ((step prog s k v).cpu k).pc ≤ 319 by omega,
              show ¬ (s.cpu k).pc ≤ 319 by omega, ↓reduceIte]
      have hnu' : ¬ unserved (step prog s k v).g ((step prog s k v).cpu k) := fun u => by
        have := u.1; unfold waitP at this; omega
      have hown' : own n (step prog s k v) ((step prog s k v).cpu k) = 189 := by
        rw [own_rel (by omega)]
        simp [hcross.2, st_at_461, kC, kD, kS, kP, tBest, tScan, tSpin, tPre]
      have hge := rank_ge_own DEPTH s (s.cpu k)
      rw [own_pre (by omega)] at hge
      simp only [hcross.1, st_at_312, kS, kP, tSpin, tPre] at hge
      simp only [preHop, show (s.cpu k).pc ≤ 319 by omega, ↓reduceIte] at hm
      refine ⟨m - 1, ?_, by omega, fun _ => by omega⟩
      rw [rank_served hnu', hown']
      simp only [preHop, show ¬ ((step prog s k v).cpu k).pc ≤ 319 by omega, ↓reduceIte]
      simp at hge
      omega

/-- **A release, from its clear of the owner word TO ITS WAKE OR TO
ITS LOSS OF THE RETAKE, whichever comes, is awaited at most
`LEND_WAIT n (cls[b] + 1) + LEND_POP` steps**: the first family's
bound in form. It is true of EVERY release up to that fork (`keepP`
holds of each until it wakes or stands at 313), so nobody has to
know in advance which keeps the gate. For a release that keeps or
retakes it this is its whole bound to its wake. NOT, PAST THE FORK,
OF A RELEASE THAT LOST ITS RETAKE: from 313 it walks and makes no
wake, and `release_bounded` bounds it, from the same clear of the
owner word to its chain let go. -/
theorem wake_bounded (hn : n ≤ MAX_CPUS) (j : Fin n) (b : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (keepP j b) (LAw j) s σ c) :
    c ≤ LEND_WAIT n (s.g "cls" b + 1) + LEND_POP := by
  by_cases hP : keepP j b s
  · refine (ranked_keep hn j b).bound hr ?_ ha
    have hI := inv_reach hr
    have hPl := ple_reach hr
    have hpc := hP.1
    unfold KMeas
    rw [← hP.2]
    by_cases r1 : (s.cpu j).pc ≤ 289
    · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
        have := u.1; unfold waitP at this; omega
      have hst := st_le (s.cpu j).pc (by omega)
      have e3 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
      have e4 : kP (s.cpu j).pc = 1 := by unfold kP; (repeat' split) <;> omega
      rw [rank_served hu, own_pre (by omega), e3, e4, tSpin_zero, tPre_one]
      simp only [preHop, show (s.cpu j).pc ≤ 319 by omega, ↓reduceIte]
      unfold LEND_POP LEND_SCAN LVL
      have hNP : NPRIO = 4 := rfl
      omega
    by_cases r2 : (s.cpu j).pc ≤ 294
    · have hw : waitP (s.cpu j).pc := by unfold waitP; omega
      have hwc : wch (s.cpu j) = s.g "cls" ((s.cpu j).l "l") + 1 := by
        rw [wch_own (by unfold hopP; omega), (hI.cpu j).chB (Or.inr (by omega))]
        exact (hI.cpu j).ocK (by omega)
      have hst' := st_wait_rel (s.cpu j).pc (by omega) (by omega)
      have e4 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
      have hS := tSpin_le (kS (s.cpu j).pc) s.g (s.cpu j)
      have hsum : (if unserved s.g (s.cpu j) then cpuSum s.cpu (cost n s.g (rank NCLASS s)
          (wch (s.cpu j)) ((s.cpu j).l "tk")) else 0) ≤
          LEND_WAIT n (s.g "cls" ((s.cpu j).l "l") + 1) := by
        split
        · rw [hwc]
          exact cpuSum_le_mul (fun k => cost_le hI hPl (fun hk => rank_le hn hr NCLASS k _ hk))
        · exact Nat.zero_le _
      show rank (NCLASS + 1) s (s.cpu j) ≤ _
      rw [rank_succ, own_pre (by omega), e4, tPre_zero]
      simp only [preHop, show (s.cpu j).pc ≤ 319 by omega, ↓reduceIte]
      unfold LEND_POP LEND_SCAN LVL
      have hNP : NPRIO = 4 := rfl
      omega
    by_cases r3 : (s.cpu j).pc ≤ 312
    · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
        have := u.1; unfold waitP at this; omega
      have hst := st_rel (s.cpu j).pc (by omega) (by omega)
      have e3 : kS (s.cpu j).pc = 0 := by unfold kS; (repeat' split) <;> omega
      have e4 : kP (s.cpu j).pc = 0 := by unfold kP; (repeat' split) <;> omega
      rw [rank_served hu, own_pre (by omega), e3, e4, tSpin_zero, tPre_zero]
      simp only [preHop, show (s.cpu j).pc ≤ 319 by omega, ↓reduceIte]
      unfold LEND_POP
      omega
    · have hu : ¬ unserved s.g (s.cpu j) := fun u => by
        have := u.1; unfold waitP at this; omega
      rw [rank_served hu]
      have := own_pop_le (n := n) hPl j (by omega)
      simp only [preHop, show ¬ (s.cpu j).pc ≤ 319 by omega, ↓reduceIte]
      omega
  · have := ha.zero_of_done hP; omega

/-! ### The move (`move_bounded`) -/

def LEND_MOVE : Nat := 24

def mvOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => !rg 215 238 q || decide (p < q)

set_option maxRecDepth 100000 in
theorem tblMv : allPcs progL.1 598 (fun p => !rg 215 238 p) mvOK = true := by
  decide +kernel

theorem ranked_move (j : Fin n) :
    Ranked prog (init n) (fun s => 215 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 238)
      (fun _ m => m = j) (fun s r => 239 - (s.cpu j).pc ≤ r) where
  pos := by intro s m _ hp hm; omega
  step := by
    intro s m k v _ hp hm hp'
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblMv (p := (s.cpu k).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [mvOK, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨hek, hq⟩ := ho
      rw [step_execOK hi hek] at hp' ⊢
      simp only [upd_same] at hp' ⊢
      have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      simp only [rg, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h1
      exact ⟨_, Nat.le_refl _, by omega, fun _ => by omega⟩
    · rw [step_other k j v (fun e => hkj e.symm)]
      exact ⟨_, hm, Nat.le_refl _, fun e => absurd e hkj⟩

/-- **The move (`215..238`) is at most `LEND_MOVE = 24` steps of the mover.** -/
theorem move_bounded (j : Fin n) {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => 215 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 238)
      (fun _ m => m = j) s σ c) : c ≤ LEND_MOVE := by
  by_cases hP : 215 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 238
  · have := (ranked_move j).bound hr (m := 239 - (s.cpu j).pc) (Nat.le_refl _) ha
    unfold LEND_MOVE; omega
  · have := ha.zero_of_done hP; omega

def mvOK2 (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => !rg 434 457 q || decide (p < q)

set_option maxRecDepth 100000 in
theorem tblMv2 : allPcs progL.1 598 (fun p => !rg 434 457 p) mvOK2 = true := by
  decide +kernel

theorem ranked_move2 (j : Fin n) :
    Ranked prog (init n) (fun s => 434 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 457)
      (fun _ m => m = j) (fun s r => 458 - (s.cpu j).pc ≤ r) where
  pos := by intro s m _ hp hm; omega
  step := by
    intro s m k v _ hp hm hp'
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblMv2 (p := (s.cpu k).pc) (by omega)
        (by simp [rg]; omega)
      rw [← progL.2] at hi
      simp only [mvOK2, Bool.and_eq_true, List.all_eq_true] at ho
      obtain ⟨hek, hq⟩ := ho
      rw [step_execOK hi hek] at hp' ⊢
      simp only [upd_same] at hp' ⊢
      have h1 := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      simp only [rg, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h1
      exact ⟨_, Nat.le_refl _, by omega, fun _ => by omega⟩
    · rw [step_other k j v (fun e => hkj e.symm)]
      exact ⟨_, hm, Nat.le_refl _, fun e => absurd e hkj⟩

/-- **The move (`215..238`) is at most `LEND_MOVE = 24` steps of the mover.** -/
theorem move_bounded2 (j : Fin n) {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s)
    (ha : Awaited prog (fun s => 434 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 457)
      (fun _ m => m = j) s σ c) : c ≤ LEND_MOVE := by
  by_cases hP : 434 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 457
  · have := (ranked_move2 j).bound hr (m := 458 - (s.cpu j).pc) (Nat.le_refl _) ha
    unfold LEND_MOVE; omega
  · have := ha.zero_of_done hP; omega

/-! ### The sleeper at the best level (`woken_within_best`) -/

theorem no_arrival_best (l : Nat) (s : Sys n) (k : Fin n) : ¬ linksAt l 0 s k := fun h => by
  have := h.2; omega

theorem awaited_no_arrival {P : Sys n → Prop} {Aw0 : Sys n → Fin n → Prop} (l : Nat)
    {σ : Trace n} {r : Nat} (h : Awaited prog P Aw0 s σ r) :
    Awaited prog P (linksAt l 0) s σ 0 := by
  induction h with
  | nil s => exact Awaited.nil s
  | hit hP _ _ ih => exact Awaited.miss hP (no_arrival_best l _ _) ih
  | miss hP _ _ ih => exact Awaited.miss hP (no_arrival_best l _ _) ih

open Concurrency.Turnstile2 (Placed better) in
theorem woken_within_best (hn : n ≤ MAX_CPUS) (l τ : Nat)
    {σ : Trace n} {p r c : Nat} (hr : Reach prog (init n) s) (hq : Placed s l 0 τ p)
    (hx : Awaited prog (OnLevel l 0 τ) (releases l) s σ r)
    (hc : Awaited prog (OnLevel l 0 τ) (popsOf l) s σ c) : r ≤ p + 1 + n := by
  have h := woken_within hn l 0 τ hr hq hx hc (awaited_no_arrival l hx)
  have e : better s l 0 = 0 := by simp [better]
  omega

/-- info: 'Concurrency.GateLock2.rank_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rank_step
/-- info: 'Concurrency.GateLock2.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded
/-- info: 'Concurrency.GateLock2.wait_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_bounded
/-- info: 'Concurrency.GateLock2.pop_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_bounded
/-- info: 'Concurrency.GateLock2.release_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms release_bounded
/-- info: 'Concurrency.GateLock2.wake_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_bounded
/-- info: 'Concurrency.GateLock2.move_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_bounded
/-- info: 'Concurrency.GateLock2.awaited_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awaited_exists
/-- info: 'Concurrency.GateLock2.woken_within_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woken_within_best

end Concurrency.GateLock2
