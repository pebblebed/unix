-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_busy
import concurrency.gatelock2_count
import concurrency.gatelock2_level
import model.Progress

/-!
# concurrency/gatelock2_whole.lean

The priority-lending cover with no chain lock held, of
`concurrency/gatelock2.lean`'s listing (PEB-1144).
concurrency/gatelock_whole.lean at the twin listing's pcs; the
statements are its own, word for word, and nothing in them names a
pc of either walk:

* `cover_lent`: with no chain lock held on `b`'s chain (`cls[b] + 1`) and
  no releaser of `b` clearing, a thread enrolled on `b` means `b`'s record
  lends (`inh[b] ≠ 0`), and `Lend.best s.g (inh[b]) base ≤ tepri[b]`.
* `cover_of_level`: the same against any level covered by `tepri[b]`.
* `cover_whole` (`Q:`): with no chain lock held on `b`'s chain and no
  releaser of `b` clearing, if CPU `k`'s thread is asleep on `b`, then
  `inh[b] ≠ 0` and `Lend.best s.g (inh[b]) base ≤ tpri[k+1]`.
* `cover_gate`: furthermore, if no thread is in transit for `b` (`tranWin`),
  then `b`'s gate names a thread (`gate[b] ≠ 0`), `inh[b] = gate[b]`, and
  `Lend.best s.g (gate[b]) base ≤ tpri[k+1]`: the lock lends to the
  thread at its gate.
* `cover_owner`: and if no release of `b` stands between its clear of the
  owner word and its free of the gate (272 to 275), the thread at the gate
  owns `b`: `owner[b] ≠ 0`, `inh[b] = owner[b]`, and
  `Lend.best s.g (owner[b]) base ≤ tpri[k+1]`.
* `cover_owner_nonvacuous`: concrete 2-CPU reachable witness satisfying every
  hypothesis of `cover_owner` (and `cover_whole`).

No sorry, no custom axioms.
-/

set_option warningAsError true

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-- **A quiet lock with a sleeper lends, to a thread whose effective
priority covers what it lends.** -/
theorem cover_lent (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (τ : Nat) (hon : s.g "on" τ = b) (base : Nat) :
    s.g "inh" b ≠ 0 ∧ Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tepri" b := by
  have hl := quiet_lends hn h b hb hq hc τ hon
  exact ⟨hl, epri_covers hn h b hl base⟩

/-- The same against a thread's level, where `tepri[b]` covers it. -/
theorem cover_of_level (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (τ : Nat) (hon : s.g "on" τ = b) (hlv : s.g "tepri" b ≤ s.g "tpri" τ) (base : Nat) :
    s.g "inh" b ≠ 0 ∧ Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" τ := by
  obtain ⟨h1, h2⟩ := cover_lent hn h b hb hq hc τ hon base
  exact ⟨h1, Nat.le_trans h2 hlv⟩

/-- **The cover with no chain lock held, whole (`Q:`).** With no chain lock
held on `b`'s chain (`cls[b] + 1`) and no releaser of `b` clearing, if a
thread is asleep on `b` then `b`'s record lends, and the effective priority
of the thread lent to (`Lend.best`, from any base) is at least as good as
that sleeper's level. -/
theorem cover_whole (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b) (base : Nat) :
    s.g "inh" b ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" (k.val + 1) := by
  have hl := quiet_lends hn h b hb hq hc _ hon
  obtain ⟨hpc, hlk⟩ := asleep_above hn h k (by rw [hon]; exact hb)
  have h96 : 96 ≤ (s.cpu k).pc := by
    refine Classical.byContradiction fun hlt => hq k ?_
    rw [← hon, hlk]
    exact outHolds (inv_reach h) (by unfold outerP; omega)
  exact cover_of_level hn h b hb hq hc _ hon (level_quiet hn h b hb hq hl k hon h96) base

/-- **A quiet lock with a sleeper and no thread in transit lends to the
thread at its gate.** -/
theorem cover_gate (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (htr : ∀ c : Fin n, ¬ (tranWin s.g (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b) (base : Nat) :
    s.g "inh" b = s.g "gate" b ∧ s.g "gate" b ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "gate" b) base ≤ s.g "tpri" (k.val + 1) := by
  obtain ⟨hinh, hbest⟩ := cover_whole hn h b hb hq hc k hon base
  have hcand := lends_to_cand hn h b hinh
  rcases hcand with ho | ⟨j, -, hl, hwin⟩
  · exact ⟨ho.symm, by rw [ho]; exact hinh, by rw [ho]; exact hbest⟩
  · exfalso
    rcases hwin with hr | ht
    · unfold relWin at hr
      rcases hr with hr | hr | hr
      · exact hc j ⟨Or.inl hr, hl⟩
      · exact hc j ⟨Or.inr (Or.inl hr), hl⟩
      · by_cases h295 : 295 ≤ (s.cpu j).pc
        · exact hq j (by rw [← hl]; exact relHolds (inv_reach h) (by unfold relP; omega))
        · exact hc j ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), hl⟩
    · exact htr j ⟨ht, hl⟩

/-- **A quiet lock with a sleeper, no thread in transit and no release
between its clear of the owner word and its free of the gate, is held and
lends to its owner.** The gate's holder is then the owner
(concurrency/gatelock2_hold.lean's `gate_back`: every other place a holder
stands is one of the three excluded). -/
theorem cover_owner (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (htr : ∀ c : Fin n, ¬ (tranWin s.g (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (hrl : ∀ c : Fin n, ¬ ((272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 275) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b) (base : Nat) :
    s.g "inh" b = s.g "owner" b ∧ s.g "owner" b ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "owner" b) base ≤ s.g "tpri" (k.val + 1) := by
  obtain ⟨h1, h2, h3⟩ := cover_gate hn h b hb hq hc htr k hon base
  have hI := inv_reach h
  have hH := hinv_reach hn h
  have hle := (claim_reach hn h).gateB b
  let j : Fin n := ⟨s.g "gate" b - 1, by omega⟩
  have ej : s.g "gate" b = j.val + 1 := by show _ = s.g "gate" b - 1 + 1; omega
  have hown : s.g "owner" b = s.g "gate" b := by
    rcases hH.back j b ej with a | ⟨a1, a2⟩
    · rw [a, ej]
    · exfalso
      dsimp only [holdP] at a2
      by_cases h1 : (s.cpu j).pc ≤ 53
      · exact htr j ⟨by unfold tranWin; omega, a1⟩
      · by_cases h2 : (s.cpu j).pc ≤ 250
        · have h0 := (hH.cpu j).handOn (by omega) (by rw [a1, hI.ids j]; exact ej)
          exact htr j ⟨Or.inl ⟨by omega, by omega, h0⟩, a1⟩
        · by_cases h3 : (s.cpu j).pc ≤ 254
          · exact htr j ⟨by unfold tranWin; omega, a1⟩
          · by_cases h4 : (s.cpu j).pc ≤ 275
            · exact hrl j ⟨by omega, a1⟩
            · by_cases h5 : (s.cpu j).pc ≤ 294
              · exact hc j ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), a1⟩
              · exact hq j (by rw [← a1]; exact relHolds hI (by unfold relP; omega))
  rw [hown]; exact ⟨h1, h2, h3⟩

/-! ## Non-vacuity witness -/

/-- A 2-CPU trace reaching a quiet state where CPU 1 holds lock 1 off-CPU
(`pc = 568`, `owner[1] = 2`, `inh[1] = 2`) and CPU 0 is asleep on lock 1
(`pc = 247`, `on[1] = 1`, `state[1] = BLOCKED`). -/
def trQuiet : Trace 2 :=
  List.replicate 39 (⟨1, by omega⟩, 0) ++
  [(⟨1, by omega⟩, 2)] ++
  List.replicate 5 (⟨1, by omega⟩, 0) ++
  List.replicate 105 (⟨0, by omega⟩, 0)

def sQuiet : Sys 2 := runTrace prog (init 2) trQuiet

theorem sQuiet_reach : Reach prog (init 2) sQuiet :=
  Reach.runTrace .refl trQuiet

private def c0 : Fin 2 := ⟨0, by decide⟩
private def c1 : Fin 2 := ⟨1, by decide⟩

set_option maxRecDepth 200000 in
theorem quiet_reached :
    (sQuiet.cpu c0).pc = 247 ∧
    (sQuiet.cpu c0).id = 0 ∧
    sQuiet.g "on" 1 = 1 ∧
    (sQuiet.cpu c1).pc = 568 ∧
    sQuiet.g "owner" 1 = 2 := by
  decide +kernel

private theorem cover_owner_2cpu {s : Sys 2} (hr : Reach prog (init 2) s)
    (hp0 : (s.cpu c0).pc = 247) (hid0 : (s.cpu c0).id = 0)
    (hon1 : s.g "on" 1 = 1) (hp1 : (s.cpu c1).pc = 568) (base : Nat) :
    s.g "inh" 1 = s.g "owner" 1 ∧ s.g "owner" 1 ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "owner" 1) base ≤ s.g "tpri" 1 := by
  refine cover_owner (by decide) hr 1 (by omega) ?_ ?_ ?_ ?_ c0 hon1 base
  · intro c hh
    match c with
    | ⟨0, _⟩ => unfold Holds outerP relP hopNewP hopOldP at hh; rw [show (⟨0, _⟩ : Fin 2) = c0 from rfl] at hh; omega
    | ⟨1, _⟩ => unfold Holds outerP relP hopNewP hopOldP at hh; rw [show (⟨1, _⟩ : Fin 2) = c1 from rfl] at hh; omega
  · intro c ⟨hcl, _⟩
    match c with
    | ⟨0, _⟩ => unfold clearing at hcl; rw [show (⟨0, _⟩ : Fin 2) = c0 from rfl] at hcl; omega
    | ⟨1, _⟩ => unfold clearing at hcl; rw [show (⟨1, _⟩ : Fin 2) = c1 from rfl] at hcl; omega
  · intro c ⟨htr, _⟩
    match c with
    | ⟨0, _⟩ =>
      unfold tranWin at htr
      rw [show (⟨0, _⟩ : Fin 2) = c0 from rfl] at htr
      simp only [hp0, hid0, Nat.zero_add, hon1] at htr; omega
    | ⟨1, _⟩ =>
      unfold tranWin at htr
      rw [show (⟨1, _⟩ : Fin 2) = c1 from rfl, hp1] at htr; omega
  · intro c ⟨hr2, _⟩
    match c with
    | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 2) = c0 from rfl] at hr2; omega
    | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 2) = c1 from rfl] at hr2; omega

/-- **Non-vacuity**: `sQuiet` satisfies every hypothesis of `cover_owner` (and
`cover_whole`) for lock `1` and sleeper `CPU 0`, yielding the instantiated
conclusion for any `base`. -/
theorem cover_owner_nonvacuous (base : Nat) :
    sQuiet.g "inh" 1 = sQuiet.g "owner" 1 ∧ sQuiet.g "owner" 1 ≠ 0 ∧
      Concurrency.Lend.best sQuiet.g (sQuiet.g "owner" 1) base ≤ sQuiet.g "tpri" 1 :=
  cover_owner_2cpu (s := sQuiet) sQuiet_reach quiet_reached.1 quiet_reached.2.1
    quiet_reached.2.2.1 quiet_reached.2.2.2.1 base

/-- info: 'Concurrency.GateLock2.cover_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole

/-- info: 'Concurrency.GateLock2.cover_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_gate

/-- info: 'Concurrency.GateLock2.cover_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_owner

/-- info: 'Concurrency.GateLock2.cover_owner_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_owner_nonvacuous

end Concurrency.GateLock2
