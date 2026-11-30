-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_busy
import concurrency.lendlock2_count
import concurrency.lendlock2_level

/-!
# concurrency/lendlock2_whole.lean

The priority-lending cover with no chain lock held, of
`concurrency/lendlock2.lean`'s listing (PEB-1098, stage three):

* `cover_lent`: with no chain lock held on `b`'s chain (`cls[b] + 1`) and
  no releaser of `b` clearing, a thread enrolled on `b` means `b`'s record
  lends (`inh[b] ≠ 0`), and `Lend.best s.g (inh[b]) base ≤ tepri[b]`.
* `cover_of_level`: the same against any level covered by `tepri[b]`.
* `cover_whole` (`Q:`): with no chain lock held on `b`'s chain and no
  releaser of `b` clearing, if CPU `k`'s thread is asleep on `b`, then
  `inh[b] ≠ 0` and `Lend.best s.g (inh[b]) base ≤ tpri[k+1]`.
* `cover_owner`: furthermore, if `b` has an owner `owner[b] = h ≠ 0` and
  no thread is in transit for `b` (`tranWin`), then `inh[b] = h` and
  `Lend.best s.g h base ≤ tpri[k+1]`.

No sorry, no custom axioms.
-/

set_option warningAsError true

namespace Concurrency.LendLock2
open Model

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
  have h87 : 87 ≤ (s.cpu k).pc := by
    refine Classical.byContradiction fun hlt => hq k ?_
    rw [← hon, hlk]
    exact outHolds (inv_reach h) (by unfold outerP; omega)
  exact cover_of_level hn h b hb hq hc _ hon (level_quiet hn h b hb hq hl k hon h87) base

/-- **A quiet held lock with no thread in transit lends to its owner.** -/
theorem cover_owner (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (htr : ∀ c : Fin n, ¬ (tranWin s.g (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b) (base : Nat) :
    s.g "inh" b = s.g "owner" b ∧ s.g "owner" b ≠ 0 ∧
      Concurrency.Lend.best s.g (s.g "owner" b) base ≤ s.g "tpri" (k.val + 1) := by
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
      · by_cases h274 : 274 ≤ (s.cpu j).pc
        · exact hq j (by rw [← hl]; exact relHolds (inv_reach h) (by unfold relP; omega))
        · exact hc j ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), hl⟩
    · exact htr j ⟨ht, hl⟩

/-- info: 'Concurrency.LendLock2.cover_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole

/-- info: 'Concurrency.LendLock2.cover_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_owner

end Concurrency.LendLock2
