-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# model/Count.lean

Counting, for invariants of the form "a reference count is the number
of references": a sum over the CPUs of what each holds (`cpuSum`), and
the number of words of an array below a bound that hold a value
(`countBelow`), with the one lemma each that a step needs: how the sum
moves when one CPU changes, and how the count moves when one word is
stored. files/fd.lean is the first client (a file's count is the
slots naming it plus the references the CPUs hold).
-/

namespace Model

/-- The sum over the CPUs of `h` of each. -/
def cpuSum {n : Nat} (cpu : Fin n → Cpu) (h : Cpu → Nat) : Nat :=
  ((List.finRange n).map (fun c => h (cpu c))).sum

theorem sum_map_upd {n : Nat} (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) (h : Cpu → Nat) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map (fun c => h (upd cpu k c' c))).sum + (if k ∈ L then h (cpu k) else 0) =
      (L.map (fun c => h (cpu c))).sum + (if k ∈ L then h c' else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_upd cpu k c' h L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true, upd_same]
      omega
    · have hu : upd cpu k c' a = cpu a := upd_ne _ _ _ _ hak
      have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, hu]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU changing moves the sum by the difference of what it holds. -/
theorem cpuSum_upd {n : Nat} (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) (h : Cpu → Nat) :
    cpuSum (upd cpu k c') h + h (cpu k) = cpuSum cpu h + h c' := by
  have := sum_map_upd cpu k c' h (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at this
  exact this

theorem sum_map_ge {n : Nat} (f : Fin n → Nat) :
    ∀ (L : List (Fin n)) (k : Fin n), k ∈ L → f k ≤ (L.map f).sum
  | [], _, h => by simp at h
  | a :: L, k, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with e | e
    · subst e; omega
    · have := sum_map_ge f L k e; omega

theorem sum_map_ge2 {n : Nat} (f : Fin n → Nat) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (j k : Fin n), j ≠ k → j ∈ L → k ∈ L → f j + f k ≤ (L.map f).sum
  | [], _, _, _, _, h, _ => by simp at h
  | a :: L, hnd, j, k, hjk, hj, hk => by
    have hna := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hj with e | e <;> rcases List.mem_cons.1 hk with e' | e'
    · exact absurd (e.trans e'.symm) hjk
    · subst e; have := sum_map_ge f L k e'; omega
    · subst e'; have := sum_map_ge f L j e; omega
    · have := sum_map_ge2 f L hnd' j k hjk e e'; omega

/-- What one CPU holds is at most the sum. -/
theorem cpuSum_ge {n : Nat} (cpu : Fin n → Cpu) (h : Cpu → Nat) (k : Fin n) :
    h (cpu k) ≤ cpuSum cpu h :=
  sum_map_ge (fun c => h (cpu c)) (List.finRange n) k (List.mem_finRange k)

/-- What two CPUs hold is at most the sum. -/
theorem cpuSum_ge2 {n : Nat} (cpu : Fin n → Cpu) (h : Cpu → Nat) {j k : Fin n} (hjk : j ≠ k) :
    h (cpu j) + h (cpu k) ≤ cpuSum cpu h :=
  sum_map_ge2 (fun c => h (cpu c)) (List.finRange n) (List.nodup_finRange n) j k hjk
    (List.mem_finRange j) (List.mem_finRange k)

/-- A sum that is zero has every term zero. -/
theorem cpuSum_zero {n : Nat} {cpu : Fin n → Cpu} {h : Cpu → Nat} (hz : cpuSum cpu h = 0) (k : Fin n) :
    h (cpu k) = 0 := by
  have := cpuSum_ge cpu h k; omega

/-- A sum that is at most what one CPU holds has every other term zero. -/
theorem cpuSum_only {n : Nat} {cpu : Fin n → Cpu} {h : Cpu → Nat} {j k : Fin n} (hjk : j ≠ k)
    (hz : cpuSum cpu h ≤ h (cpu k)) : h (cpu j) = 0 := by
  have := cpuSum_ge2 cpu h hjk; omega

/-- The sum depends on the CPUs' records only. -/
theorem cpuSum_congr {n : Nat} {cpu cpu' : Fin n → Cpu} {h : Cpu → Nat} (e : ∀ c, h (cpu' c) = h (cpu c)) :
    cpuSum cpu' h = cpuSum cpu h := by
  unfold cpuSum; congr 1; exact List.map_congr_left (fun c _ => e c)

theorem sum_map_zero {α : Type} (f : α → Nat) : ∀ (L : List α), (∀ a ∈ L, f a = 0) → (L.map f).sum = 0
  | [], _ => rfl
  | a :: L, h => by
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons.2 (Or.inl rfl)),
      sum_map_zero f L (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))]

/-- A sum of zeros. -/
theorem cpuSum_eq_zero {n : Nat} {cpu : Fin n → Cpu} {h : Cpu → Nat} (hz : ∀ c, h (cpu c) = 0) :
    cpuSum cpu h = 0 :=
  sum_map_zero (fun c => h (cpu c)) (List.finRange n) (fun c _ => hz c)

/-- The number of `j < m` with `g w j = x`. -/
def countBelow (g : Store) (w : String) (x : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countBelow g w x m + (if g w m = x then 1 else 0)

/-- A store to a word below the bound moves the count by the old and
the new value. -/
theorem countBelow_set (g : Store) (w : String) (x j u : Nat) :
    ∀ m, j < m → countBelow (g.set w j u) w x m + (if g w j = x then 1 else 0) =
                 countBelow g w x m + (if u = x then 1 else 0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    simp only [countBelow]
    by_cases hjm : j = m
    · subst hjm
      have e : countBelow (g.set w j u) w x j = countBelow g w x j := countBelow_set_off g w x j u j (Nat.le_refl _)
      simp only [Store.set_def, and_self, ite_true, e]
      omega
    · have ih := countBelow_set g w x j u m (by omega)
      have hm : (g.set w j u) w m = g w m := by simp [Store.set_def, Ne.symm hjm]
      rw [hm]; omega
where
  countBelow_set_off (g : Store) (w : String) (x j u : Nat) : ∀ m, m ≤ j → countBelow (g.set w j u) w x m = countBelow g w x m
    | 0, _ => rfl
    | m + 1, h => by
      simp only [countBelow]
      have hm : (g.set w j u) w m = g w m := by simp [Store.set_def]; omega
      rw [hm, countBelow_set_off g w x j u m (by omega)]

/-- A store to another array leaves the count alone. -/
theorem countBelow_set_other (g : Store) (w w' : String) (hw : w' ≠ w) (x j u : Nat) :
    ∀ m, countBelow (g.set w' j u) w x m = countBelow g w x m
  | 0 => rfl
  | m + 1 => by
    simp only [countBelow, countBelow_set_other g w w' hw x j u m]
    have : (g.set w' j u) w m = g w m := by simp [Store.set_def, Ne.symm hw]
    rw [this]

/-- The count depends on the array's words below the bound only. -/
theorem countBelow_congr {g g' : Store} {w : String} {x : Nat} :
    ∀ m, (∀ j, j < m → g' w j = g w j) → countBelow g' w x m = countBelow g w x m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [countBelow, countBelow_congr m (fun j hj => h j (by omega)), h m (by omega)]

/-- A word below the bound that holds the value is counted. -/
theorem countBelow_pos (g : Store) (w : String) (x : Nat) :
    ∀ m j, j < m → g w j = x → 1 ≤ countBelow g w x m
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, j, h, e => by
    simp only [countBelow]
    by_cases hjm : j = m
    · subst hjm; simp [e]
    · have := countBelow_pos g w x m j (by omega) e; omega

end Model
