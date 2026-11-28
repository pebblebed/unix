-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_step_a
import vm.space_step_b
import vm.space_step_c
import vm.space_step_d
import vm.space_step_e
import vm.space_step_f
import vm.space_step_g
import vm.space_step_h
import vm.space_step_i

/-!
# vm/space_step.lean

The step theorem of vm/space.lean's invariant, joined from its nine
windows (space_step_a.lean to space_step_i.lean), `inv_reach`, and
the consequences of the invariant the simulation uses.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h1 : (s.cpu k).pc < 21
  · exact inv_step_a s k v h h1
  by_cases h2 : (s.cpu k).pc < 43
  · exact inv_step_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 63
  · exact inv_step_c s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 84
  · exact inv_step_d s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 120
  · exact inv_step_e s k v h (by omega) h5
  by_cases h6 : (s.cpu k).pc < 155
  · exact inv_step_f s k v h (by omega) h6
  by_cases h7 : (s.cpu k).pc < 176
  · exact inv_step_g s k v h (by omega) h7
  by_cases h8 : (s.cpu k).pc < 191
  · exact inv_step_h s k v h (by omega) h8
  exact inv_step_i s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Model.Reach progA (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## Consequences of the invariant used below -/

/-- Each page of a run is empty or maps its own frame, whatever its CPU is doing. -/
theorem Inv.pte_page (h : Inv s) (c : Fin n) (j : Nat) (hj : j < 4) :
    s.g "pte" (pg (s.cpu c).id j) = 0 ∨ s.g "pte" (pg (s.cpu c).id j) = pg (s.cpu c).id j := by
  have hc := h.cpu c
  have hmax := hc.pcMax
  by_cases h4 : (s.cpu c).pc ≤ 4
  · exact Or.inl ((hc.pteUnborn h4).h j (Nat.zero_le _) hj)
  by_cases hm : 10 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33
  · by_cases hm' : 30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 31
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inr ((hc.mapLo' hm').h j hj')
      · exact Or.inl ((hc.mapHi' hm').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inr ((hc.mapLo (by omega)).h j hj')
      · exact Or.inl ((hc.mapHi (by omega)).h j (by omega) hj)
  by_cases hu : 54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 72
  · by_cases h71 : (s.cpu c).pc = 72
    · exact Or.inl ((hc.unAll h71).h j (Nat.zero_le _) hj)
    by_cases hu' : 64 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 66
    · by_cases hj' : j < (s.cpu c).l "i" + 1
      · exact Or.inl ((hc.unLo' hu').h j hj')
      · exact Or.inr ((hc.unHi' hu').h j (by omega) hj)
    · by_cases hj' : j < (s.cpu c).l "i"
      · exact Or.inl ((hc.unLo (by omega)).h j hj')
      · exact Or.inr ((hc.unHi (by omega)).h j (by omega) hj)
  rcases hc.heldVal with h0 | h1
  · exact Or.inr ((hc.ownM (by omega) hm hu h0).h j (Nat.zero_le _) hj)
  · exact Or.inl ((hc.ownC (by omega) hm hu (by omega)).h j (Nat.zero_le _) hj)

/-- An entry names its own page's frame or nothing. -/
theorem Inv.pte_diag (h : Inv s) (v : Nat) : s.g "pte" v = 0 ∨ s.g "pte" v = v := by
  by_cases hv : s.g "pte" v = 0
  · exact Or.inl hv
  · obtain ⟨c, j, hj, rfl⟩ := h.pteCpu v hv
    rw [← h.ids c] at hv ⊢
    exact h.pte_page c j hj

/-- A frame is mapped at its own page only. -/
theorem Inv.pte_unique (h : Inv s) (v f : Nat) (hv : s.g "pte" v = f) (hf : f ≠ 0) : v = f := by
  rcases h.pte_diag v with h0 | h1
  · rw [h0] at hv; exact absurd hv.symm hf
  · rw [h1] at hv; exact hv

/-- No entry is untouched: the test's owner maps frames and never
makes an untouched entry (vm/space.lean, `untouched`), so every entry
is none or mapped, the two tests of an entry's kind fall through on
none of them, and the abstraction's reading of an entry that is not
zero as a frame (vm/space_sim.lean, `memOf`) is of mapped entries
alone. -/
theorem Inv.no_untouched (h : Inv s) (v : Nat) : s.g "pte" v ≠ 1 := by
  intro hv
  have hne : s.g "pte" v ≠ 0 := by omega
  obtain ⟨c, j, _, rfl⟩ := h.pteCpu v hne
  rcases h.pte_diag (pg c.val j) with h0 | h1
  · omega
  · rw [h1] at hv; exact pg_ne_untouched _ _ hv

end VM.Space
