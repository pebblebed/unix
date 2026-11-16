-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_h.lean

One window of the step theorem of vm/space.lean's invariant (pcs from 176),
a module of its own so the windows build side by side and one
window's edit rebuilds one. vm/space_step.lean joins them.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- The protection, from the test of the change: pcs 176 to 191, and
the halted state after. -/
theorem inv_step_h (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 176 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h192 : 192 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 176 .. 192 with hp
  · omega
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 176
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "old" = 4
      · sp_branch2 hp hc hc2
      · by_cases hc3 : (s.cpu k).l "old" = 0
        · by_cases hc4 : (s.cpu k).l "prot" = 4
          · sp_branch4 hp hc hc2 hc3 hc4
          · sp_branch4 hp hc hc2 hc3 hc4
        · by_cases hc4 : (s.cpu k).l "old" = 8
          · by_cases hc5 : (s.cpu k).l "prot" = 4
            · sp_branch5 hp hc hc2 hc3 hc4 hc5
            · sp_branch5 hp hc hc2 hc3 hc4 hc5
          · sp_branch4 hp hc hc2 hc3 hc4
  · sp_local hp   -- pc 177
  · exact Inv.storePrm k v h (Or.inl hp)   -- pc 178
  · sp_local hp   -- pc 179
  · sp_local hp   -- pc 180
  · sp_local hp   -- pc 181
  · sp_local hp   -- pc 182
  · sp_local hp   -- pc 183
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 184
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 185
  · exact Inv.storePrm k v h (Or.inr hp)   -- pc 186
  · sp_local hp   -- pc 187
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 188
  · sp_local hp   -- pc 189
  · sp_local hp   -- pc 190
  · sp_local hp   -- pc 191
  · omega

end VM.Space
