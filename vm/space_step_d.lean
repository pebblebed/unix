-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_d.lean

One window of the step theorem of vm/space.lean's invariant (pcs 63 to 83), a
module of its own so the windows build side by side and one window's
edit rebuilds one. vm/space_step.lean joins them.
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
theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 63 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 84) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 63 .. 84 with hp
  · omega
  · exact Inv.storeClear k v h hp   -- pc 63
  · exact Inv.link k v h hp   -- pc 64
  · sp_local hp   -- pc 65
  · sp_local hp   -- pc 66
  · sp_local hp   -- pc 67
  · sp_local hp   -- pc 68
  · sp_local hp   -- pc 69
  · exact Inv.opClear k v h hp   -- pc 70
  · exact Inv.release k v h (Or.inr (Or.inl hp))   -- pc 71
  · sp_local hp   -- pc 72
  · sp_local hp   -- pc 73
  · sp_local hp   -- pc 74
  · by_cases hc : (s.cpu k).l "op" < 4   -- pc 75
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "op" = 2   -- pc 76
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 77
  · sp_local hp   -- pc 78
  · sp_local hp   -- pc 79
  · exact Inv.switch k v h (Or.inl hp)   -- pc 80
  · exact Inv.switch k v h (Or.inr (Or.inl hp))   -- pc 81
  · exact Inv.switch k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 82
  · sp_local hp   -- pc 83
  · omega

end VM.Space
