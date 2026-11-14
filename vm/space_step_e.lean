-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_step_tac

/-!
# vm/space_step_e.lean

One window of the step theorem of vm/space.lean's invariant (pcs 84 to 98), a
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

set_option maxHeartbeats 8000000 in
theorem inv_step_e (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 84 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 84 .. 99 with hp
  · omega
  · by_cases hc : (s.cpu k).l "T" = 0   -- pc 84
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 85
  · sp_local hp   -- pc 86
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 87
  · sp_local hp   -- pc 88
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 89
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 90
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 91
  · exact absurd hp hk.dead.2.2.2.2.2.2.2.2   -- pc 92
  · sp_local hp   -- pc 93
  · sp_local hp   -- pc 94
  · sp_local hp   -- pc 95
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 96
  · sp_local hp   -- pc 97
  · sp_local hp   -- pc 98
  · omega

end VM.Space
