-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_e.lean

One window of the step theorem of vm/space.lean's invariant (pcs 84 to 119),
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
theorem inv_step_e (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 84 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 120) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 84 .. 120 with hp
  · omega
  · by_cases hc : (s.cpu k).l "op" = 4   -- pc 84
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "T" = 0 ∧ (s.cpu k).l "att" = 0   -- pc 85
    · sp_branch hp hc
    · sp_branch hp hc
  · exact Inv.take k v h hp   -- pc 86
  · by_cases hc : (s.cpu k).l "o" = 0   -- pc 87
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 88
  · by_cases hc : (s.cpu k).l "tc" < 4096   -- pc 89
    · sp_branch hp hc
    · sp_branch hp hc
  · exact Inv.loadY k v h hp   -- pc 90
  · exact Inv.evBr k v h hp   -- pc 91
  · exact Inv.push k v h hp   -- pc 92
  · sp_local hp   -- pc 93
  · sp_local hp   -- pc 94
  · sp_local hp   -- pc 95
  · sp_local hp   -- pc 96
  · by_cases hc : (s.cpu k).l "tc" < 4096   -- pc 97
    · sp_branch hp hc
    · exact Inv.waitDone k v h hp hc
  · sp_local hp   -- pc 98
  · by_cases hc : (s.cpu k).l "d" = 0   -- pc 99
    · exact Inv.waitSeen k v h hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 100
  · sp_local hp   -- pc 101
  · sp_local hp   -- pc 102
  · sp_local hp   -- pc 103
  · sp_local hp   -- pc 104
  · sp_local hp   -- pc 105
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 106
  · sp_local hp   -- pc 107
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 108
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 109
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 110
  · exact absurd hp hk.dead.2.2.2.2.2.2.2.2   -- pc 111
  · sp_local hp   -- pc 112
  · sp_local hp   -- pc 113
  · sp_local hp   -- pc 114
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inl hp)))   -- pc 115
  · sp_local hp   -- pc 116
  · sp_local hp   -- pc 117
  · sp_local hp   -- pc 118
  · sp_local hp   -- pc 119
  · omega

end VM.Space
