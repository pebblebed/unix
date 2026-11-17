-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_f.lean

One window of the step theorem of vm/space.lean's invariant (pcs 120 to 154),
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
theorem inv_step_f (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 155) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 120 .. 155 with hp
  · omega
  · by_cases hc : (s.cpu k).l "op" = 5   -- pc 120
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 121
  · exact Inv.lend k v h hp   -- pc 122
  · sp_local hp   -- pc 123
  · by_cases hc : (s.cpu k).l "op" = 6   -- pc 124
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "att" = 0   -- pc 125
    · by_cases hc2 : (s.cpu k).id < 4096
      · sp_branch2 hp hc hc2
      · sp_branch2 hp hc hc2
    · sp_branch hp hc
  · sp_local hp   -- pc 126
  · sp_local hp   -- pc 127
  · sp_local hp   -- pc 128
  · by_cases hc : (s.cpu k).l "o" = (s.cpu k).id + 1   -- pc 129
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 130
  · sp_local hp   -- pc 131
  · sp_local hp   -- pc 132
  · sp_local hp   -- pc 133
  · by_cases hc : (s.cpu k).l "op" = 7   -- pc 134
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "att" = 0   -- pc 135
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 136
  · sp_local hp   -- pc 137
  · exact Inv.detach k v h hp   -- pc 138
  · sp_local hp   -- pc 139
  · sp_local hp   -- pc 140
  · by_cases hc : (s.cpu k).id < 4096   -- pc 141
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 142
  · exact Inv.loadArg k v h hp   -- pc 143
  · by_cases hc : (s.cpu k).l "arg" = 0   -- pc 144
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 145
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "arg"   -- pc 146
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 147
  · exact Inv.switch k v h (Or.inr (Or.inr (Or.inr (Or.inl hp))))   -- pc 148
  · exact Inv.switch k v h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))   -- pc 149
  · exact Inv.switch k v h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))   -- pc 150
  · sp_local hp   -- pc 151
  · exact Inv.clear k v h hp   -- pc 152
  · sp_local hp   -- pc 153
  · sp_local hp   -- pc 154
  · omega

end VM.Space
