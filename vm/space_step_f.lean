-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_step_tac

/-!
# vm/space_step_f.lean

One window of the step theorem of vm/space.lean's invariant (pcs from 99), a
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
/-- The protection: pcs 99 to 135, and the halted state after. -/
theorem inv_step_f (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 99 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h135 : 136 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 99 .. 136 with hp
  · omega
  · by_cases hc : (s.cpu k).l "dead" = 0 ∧ (s.cpu k).l "held" = 0   -- pc 99
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 100
  · by_cases hc : (s.cpu k).l "pr" = 3   -- pc 101
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "pr" < 5
      · sp_branch2 hp hc hc2
      · by_cases hc3 : (s.cpu k).l "pr" = 8
        · sp_branch3 hp hc hc2 hc3
        · sp_branch3 hp hc hc2 hc3
  · sp_local hp   -- pc 102
  · sp_local hp   -- pc 103
  · sp_local hp   -- pc 104
  · sp_local hp   -- pc 105
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 106
  · sp_local hp   -- pc 107
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 108
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 109
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 110
  · exact absurd hp hk.dead2.1   -- pc 111
  · sp_local hp   -- pc 112
  · sp_local hp   -- pc 113
  · exact Inv.loadXProt k v h hp   -- pc 114
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 115
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead2.2.1   -- pc 116
  · exact absurd hp hk.dead2.2.2   -- pc 117
  · sp_local hp   -- pc 118
  · exact Inv.loadOld k v h hp   -- pc 119
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 120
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
  · sp_local hp   -- pc 121
  · exact Inv.storePrm k v h (Or.inl hp)   -- pc 122
  · sp_local hp   -- pc 123
  · sp_local hp   -- pc 124
  · sp_local hp   -- pc 125
  · sp_local hp   -- pc 126
  · sp_local hp   -- pc 127
  · by_cases hc : (s.cpu k).l "old" = (s.cpu k).l "prot"   -- pc 128
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 129
  · exact Inv.storePrm k v h (Or.inr hp)   -- pc 130
  · sp_local hp   -- pc 131
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inr hp)))   -- pc 132
  · sp_local hp   -- pc 133
  · sp_local hp   -- pc 134
  · sp_local hp   -- pc 135
  · omega

end VM.Space
