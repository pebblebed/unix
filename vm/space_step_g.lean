-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_g.lean

One window of the step theorem of vm/space.lean's invariant (pcs 155 to 175),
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
/-- The protection, to the read of the entry's permission: pcs 155 to
175. -/
theorem inv_step_g (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 155 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 176) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 155 .. 176 with hp
  · omega
  · by_cases hc : (s.cpu k).l "dead" = 0 ∧ (s.cpu k).l "held" = 0   -- pc 155
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 156
  · by_cases hc : (s.cpu k).l "pr" = 3   -- pc 157
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "pr" < 5
      · sp_branch2 hp hc hc2
      · by_cases hc3 : (s.cpu k).l "pr" = 8
        · sp_branch3 hp hc hc2 hc3
        · sp_branch3 hp hc hc2 hc3
  · sp_local hp   -- pc 158
  · sp_local hp   -- pc 159
  · sp_local hp   -- pc 160
  · sp_local hp   -- pc 161
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inr (Or.inl hp))))   -- pc 162
  · sp_local hp   -- pc 163
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inr (Or.inl hp))))   -- pc 164
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 165
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 166
  · exact absurd hp hk.dead2.1   -- pc 167
  · sp_local hp   -- pc 168
  · sp_local hp   -- pc 169
  · exact Inv.loadXProt k v h hp   -- pc 170
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 171
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "x" = 1
      · sp_branch2 hp hc hc2
      · sp_branch2 hp hc hc2
  · exact absurd hp hk.dead2.2.1   -- pc 172
  · exact absurd hp hk.dead2.2.2   -- pc 173
  · sp_local hp   -- pc 174
  · exact Inv.loadOld k v h hp   -- pc 175
  · omega

end VM.Space
