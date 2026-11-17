-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_a.lean

One window of the step theorem of vm/space.lean's invariant (pcs 0 to 20), a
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
theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : (s.cpu k).pc < 21) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 0 .. 21 with hp
  · omega
  · exact Inv.cur0 k v h hp   -- pc 0
  · sp_local hp   -- pc 1
  · sp_local hp   -- pc 2
  · sp_local hp   -- pc 3
  · sp_local hp   -- pc 4
  · by_cases hc : (s.cpu k).l "dead" = 0   -- pc 5
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 6
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 7
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 8
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "gone" = 0
      · sp_branch2 hp hc hc2
      · sp_branch2 hp hc hc2
  · sp_local hp   -- pc 9
  · by_cases hc : (s.cpu k).l "i" < 4   -- pc 10
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 11
  · sp_local hp   -- pc 12
  · sp_local hp   -- pc 13
  · sp_local hp   -- pc 14
  · exact Inv.loadSelf k v h (Or.inl hp)   -- pc 15
  · sp_local hp   -- pc 16
  · exact Inv.cas k v h (Or.inl hp)   -- pc 17
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 18
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 19
  · exact absurd hp hk.dead.1   -- pc 20
  · omega

end VM.Space
