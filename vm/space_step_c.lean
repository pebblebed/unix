-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_c.lean

One window of the step theorem of vm/space.lean's invariant (pcs 43 to 62), a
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
theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 43 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 63) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 43 .. 63 with hp
  · omega
  · sp_local hp   -- pc 43
  · sp_local hp   -- pc 44
  · exact Inv.loadSelf k v h (Or.inr (Or.inl hp))   -- pc 45
  · sp_local hp   -- pc 46
  · exact Inv.cas k v h (Or.inr (Or.inl hp))   -- pc 47
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 48
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 49
  · exact absurd hp hk.dead.2.2.2.2.2.1   -- pc 50
  · sp_local hp   -- pc 51
  · sp_local hp   -- pc 52
  · sp_local hp   -- pc 53
  · by_cases hc : (s.cpu k).l "i" < (s.cpu k).l "n"   -- pc 54
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 55
  · exact Inv.loadXUn k v h hp   -- pc 56
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 57
    · sp_branch hp hc
    · by_cases hc2 : (s.cpu k).l "x" = 1
      · sp_branch2 hp hc hc2
      · sp_branch2 hp hc hc2
  · exact absurd hp hk.dead.2.2.2.2.2.2.1   -- pc 58
  · exact absurd hp hk.dead.2.2.2.2.2.2.2.1   -- pc 59
  · sp_local hp   -- pc 60
  · exact Inv.opSet k v h hp   -- pc 61
  · exact Inv.opGrow k v h hp   -- pc 62
  · omega

end VM.Space
