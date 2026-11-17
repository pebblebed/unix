-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_b.lean

One window of the step theorem of vm/space.lean's invariant (pcs 21 to 42), a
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
theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 21 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 43) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 21 .. 43 with hp
  · omega
  · sp_local hp   -- pc 21
  · sp_local hp   -- pc 22
  · exact Inv.loadXMap k v h hp   -- pc 23
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 24
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.1   -- pc 25
  · exact absurd hp hk.dead.2.2.1   -- pc 26
  · sp_local hp   -- pc 27
  · exact Inv.storePrmMap k v h hp   -- pc 28
  · exact Inv.storeMap k v h hp   -- pc 29
  · exact Inv.release k v h (Or.inl hp)   -- pc 30
  · sp_local hp   -- pc 31
  · sp_local hp   -- pc 32
  · exact Inv.mapDone k v h hp   -- pc 33
  · sp_local hp   -- pc 34
  · sp_local hp   -- pc 35
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 36
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "held" = 0   -- pc 37
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 38
  · sp_local hp   -- pc 39
  · by_cases hc : 16 < (s.cpu k).l "n"   -- pc 40
    · sp_branch hp hc
    · sp_branch hp hc
  · exact absurd hp hk.dead.2.2.2.1   -- pc 41
  · exact absurd hp hk.dead.2.2.2.2.1   -- pc 42
  · omega

end VM.Space
