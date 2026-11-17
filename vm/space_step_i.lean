-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_thr

/-!
# vm/space_step_i.lean

One window of the step theorem of vm/space.lean's invariant (pcs from 191:
the trim and the reserve, PLAN.md, m3b), a module of its own so the
windows build side by side and one window's edit rebuilds one.
vm/space_step.lean joins them.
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
/-- The trim and the reserve: pcs 191 to 228, and the halted state
after. -/
theorem inv_step_i (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 191 ≤ (s.cpu k).pc) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  by_cases h229 : 229 ≤ (s.cpu k).pc
  · step_halted progA progA_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 191 .. 229 with hp
  · omega
  · by_cases hc : (s.cpu k).l "dead" = 0   -- pc 191
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 192
  · by_cases hc : (s.cpu k).l "tr" = 1   -- pc 193
    · sp_branch hp hc
    · sp_branch hp hc
  · by_cases hc : (s.cpu k).l "gone" = 0   -- pc 194
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 195
  · sp_local hp   -- pc 196
  · sp_local hp   -- pc 197
  · exact Inv.loadSelf k v h (Or.inr (Or.inr (Or.inr (Or.inr hp))))   -- pc 198
  · sp_local hp   -- pc 199
  · exact Inv.cas k v h (Or.inr (Or.inr (Or.inr (Or.inr hp))))   -- pc 200
  · by_cases hc : (s.cpu k).l "old" = 0   -- pc 201
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 202
  · exact absurd hp hk.dead3   -- pc 203
  · sp_local hp   -- pc 204
  · sp_local hp   -- pc 205
  · sp_local hp   -- pc 206
  · by_cases hc : (s.cpu k).l "j" < 4   -- pc 207
    · sp_branch hp hc
    · sp_branch hp hc
  · exact Inv.loadXTrim k v h hp   -- pc 208
  · by_cases hc : (s.cpu k).l "x" = 0   -- pc 209
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 210
  · sp_local hp   -- pc 211
  · sp_local hp   -- pc 212
  · sp_local hp   -- pc 213
  · by_cases hc : (s.cpu k).l "k" = 0   -- pc 214
    · sp_branch hp hc
    · sp_branch hp hc
  · sp_local hp   -- pc 215
  · sp_local hp   -- pc 216
  · sp_local hp   -- pc 217
  · sp_local hp   -- pc 218
  · sp_local hp   -- pc 219
  · sp_local hp   -- pc 220
  · exact Inv.release k v h (Or.inr (Or.inr (Or.inr (Or.inr hp))))   -- pc 221
  · sp_local hp   -- pc 222
  · sp_local hp   -- pc 223
  · by_cases hc : (s.cpu k).l "tr" = 2   -- pc 224
    · by_cases hc2 : (s.cpu k).l "gone" = 1
      · sp_branch2 hp hc hc2
      · sp_branch2 hp hc hc2
    · sp_branch hp hc
  · sp_local hp   -- pc 225
  · sp_local hp   -- pc 226
  · sp_local hp   -- pc 227
  · sp_local hp   -- pc 228
  · omega

end VM.Space
