-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_w1
import files.fscontext_w2

/-!
# files/fscontext_reach.lean

The filesystem context's invariant at every reachable state of the
program over the lock's abstract bodies: `inv_step`, the seven
windows of files/fscontext_w1.lean and fscontext_w2.lean joined, and
`inv_reach`. Until x-seal-lock (PLAN.md) these stood at the head of
files/fscontext_inv.lean, which goes on to the program with the
lock's real bodies; they are here so that what needs the invariant
alone (files/fscontext_gauge.lean, the vnode count's modules) does
not import the real lock and is not built again when its bodies
change. Names and statements as they were.
-/

set_option warningAsError true

namespace Files.Fsc
open Model

variable {n : Nat}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h0 : (s.cpu k).pc < 30
  · exact inv_step_w0 s k v h h0
  by_cases h1 : (s.cpu k).pc < 60
  · exact inv_step_w1 s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 90
  · exact inv_step_w2 s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 120
  · exact inv_step_w3 s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 150
  · exact inv_step_w4 s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 180
  · exact inv_step_w5 s k v h (by omega) h5
  · exact inv_step_w6 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- info: 'Files.Fsc.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach
end Files.Fsc
