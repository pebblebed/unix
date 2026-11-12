-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_step

/-!
# vm/cow_thm.lean

What vm/cow.lean's program keeps, in every reachable state, for any
number of CPUs under every interleaving (vm/cow_step.lean,
`inv_reach`):

  `count_mappings`   a frame's count is its mappings, the boxes'
                     references and the references in hand;
  `writable_single`  a frame mapped writable is mapped by that entry
                     alone, is in no box and in no hand;
  `mapped_live`      no frame is freed while mapped;
  `ref_live`         nor while a box or a hand holds a reference;
  `section_excl`     two CPUs in sections of one space's lock are one;
  `fault_private`    the fault's last store, on the path that copies,
                     leaves the faulting space's entry writable on a
                     frame nothing else refers to, the old frame's
                     reference in hand to be dropped.

The lock is its specification here (one compare-and-swap, one
exchange), and these are theorems of SC; vm/cow_tso.lean carries them
to x86-TSO. Owed: the refinement to the lock's real bodies, and the
link to vm/tlb.lean's machine, which is where "no CPU writes through
a stale entry" is stated. A frame's bytes are not in this model.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- A frame's count is the number of its mappings, with the boxes'
references and those in hand: `shared`, and one while the frame is
live, is `dropped` and the references. -/
theorem count_mappings (h : Reach progA (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x =
      s.g "dropped" x + countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x :=
  (inv_reach h).cnt x hx

/-- A frame mapped writable is mapped by exactly one entry, so by one
space, and nothing else refers to it. -/
theorem writable_single (h : Reach progA (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1) :
    countBelow s.g "pte" (s.g "pte" e) NE = 1 ∧ cpuSum s.cpu (H (s.g "pte" e)) = 0 ∧ B s.g (s.g "pte" e) = 0 :=
  (inv_reach h).writable_single e he hw

/-- No frame is freed while mapped. -/
theorem mapped_live (h : Reach progA (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) :
    s.g "live" (s.g "pte" e) = 1 :=
  (inv_reach h).mapped_live e he

/-- Nor while a box or a CPU holds a reference to it. -/
theorem ref_live (h : Reach progA (init n) s) (x : Nat) (hx : x ≠ 0)
    (hr : 1 ≤ countBelow s.g "pte" x NE + cpuSum s.cpu (H x) + B s.g x) : s.g "live" x = 1 :=
  (inv_reach h).ref_live x hx hr

/-- Two CPUs in sections of one space's lock are one CPU. -/
theorem section_excl (h : Reach progA (init n) s) {c k : Fin n} (hc : holdsL (s.cpu c)) (hk : holdsL (s.cpu k))
    (hS : (s.cpu c).l "S" = (s.cpu k).l "S") : c = k :=
  (inv_reach h).lock_excl hc hk hS

set_option maxRecDepth 100000 in
/-- The fault's last store on the path that copies: the faulting
space's entry maps the fresh frame writable, nothing else refers to
that frame, and the old frame's reference is in the CPU's hand, to be
dropped after the section. (That the fresh frame has the old one's
bytes is not in this model: vm/cow_sim.py checks it on executions.) -/
theorem fault_private (h : Reach progA (init n) s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 152) :
    (step progA s k v).g "pte" ((s.cpu k).l "e") = (s.cpu k).l "n" ∧ (s.cpu k).l "n" ≠ 0 ∧
    (step progA s k v).g "prm" ((s.cpu k).l "e") = 1 ∧
    countBelow (step progA s k v).g "pte" ((s.cpu k).l "n") NE = 1 ∧
    cpuSum (step progA s k v).cpu (H ((s.cpu k).l "n")) = 0 ∧ B (step progA s k v).g ((s.cpu k).l "n") = 0 ∧
    1 ≤ H ((s.cpu k).l "f") ((step progA s k v).cpu k) := by
  have hi := inv_reach h
  have hk := hi.cpu k
  have hwd := hk.cwWord (by omega)
  have hpr := hk.cwPrm hp
  have hnn := hk.nNe (by omega)
  have hi' := inv_step hi k v
  have hpte : (step progA s k v).g "pte" ((s.cpu k).l "e") = (s.cpu k).l "n" := by
    step_simp hp progA_eq; simp [Store.set_def, hwd]
  have hprm : (step progA s k v).g "prm" ((s.cpu k).l "e") = 1 := by
    step_simp hp progA_eq; simp [Store.set_def, hpr]
  have hws := hi'.writable_single _ (by rw [hpte]; exact hnn) hprm
  rw [hpte] at hws
  refine ⟨hpte, hnn, hprm, hws.1, hws.2.1, hws.2.2, ?_⟩
  step_simp hp progA_eq
  simp [H, upd_apply]

end VM.Cow
