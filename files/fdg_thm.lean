-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso

/-!
# files/fdg_thm.lean

What Guarantees.lean cites of the descriptor table, read off the
growing table's program with the lock's real bodies, `progC`, the
text files/fd.c is emitted from (PLAN.md, c26b; files/fd_inv.lean's
`freed_unnamed`, `reserved_empty` and `reserved_alone` over
files/fdg.lean).

Each is of a state `progC` reaches, through files/fdg_tso.lean's
`ci`: the state stands beside a state of the logical program, where
the invariant is, with each CPU at the mapped place holding what the
logical CPU holds.

* `freed_unnamed`: a file whose count is 0 is in no slot of the
  logical state (and so in no storage's word below its table's size,
  `Foot.CI.view`) and in no CPU's hands;
* a reserved slot names no file: files/fdg_cinv.lean's
  `c_reserved_empty`, of the storage's own words, cited as it is;
* `reserved_alone`: a slot a CPU holds reserved is held by no other
  CPU and once by its holder, and its mark is set in the logical
  state, whose CPUs hold what this program's hold.

What differs from files/fd_inv.lean's statements: a slot and a mark
are words of a storage here, so the first and the third say them of
the logical state the program stands beside (the storage's words
through the table's storage and size), and the second of the
storage's words themselves, at an index below the table's size.
-/

set_option warningAsError true

namespace Files.Fdg
open Model

variable {n : Nat}

/-- A file is freed exactly when the last reference goes: at count
zero no slot names it and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∃ a : Sys n, Foot.CI rmap s a ∧ ∀ j, j < SB → a.g "slot" j ≠ x) ∧
      ∀ c, x ∉ heldF (rmap.abs (s.cpu c)) := by
  obtain ⟨a, ci, hc⟩ := c_open_file_count h
  have e := hc x hx
  refine ⟨⟨a, ci, fun j hj hs => ?_⟩, fun c hm => ?_⟩
  · have := countBelow_pos a.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (rmap.abs c)).count x) c
    have h2 : 1 ≤ (heldF (rmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

theorem heldR_proj (c : Cpu) : heldR (rmap.proj c) = heldR c := rfl

/-- A reserved slot is one CPU's: no other CPU holds it, its holder
holds it once, and its mark is set in the logical state the program
stands beside, whose CPUs hold what this one's hold. -/
theorem reserved_alone {s : Sys n} (h : Reach progC (init n) s) (a : Nat) {c c' : Fin n}
    (hne : c ≠ c') (hc : a ∈ heldR (rmap.abs (s.cpu c))) :
    a ∉ heldR (rmap.abs (s.cpu c')) ∧ (heldR (rmap.abs (s.cpu c))).count a = 1 ∧
      ∃ l : Sys n, Reach progA (init n) l ∧
        (∀ k, heldR (rmap.abs (s.cpu k)) = heldR (l.cpu k)) ∧ l.g "resv" a = 1 := by
  obtain ⟨sP, hr, -, hcp⟩ := refines h
  obtain ⟨sA, ra, -, hcpu, -, -⟩ := sim hr
  have hi := inv_reach ra
  have hR : ∀ k, heldR (rmap.abs (s.cpu k)) = heldR (sA.cpu k) := fun k => by
    rw [hcp k, hcpu]; exact heldR_proj _
  rw [hR c] at hc ⊢
  rw [hR c']
  have e := hi.rcount a
  have h1 := hi.rone a
  have h2 := cpuSum_ge2 sA.cpu (fun q => (heldR q).count a) hne
  have h3 := count_pos_of_mem hc
  refine ⟨fun hc' => ?_, by omega, sA, ra, hR, by omega⟩
  have := count_pos_of_mem hc'
  omega

/-- info: 'Files.Fdg.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Fdg.reserved_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_alone

end Files.Fdg
