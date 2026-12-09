-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_lend
import files.fdg_foot

/-!
# files/fdg_thm_lend.lean

What Guarantees.lean cites of the descriptor table, of the growing
table's program with the HAND-OFF acquire and release inlined
(files/fdg_lend.lean's `progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144): the theorems of
files/fdg_thm.lean and the two counts of files/fdg_tso.lean that are
stated under sequential consistency, which are of the previous
bodies' program, stated of the hand-off one in the same statements,
with the hand-off contract's map (`lmap`) for the previous one.

* from files/fdg_tso.lean: `ci_lend` (every state `progLend` reaches
  stands beside a state of the logical program, fdg_foot.lean's
  `Foot.CI`), `c_table_count_lend`, `c_open_file_count_lend`;
* from files/fdg_thm.lean: `freed_unnamed_lend`,
  `reserved_alone_lend`, `c_beside_lend`, `c_reserved_count_lend`,
  `named_live_lend`, `teardown_alone_lend`, `get_live_lend`,
  `handout_unreserved_lend`, `reserved_unseen_lend`,
  `size_read_lend`.

Each is through files/fdg_lend.lean's `refines_lend` and
files/fdg_vinv.lean's `sim`, as there through fdg_cinv.lean's
`refines`. One statement differs in form, as files/fdg_lend.lean's
`c_view_lend` does: `c_beside_lend` says the words that are the
same in the logical state are the kept ones that are neither a
table's logical word (`isL`) nor a storage's (`isP`); fdg_thm.lean's
`c_beside` has no `isL` clause because its map does not keep the
three logical words, and the hand-off contract's keeps every word
but the lock's own.

Not carried: `access_out` (files/fdg_tso.lean; no storage is read or
written after its free), which is a statement of the program's own
instructions and stands on the check of every instruction of the
listing (`Foot.Setup.key`) that the x86-TSO argument is made of; it
goes with the x86-TSO theorems (`size_read_tso`,
`size_unpending_tso` and files/fdg_tso.lean's), which stay of the
previous bodies (PEB-1125, part 2).

This module imports files/fdg_lend.lean and files/fdg_foot.lean
only: it reaches nothing of the previous bodies (tools/sealcheck.py)
and changes no statement of fdg_thm.lean or fdg_tso.lean.
-/

set_option warningAsError true

namespace Files.Fdg
open Model

variable {n : Nat}

theorem heldT_proj_lend (c : Cpu) : heldT (lmap.proj c) = heldT c := rfl
theorem heldF_proj_lend (c : Cpu) : heldF (lmap.proj c) = heldF c := rfl

/-- The locals fdg_foot.lean's argument reads, the hand-off map keeps. -/
theorem klocs_kept_lend {x : String} (h : Foot.klocs x = true) : lmap.keepL x = true := by
  simp only [Foot.klocs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every state the program with the hand-off lock reaches stands
beside a state of the logical program. -/
theorem ci_lend {s : Sys n} (h : Reach progLend (init n) s) : ∃ a : Sys n, Foot.CI lmap s a := by
  obtain ⟨sP, hr, hw, hc⟩ := refines_lend h
  obtain ⟨sA, ra, -, hcpu, -, r⟩ := sim hr
  have hc' : ∀ c, lmap.abs (s.cpu c) = lmap.proj (sA.cpu c) := fun c => by rw [hc c, hcpu]
  have oth : ∀ w, lmap.keepW w = true → ¬ isL w → ¬ isP w → ∀ i, s.g w i = sA.g w i := by
    intro w hk hl hp i
    rw [hw w i hk]
    exact r.oth w hl hp i
  refine ⟨sA, ra, fun c => ?_, fun c x hx => ?_, fun c => ?_, fun c => ?_,
    oth "stor" (by decide) (by simp [isL]) not_isP_stor, oth "cap" (by decide) (by simp [isL]) not_isP_cap,
    oth "refs" (by decide) (by simp [isL]) (by simp [isP]), oth "box" (by decide) (by simp [isL]) (by simp [isP]),
    oth "slive" (by decide) (by simp [isL]) (by simp [isP]), oth "fcnt" (by decide) (by simp [isL]) (by simp [isP]),
    fun lw pw hch t j hj => ?_⟩
  · have := congrArg (fun q => q.pc) (hc' c)
    simpa [RMap.abs, RMap.proj] using this.symm
  · have := congrArg (fun q => q.l x) (hc' c)
    simpa [RMap.abs, RMap.proj, RMap.locals, klocs_kept_lend hx] using this
  · rw [hc' c]; exact heldT_proj_lend _
  · rw [hc' c]; exact heldF_proj_lend _
  · rw [r.view lw pw hch t j hj]
    have e1 : lmap.keepW pw = true := by
      rcases hch with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- The share count, of the program with the hand-off lock: a table's
count is the shares held and the one in the box. -/
theorem c_table_count_lend {s : Sys n} (h : Reach progLend (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) +
      cpuSum s.cpu (fun c => (heldT (lmap.abs c)).count t) := by
  obtain ⟨a, ci⟩ := ci_lend h
  rw [ci.refs, ci.box, ci.inv.tcount t ht,
    Foot.cpuSum_abs (f := fun c => (heldT c).count t) (cpu' := a.cpu) lmap.abs
      (fun c => by rw [ci.held c])]

/-- The open-file count, of the program with the hand-off lock, over
the logical state it stands beside: a file's count is the slots
naming it there (each a storage's word here, through its table) plus
the references the CPUs hold. -/
theorem c_open_file_count_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ a : Sys n, Foot.CI lmap s a ∧ ∀ x, 1 ≤ x →
      s.g "fcnt" x = countBelow a.g "slot" x SB +
        cpuSum s.cpu (fun c => (heldF (lmap.abs c)).count x) := by
  obtain ⟨a, ci⟩ := ci_lend h
  refine ⟨a, ci, fun x hx => ?_⟩
  rw [ci.fcnt, ci.inv.fcount x hx,
    Foot.cpuSum_abs (f := fun c => (heldF c).count x) (cpu' := a.cpu) lmap.abs
      (fun c => by rw [ci.heldf c])]

/-- A file is freed exactly when the last reference goes: at count
zero no slot names it and no CPU holds it. -/
theorem freed_unnamed_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∃ a : Sys n, Foot.CI lmap s a ∧ ∀ j, j < SB → a.g "slot" j ≠ x) ∧
      ∀ c, x ∉ heldF (lmap.abs (s.cpu c)) := by
  obtain ⟨a, ci, hc⟩ := c_open_file_count_lend h
  have e := hc x hx
  refine ⟨⟨a, ci, fun j hj hs => ?_⟩, fun c hm => ?_⟩
  · have := countBelow_pos a.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (lmap.abs c)).count x) c
    have h2 : 1 ≤ (heldF (lmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

theorem heldR_proj_lend (c : Cpu) : heldR (lmap.proj c) = heldR c := rfl

/-- A reserved slot is one CPU's: no other CPU holds it, its holder
holds it once, and its mark is set in the logical state the program
stands beside, whose CPUs hold what this one's hold. -/
theorem reserved_alone_lend {s : Sys n} (h : Reach progLend (init n) s) (a : Nat) {c c' : Fin n}
    (hne : c ≠ c') (hc : a ∈ heldR (lmap.abs (s.cpu c))) :
    a ∉ heldR (lmap.abs (s.cpu c')) ∧ (heldR (lmap.abs (s.cpu c))).count a = 1 ∧
      ∃ l : Sys n, Reach progA (init n) l ∧
        (∀ k, heldR (lmap.abs (s.cpu k)) = heldR (l.cpu k)) ∧ l.g "resv" a = 1 := by
  obtain ⟨sP, hr, -, hcp⟩ := refines_lend h
  obtain ⟨sA, ra, -, hcpu, -, -⟩ := sim hr
  have hi := inv_reach ra
  have hR : ∀ k, heldR (lmap.abs (s.cpu k)) = heldR (sA.cpu k) := fun k => by
    rw [hcp k, hcpu]; exact heldR_proj_lend _
  rw [hR c] at hc ⊢
  rw [hR c']
  have e := hi.rcount a
  have h1 := hi.rone a
  have h2 := cpuSum_ge2 sA.cpu (fun q => (heldR q).count a) hne
  have h3 := count_pos_of_mem hc
  refine ⟨fun hc' => ?_, by omega, sA, ra, hR, by omega⟩
  have := count_pos_of_mem hc'
  omega

/-! ## A state beside the logical one -/

theorem tearing_proj_lend (c : Cpu) : tearing (lmap.proj c) ↔ tearing c := Iff.rfl
theorem stake_proj_lend (c : Cpu) (t : Nat) : stake (lmap.proj c) t ↔ stake c t := Iff.rfl

/-- Every state `progLend` reaches stands beside a state of the logical
program: each CPU the logical one through the map, every word kept
that is not a storage's the same, and each table's slot, flag and mark
the word of its storage below its size. -/
theorem c_beside_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ a : Sys n, Inv a ∧ (∀ c, lmap.abs (s.cpu c) = lmap.proj (a.cpu c)) ∧
      (∀ w, lmap.keepW w = true → ¬ isL w → ¬ isP w → ∀ i, s.g w i = a.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j := by
  obtain ⟨sP, hr, hw, hcp⟩ := refines_lend h
  obtain ⟨sA, ra, -, hcpu, -, r⟩ := sim hr
  refine ⟨sA, inv_reach ra, fun c => by rw [hcp c, hcpu], fun w hk hl hp i => ?_,
    fun lw pw hc t j hj => ?_⟩
  · rw [hw w i hk]
    exact r.oth w hl hp i
  · rw [r.view lw pw hc t j hj]
    have e1 : lmap.keepW pw = true := by
      rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- A kept local is the logical CPU's. -/
theorem loc_of_lend {c c' : Cpu} (e : lmap.abs c = lmap.proj c') (x : String) (hx : lmap.keepL x = true) :
    c.l x = c'.l x := by
  have := congrArg (fun q => q.l x) e
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

/-- A section's word as the C names it, `sl[x]` with `sl` the storage
the section loaded, is the logical state's word of the table at `x`. -/
theorem sec_word_lend {s a : Sys n} {c : Fin n} (hc : lmap.abs (s.cpu c) = lmap.proj (a.cpu c))
    (ho : ∀ w, lmap.keepW w = true → ¬ isL w → ¬ isP w → ∀ i, s.g w i = a.g w i)
    (hv : ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j)
    {lw pw : String} (hch : chan lw pw) {x : String} (hx : lmap.keepL x = true)
    (hsl : a.g "stor" ((a.cpu c).l "fdt") = (a.cpu c).l "sl") (hnz : (a.cpu c).l "sl" ≠ 0)
    (hlt : (a.cpu c).l x < a.g "cap" ((a.cpu c).l "fdt")) (h1k : (a.cpu c).l x < 1024) :
    s.g pw ((s.cpu c).l "sl" * 1024 + (s.cpu c).l x) =
      a.g lw ((a.cpu c).l "fdt" * 1024 + (a.cpu c).l x) := by
  rw [loc_of_lend hc "sl" (by decide), loc_of_lend hc x hx, hv lw pw hch _ _ h1k]
  unfold viewAt
  rw [ho "stor" (by decide) (by simp [isL]) not_isP_stor, ho "cap" (by decide) (by simp [isL]) not_isP_cap, hsl]
  simp [hnz, hlt]

/-! ## The other five, of the growing table, and the marks' count -/

/-- A slot's mark, in the logical state the program stands beside
(whose marks are this memory's storages' through each table's storage
and size), is the number of CPUs holding the slot reserved, and is at
most one. -/
theorem c_reserved_count_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ a : Sys n, (∀ c, lmap.abs (s.cpu c) = lmap.proj (a.cpu c)) ∧
      (∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j) ∧
      ∀ x, a.g "resv" x = cpuSum s.cpu (fun c => (heldR (lmap.abs c)).count x) ∧ a.g "resv" x ≤ 1 := by
  obtain ⟨a, hi, hc, -, hv⟩ := c_beside_lend h
  refine ⟨a, hc, hv, fun x => ⟨?_, hi.rone x⟩⟩
  rw [hi.rcount x]
  exact (cpuSum_congr (fun c => by simp only [hc c, heldR_proj_lend])).symm


/-- While a storage's slot below its table's size names a file, the
file is not freed. -/
theorem named_live_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x) (t j : Nat)
    (ht : t ≤ NT) (h0 : s.g "stor" t ≠ 0) (hj : j < s.g "cap" t) (hj' : j < 1024)
    (hs : s.g "pslot" (s.g "stor" t * 1024 + j) = x) : 1 ≤ s.g "fcnt" x := by
  obtain ⟨a, ci, hc⟩ := c_open_file_count_lend h
  have e := hc x hx
  have hsl : a.g "slot" (t * 1024 + j) = x := by
    rw [ci.view "slot" "pslot" (Or.inl ⟨rfl, rfl⟩) t j hj']
    simp [viewAt, h0, hj, hs]
  have hb : t * 1024 + j < SB := by
    have e3 : NT = 3 := rfl
    have e4 : SB = 4096 := rfl
    omega
  have := countBelow_pos a.g "slot" x SB _ hb hsl
  omega

/-- The last put closes the table alone: while a CPU closes it (with no
lock), no other CPU holds a share of it, has a stake in it (its lock, a
copy into it, its allocation), or can take it from the mailbox. -/
theorem teardown_alone_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (lmap.abs (s.cpu c))) (et : (s.cpu c).l "fdt" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldT (lmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (lmap.abs (s.cpu c')) t := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside_lend h
  rw [hc c, tearing_proj_lend] at ht
  have et' : (a.cpu c).l "fdt" = t := by rw [← loc_of_lend (hc c) "fdt" (by decide)]; exact et
  have hst : stake (a.cpu c) t := by rw [← et']; exact stake_tear ht
  have h1 : 1 ≤ t := (hi.stake_live c hst).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.tcount t h1
  have hb : s.g "box" 0 = a.g "box" 0 := ho "box" (by decide) (by simp [isL]) (by simp [isP]) 0
  refine ⟨fun hb' => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hb] at hb'; simp [hb'] at e; omega
  · rw [hc c', heldT_proj_lend]
    have := cpuSum_ge a.cpu (fun c => (heldT c).count t) c'
    omega
  · rw [hc c', stake_proj_lend] at hs
    exact hi.excl c c' t (Ne.symm hne) hst hs

/-- Every file_get is of a file not freed: at the four gets (the copy,
the lookup, dup2, the call layer's lookup) the file is the one the slot
under the lock names. -/
theorem get_live_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : (lmap.abs (s.cpu c)).pc = 124 ∨ (lmap.abs (s.cpu c)).pc = 267 ∨
      (lmap.abs (s.cpu c)).pc = 387 ∨ (lmap.abs (s.cpu c)).pc = 767)
    (hf : (s.cpu c).l "f" ≠ 0) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside_lend h
  have hl := hi.loc c
  have hg := hi.glob c
  have ef : (s.cpu c).l "f" = (a.cpu c).l "f" := loc_of_lend (hc c) "f" (by decide)
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [ef, ho "fcnt" (by decide) (by simp [isL]) (by simp [isP])]
  rw [ef] at hf
  have e := hi.fcount ((a.cpu c).l "f") (by omega)
  have key : ∃ j, j < SB ∧ a.g "slot" j = (a.cpu c).l "f" := by
    rcases hp with hp | hp | hp | hp
    · exact ⟨_, by have := hl.bSrc; have := hl.iCp2 (by omega); unfold SB FDMAX; unfold NT at *; omega,
        hg.cpSrc (by omega)⟩
    · exact ⟨_, by have := hl.bFdt; have := hl.fdLu (by omega); unfold SB FDMAX; unfold NT at *; omega,
        hg.luF (by omega)⟩
    · exact ⟨_, by have := hl.bFdt; have := (hl.fdDp (by omega)).1; unfold SB FDMAX; unfold NT at *; omega,
        hg.dpF (by omega)⟩
    · exact ⟨_, by have := hl.bFdt; have := hl.fdLu (by omega); unfold SB FDMAX; unfold NT at *; omega,
        hg.luF (by omega)⟩
  obtain ⟨j, hj, hs⟩ := key
  have := countBelow_pos a.g "slot" _ SB j hj hs
  omega

-- The hand-off bodies' longer name lists make the `decide`s of the
-- section's words slower than under the lending bodies.
set_option maxHeartbeats 400000 in
/-- A reserved slot is not handed out again: fd_install's store of a
file and each fd_reserve's store of the mark (the slot `i`), and
fd_dup2's store of a file (the slot `newfd`), are to a slot whose
mark, in the storage the section loaded, is clear. -/
theorem handout_unreserved_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) :
    (((lmap.abs (s.cpu c)).pc = 190 ∨ (lmap.abs (s.cpu c)).pc = 804 ∨
        (lmap.abs (s.cpu c)).pc = 485 ∨ (lmap.abs (s.cpu c)).pc = 973 ∨
        (lmap.abs (s.cpu c)).pc = 1045 ∨ (lmap.abs (s.cpu c)).pc = 559) →
      s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "i") = 0) ∧
    ((lmap.abs (s.cpu c)).pc = 388 →
      s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "newfd") = 0) := by
  obtain ⟨a, hi, hc, ho, hv⟩ := c_beside_lend h
  have hl := hi.loc c
  have hg := hi.glob c
  have hq : ∀ q, (lmap.abs (s.cpu c)).pc = q → (a.cpu c).pc = q := fun q e => by
    rw [hc c] at e; exact e
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hp' : (a.cpu c).pc = 190 ∨ (a.cpu c).pc = 804 ∨ (a.cpu c).pc = 485 ∨ (a.cpu c).pc = 973 ∨
        (a.cpu c).pc = 1045 ∨ (a.cpu c).pc = 559 := by
      rcases hp with e | e | e | e | e | e <;> simp [hq _ e]
    rw [sec_word_lend (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "i") (by decide) (hg.slF (by omega))
      (hl.slNZ (by omega)) (by rw [hg.capF (by omega)]; exact hl.iLtN (by omega))
      (by have := hl.iLtN (by omega); have := hl.nV (by omega); omega)]
    rcases hp' with e | e | e | e | e | e
    · exact hg.inRZ (by omega)
    · exact hg.inRZ (by omega)
    · exact hg.r1RZ (by omega)
    · exact hg.r1RZ (by omega)
    · exact hg.r1RZ (by omega)
    · exact hg.r2RZ (by omega)
  · have e := hq _ hp
    clear hp hq
    rw [sec_word_lend (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "newfd") (by decide) (hg.slF (by omega))
      (hl.slNZ (by omega)) (by rw [hg.capF (by omega)]; exact hl.newLtN (by omega))
      (by have := hl.newLtN (by omega); have := hl.nV (by omega); omega)]
    exact hg.dpRZ (by omega)

/-- A reserved slot is not seen by a get: a lookup's load of a slot
whose mark is set, in the storage the section loaded, reads no file,
so nothing is got. -/
theorem reserved_unseen_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : (lmap.abs (s.cpu c)).pc = 266 ∨ (lmap.abs (s.cpu c)).pc = 267 ∨
      (lmap.abs (s.cpu c)).pc = 766 ∨ (lmap.abs (s.cpu c)).pc = 767)
    (hr : s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "fd") ≠ 0) : (s.cpu c).l "f" = 0 := by
  obtain ⟨a, hi, hc, ho, hv⟩ := c_beside_lend h
  have hl := hi.loc c
  have hg := hi.glob c
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [sec_word_lend (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "fd") (by decide) (hg.slF (by omega))
    (hl.slNZ (by omega)) (by rw [hg.capF (by omega)]; exact hl.fdLtN (by omega))
    (by have := hl.fdLtN (by omega); have := hl.nV (by omega); omega)] at hr
  rw [loc_of_lend (hc c) "f" (by decide), ← hg.luF (by omega)]
  exact hi.rempty _ hr

/-! ## The size's read

fd_size reads the table's size inside a section of its lock
(files/fdg.lean, `size`), and a growth stores the size inside one
too: so a growth on another CPU is wholly before the answer's section
or wholly after it, and the answer is the size the table has from the
load to the release. -/

/-- fd_size's answer, at its release: the table's size in memory at
that instant, FD_SMALL or FD_MAX, of a table with a storage, while the
caller holds the table's lock. -/
theorem size_read_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : (lmap.abs (s.cpu c)).pc = 1247) :
    (s.cpu c).l "r" = s.g "cap" ((s.cpu c).l "fdt") ∧
      ((s.cpu c).l "r" = 64 ∨ (s.cpu c).l "r" = 1024) ∧ s.g "stor" ((s.cpu c).l "fdt") ≠ 0 ∧
      s.g "owner" ((s.cpu c).l "fdt") = (s.cpu c).id + 1 := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside_lend h
  have hq : (a.cpu c).pc = 1247 := by rw [hc c] at hp; exact hp
  have hl := hi.loc c
  have hg := hi.glob c
  have hh : holdsL (a.cpu c) := hold_hSz (by unfold hSz; omega)
  have el := hl.lSz (by omega)
  obtain ⟨hsz, hnz⟩ := hi.hold_init c hh el
  have er := hg.szR hq
  have eid : (s.cpu c).id = (a.cpu c).id := by
    have := congrArg Cpu.id (hc c); simpa [RMap.abs, RMap.proj] using this
  rw [loc_of_lend (hc c) "r" (by decide), loc_of_lend (hc c) "fdt" (by decide), ho "cap" (by decide) (by simp [isL]) not_isP_cap,
    ho "stor" (by decide) (by simp [isL]) not_isP_stor, ho "owner" (by decide) (by simp [isL]) (by simp [isP]), eid]
  refine ⟨er.symm, by rw [← er]; exact hsz, hnz, ?_⟩
  rw [← el]
  exact hg.holds hh

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Fdg.c_table_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_table_count_lend
/-- info: 'Files.Fdg.c_open_file_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_open_file_count_lend
/-- info: 'Files.Fdg.freed_unnamed_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed_lend
/-- info: 'Files.Fdg.reserved_alone_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_alone_lend
/-- info: 'Files.Fdg.c_reserved_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_reserved_count_lend
/-- info: 'Files.Fdg.named_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_live_lend
/-- info: 'Files.Fdg.teardown_alone_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone_lend
/-- info: 'Files.Fdg.get_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live_lend
/-- info: 'Files.Fdg.handout_unreserved_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handout_unreserved_lend
/-- info: 'Files.Fdg.reserved_unseen_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_unseen_lend
/-- info: 'Files.Fdg.size_read_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size_read_lend

end Files.Fdg
