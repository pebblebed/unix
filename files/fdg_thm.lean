-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso

/-!
# files/fdg_thm.lean

What Guarantees.lean cites of the descriptor table, read off the
growing table's program with the lock's real bodies, `progC`, the
text files/fd.c is emitted from (PLAN.md, c26b and c26c: a table of
one fixed size's theorems, carried to files/fdg.lean).

Each is of a state `progC` reaches, through files/fdg_cinv.lean's
`refines` and files/fdg_vinv.lean's `sim` (`c_beside`): the state
stands beside a state of the logical program, where the invariant
is, with each CPU at the mapped place holding what the logical CPU
holds, and each table's slot, flag and mark the word of its storage
below its size.

* `freed_unnamed`: a file whose count is 0 is in no slot of the
  logical state (and so in no storage's word below its table's size,
  `Foot.CI.view`) and in no CPU's hands;
* `named_live`: a storage's slot below its table's size that names
  a file keeps the file's count from 0;
* a reserved slot names no file: files/fdg_cinv.lean's
  `c_reserved_empty`, of the storage's own words, cited as it is;
* `reserved_alone`: a slot a CPU holds reserved is held by no other
  CPU and once by its holder, and its mark is set in the logical
  state, whose CPUs hold what this program's hold;
* `c_reserved_count`: a slot's mark is the number of CPUs holding it
  reserved, at most one, in the logical state;
* `teardown_alone`: the last put frees its table alone;
* `get_live`: each of the four gets (the copy's, the lookups', the
  dup2's) is of a file not freed;
* `handout_unreserved`: a file goes only to a slot whose mark, the
  word of the storage the section loaded, is clear, and a reserve
  marks only a clear one;
* `reserved_unseen`: a lookup that loads a reserved slot sees no
  file;
* `size_read`, `size_read_tso`, `size_unpending_tso`: fd_size's
  answer (select's cut, files/calls.c) is the size the table has at
  the release, FD_SMALL or FD_MAX, of a table with a storage, while
  the caller holds its lock; under x86-TSO the same of the view, and
  no other CPU has a store to the table's size or storage pending.
  A growth on another CPU is either all before the answer's section
  or all after it, the size changing only under the lock.

What differs from the fixed table's statements: a slot and a mark
are words of a storage here, so `freed_unnamed` and `reserved_alone`
say them of the logical state the program stands beside (the
storage's words through the table's storage and size); `named_live`
of the storage's word below the size; `handout_unreserved` and
`reserved_unseen` of the word the C loads or stores, `sl[i]` with
`sl` the storage its section loaded. `get_live` has a fourth get,
the call layer's lookup in the test's thirteenth operation, which
the fixed table's statement left out.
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

/-! ## A state beside the logical one -/

theorem tearing_proj (c : Cpu) : tearing (rmap.proj c) ↔ tearing c := Iff.rfl
theorem stake_proj (c : Cpu) (t : Nat) : stake (rmap.proj c) t ↔ stake c t := Iff.rfl

/-- Every state `progC` reaches stands beside a state of the logical
program: each CPU the logical one through the map, every word kept
that is not a storage's the same, and each table's slot, flag and mark
the word of its storage below its size. -/
theorem c_beside {s : Sys n} (h : Reach progC (init n) s) :
    ∃ a : Sys n, Inv a ∧ (∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) ∧
      (∀ w, rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = a.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j := by
  obtain ⟨sP, hr, hw, hcp⟩ := refines h
  obtain ⟨sA, ra, -, hcpu, -, r⟩ := sim hr
  refine ⟨sA, inv_reach ra, fun c => by rw [hcp c, hcpu], fun w hk hp i => ?_,
    fun lw pw hc t j hj => ?_⟩
  · rw [hw w i hk]
    refine r.oth w (fun hl => ?_) hp i
    rcases hl with e | e | e <;> (rw [e] at hk; exact absurd hk (by decide))
  · rw [r.view lw pw hc t j hj]
    have e1 : rmap.keepW pw = true := by
      rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- A kept local is the logical CPU's. -/
theorem loc_of {c c' : Cpu} (e : rmap.abs c = rmap.proj c') (x : String) (hx : rmap.keepL x = true) :
    c.l x = c'.l x := by
  have := congrArg (fun q => q.l x) e
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

/-- A section's word as the C names it, `sl[x]` with `sl` the storage
the section loaded, is the logical state's word of the table at `x`. -/
theorem sec_word {s a : Sys n} {c : Fin n} (hc : rmap.abs (s.cpu c) = rmap.proj (a.cpu c))
    (ho : ∀ w, rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = a.g w i)
    (hv : ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j)
    {lw pw : String} (hch : chan lw pw) {x : String} (hx : rmap.keepL x = true)
    (hsl : a.g "stor" ((a.cpu c).l "fdt") = (a.cpu c).l "sl") (hnz : (a.cpu c).l "sl" ≠ 0)
    (hlt : (a.cpu c).l x < a.g "cap" ((a.cpu c).l "fdt")) (h1k : (a.cpu c).l x < 1024) :
    s.g pw ((s.cpu c).l "sl" * 1024 + (s.cpu c).l x) =
      a.g lw ((a.cpu c).l "fdt" * 1024 + (a.cpu c).l x) := by
  rw [loc_of hc "sl" rfl, loc_of hc x hx, hv lw pw hch _ _ h1k]
  unfold viewAt
  rw [ho "stor" (by decide) not_isP_stor, ho "cap" (by decide) not_isP_cap, hsl]
  simp [hnz, hlt]

/-! ## The other five, of the growing table, and the marks' count -/

/-- A slot's mark, in the logical state the program stands beside
(whose marks are this memory's storages' through each table's storage
and size), is the number of CPUs holding the slot reserved, and is at
most one. -/
theorem c_reserved_count {s : Sys n} (h : Reach progC (init n) s) :
    ∃ a : Sys n, (∀ c, rmap.abs (s.cpu c) = rmap.proj (a.cpu c)) ∧
      (∀ lw pw, chan lw pw → ∀ t j, j < 1024 → a.g lw (t * 1024 + j) = viewAt s.g pw t j) ∧
      ∀ x, a.g "resv" x = cpuSum s.cpu (fun c => (heldR (rmap.abs c)).count x) ∧ a.g "resv" x ≤ 1 := by
  obtain ⟨a, hi, hc, -, hv⟩ := c_beside h
  refine ⟨a, hc, hv, fun x => ⟨?_, hi.rone x⟩⟩
  rw [hi.rcount x]
  exact (cpuSum_congr (fun c => by simp only [hc c, heldR_proj])).symm


/-- While a storage's slot below its table's size names a file, the
file is not freed. -/
theorem named_live {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (t j : Nat)
    (ht : t ≤ NT) (h0 : s.g "stor" t ≠ 0) (hj : j < s.g "cap" t) (hj' : j < 1024)
    (hs : s.g "pslot" (s.g "stor" t * 1024 + j) = x) : 1 ≤ s.g "fcnt" x := by
  obtain ⟨a, ci, hc⟩ := c_open_file_count h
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
theorem teardown_alone {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (s.cpu c))) (et : (s.cpu c).l "fdt" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldT (rmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (s.cpu c')) t := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside h
  rw [hc c, tearing_proj] at ht
  have et' : (a.cpu c).l "fdt" = t := by rw [← loc_of (hc c) "fdt" rfl]; exact et
  have hst : stake (a.cpu c) t := by rw [← et']; exact stake_tear ht
  have h1 : 1 ≤ t := (hi.stake_live c hst).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.tcount t h1
  have hb : s.g "box" 0 = a.g "box" 0 := ho "box" (by decide) (by simp [isP]) 0
  refine ⟨fun hb' => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hb] at hb'; simp [hb'] at e; omega
  · rw [hc c', heldT_proj]
    have := cpuSum_ge a.cpu (fun c => (heldT c).count t) c'
    omega
  · rw [hc c', stake_proj] at hs
    exact hi.excl c c' t (Ne.symm hne) hst hs

/-- Every file_get is of a file not freed: at the four gets (the copy,
the lookup, dup2, the call layer's lookup) the file is the one the slot
under the lock names. -/
theorem get_live {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 124 ∨ (rmap.abs (s.cpu c)).pc = 267 ∨
      (rmap.abs (s.cpu c)).pc = 387 ∨ (rmap.abs (s.cpu c)).pc = 767)
    (hf : (s.cpu c).l "f" ≠ 0) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside h
  have hl := hi.loc c
  have hg := hi.glob c
  have ef : (s.cpu c).l "f" = (a.cpu c).l "f" := loc_of (hc c) "f" rfl
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [ef, ho "fcnt" (by decide) (by simp [isP])]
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

/-- A reserved slot is not handed out again: fd_install's store of a
file and each fd_reserve's store of the mark (the slot `i`), and
fd_dup2's store of a file (the slot `newfd`), are to a slot whose
mark, in the storage the section loaded, is clear. -/
theorem handout_unreserved {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    (((rmap.abs (s.cpu c)).pc = 190 ∨ (rmap.abs (s.cpu c)).pc = 804 ∨
        (rmap.abs (s.cpu c)).pc = 485 ∨ (rmap.abs (s.cpu c)).pc = 973 ∨
        (rmap.abs (s.cpu c)).pc = 1045 ∨ (rmap.abs (s.cpu c)).pc = 559) →
      s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "i") = 0) ∧
    ((rmap.abs (s.cpu c)).pc = 388 →
      s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "newfd") = 0) := by
  obtain ⟨a, hi, hc, ho, hv⟩ := c_beside h
  have hl := hi.loc c
  have hg := hi.glob c
  have hq : ∀ q, (rmap.abs (s.cpu c)).pc = q → (a.cpu c).pc = q := fun q e => by
    rw [hc c] at e; exact e
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hp' : (a.cpu c).pc = 190 ∨ (a.cpu c).pc = 804 ∨ (a.cpu c).pc = 485 ∨ (a.cpu c).pc = 973 ∨
        (a.cpu c).pc = 1045 ∨ (a.cpu c).pc = 559 := by
      rcases hp with e | e | e | e | e | e <;> simp [hq _ e]
    rw [sec_word (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "i") rfl (hg.slF (by omega))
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
    rw [sec_word (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "newfd") rfl (hg.slF (by omega))
      (hl.slNZ (by omega)) (by rw [hg.capF (by omega)]; exact hl.newLtN (by omega))
      (by have := hl.newLtN (by omega); have := hl.nV (by omega); omega)]
    exact hg.dpRZ (by omega)

/-- A reserved slot is not seen by a get: a lookup's load of a slot
whose mark is set, in the storage the section loaded, reads no file,
so nothing is got. -/
theorem reserved_unseen {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 266 ∨ (rmap.abs (s.cpu c)).pc = 267 ∨
      (rmap.abs (s.cpu c)).pc = 766 ∨ (rmap.abs (s.cpu c)).pc = 767)
    (hr : s.g "prsv" ((s.cpu c).l "sl" * 1024 + (s.cpu c).l "fd") ≠ 0) : (s.cpu c).l "f" = 0 := by
  obtain ⟨a, hi, hc, ho, hv⟩ := c_beside h
  have hl := hi.loc c
  have hg := hi.glob c
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [sec_word (hc c) ho hv (Or.inr (Or.inr ⟨rfl, rfl⟩)) (x := "fd") rfl (hg.slF (by omega))
    (hl.slNZ (by omega)) (by rw [hg.capF (by omega)]; exact hl.fdLtN (by omega))
    (by have := hl.fdLtN (by omega); have := hl.nV (by omega); omega)] at hr
  rw [loc_of (hc c) "f" rfl, ← hg.luF (by omega)]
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
theorem size_read {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 1247) :
    (s.cpu c).l "r" = s.g "cap" ((s.cpu c).l "fdt") ∧
      ((s.cpu c).l "r" = 64 ∨ (s.cpu c).l "r" = 1024) ∧ s.g "stor" ((s.cpu c).l "fdt") ≠ 0 ∧
      s.g "owner" ((s.cpu c).l "fdt") = (s.cpu c).id + 1 := by
  obtain ⟨a, hi, hc, ho, -⟩ := c_beside h
  have hq : (a.cpu c).pc = 1247 := by rw [hc c] at hp; exact hp
  have hl := hi.loc c
  have hg := hi.glob c
  have hh : holdsL (a.cpu c) := hold_hSz (by unfold hSz; omega)
  have el := hl.lSz (by omega)
  obtain ⟨hsz, hnz⟩ := hi.hold_init c hh el
  have er := hg.szR hq
  have eid : (s.cpu c).id = (a.cpu c).id := by
    have := congrArg Cpu.id (hc c); simpa [RMap.abs, RMap.proj] using this
  rw [loc_of (hc c) "r" rfl, loc_of (hc c) "fdt" rfl, ho "cap" (by decide) not_isP_cap,
    ho "stor" (by decide) not_isP_stor, ho "owner" (by decide) (by simp [isP]), eid]
  refine ⟨er.symm, by rw [← er]; exact hsz, hnz, ?_⟩
  rw [← el]
  exact hg.holds hh

/-- The same under x86-TSO, of the view (the size with every pending
store applied). -/
theorem size_read_tso {X : SysT n} (h : ReachT progC (initT n) X) (c : Fin n)
    (hp : (rmap.abs (X.cpu c)).pc = 1247) :
    (X.cpu c).l "r" = X.view.g "cap" ((X.cpu c).l "fdt") ∧
      ((X.cpu c).l "r" = 64 ∨ (X.cpu c).l "r" = 1024) ∧ X.view.g "stor" ((X.cpu c).l "fdt") ≠ 0 :=
  let e := size_read (fdg_tso h) c hp
  ⟨e.1, e.2.1, e.2.2.1⟩

/-- And no other CPU has a store pending to that table's size or
storage: the view's size is the one every CPU reads. -/
theorem size_unpending_tso {X : SysT n} (h : ReachT progC (initT n) X) (c : Fin n)
    (hp : (rmap.abs (X.cpu c)).pc = 1247) (j : Fin n) (hj : j ≠ c)
    (e : String × Nat × Nat) (he : e ∈ X.buf j) (hn : e.1 = "stor" ∨ e.1 = "cap") :
    e.2.1 ≠ (X.cpu c).l "fdt" := by
  intro hx
  obtain ⟨a, ci⟩ := view_tso h
  have hq : (a.cpu c).pc = 1247 := by rw [ci.pc c]; exact hp
  have el := (ci.inv.loc c).lSz (by omega)
  refine (table_pending_tso h j e he hn).2 c (Ne.symm hj) (Or.inl (Or.inl ⟨?_, ?_⟩))
  · show T.inL (rmap.φ (X.cpu c).pc) = true
    rw [show rmap.φ (X.cpu c).pc = 1247 from hp]
    decide
  · show (X.cpu c).l "l" = e.2.1
    have e1 := ci.loc c "l" rfl
    have e2 := ci.loc c "fdt" rfl
    simp only [SysT.view_cpu] at e1 e2
    rw [hx, e1, e2, el]

/-- info: 'Files.Fdg.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Fdg.reserved_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_alone
/-- info: 'Files.Fdg.c_reserved_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_reserved_count
/-- info: 'Files.Fdg.named_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_live
/-- info: 'Files.Fdg.teardown_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone
/-- info: 'Files.Fdg.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.Fdg.handout_unreserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handout_unreserved
/-- info: 'Files.Fdg.reserved_unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_unseen
/-- info: 'Files.Fdg.size_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size_read
/-- info: 'Files.Fdg.size_read_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size_read_tso
/-- info: 'Files.Fdg.size_unpending_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size_unpending_tso

end Files.Fdg
