-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_inv_tab
import files.calls_fdg_ci

/-!
# files/calls_fdg_inv.lean

The descriptor calls joined to the growing table, with the lock's
real bodies (PLAN.md, c26b; over files/fdg.lean):
files/calls_fdg_inv_tab.lean's refinement of `progR`
to the joined program over the lock's specification, composed with
files/calls_fdg_sim.lean's simulation of that program onto the
table's (`joined`), and so beside a state of the logical program
(`beside`: files/calls_fdg_ci.lean's `CJ` of the composed map `mc`).
Every theorem of files/calls_fdg_ci.lean is then of `progR`'s states,
the program the C was until the lending switch (PEB-1099;
files/calls_fdg_inv_lend.lean has the kernel's lock); they are stated
here, each the reading of the
one named.

What differs from the statements over a table of one fixed size is
what differs in files/calls_fdg_ci.lean's: the slots are the logical
state's, this memory's storages' words through each table's storage
and size.
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model
open Files.Fdg (progP heldF heldR SB)
open Files.CallsFdg (m prog markStores holdsHf holdsAB CJ)

variable {n : Nat}

/-! ## The composed map -/

/-- From `progR` to the table's program (`progP`): `rc`'s pc map, then
the join's; the join's words and locals. -/
def mc : RMap := { keepW := m.keepW, keepL := m.keepL, φ := fun p => m.φ (rc.φ p) }

/-- the join's words are not the lock's private ones. -/
theorem keepW_sub {w : String} (h : m.keepW w = true) : rc.keepW w = true := by
  cases hw : rc.keepW w
  · simp only [rc, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [m, Fdg.rmap] at h
  · rfl

/-- the join's locals are not the lock's private ones. -/
theorem keepL_sub {x : String} (h : m.keepL x = true) : rc.keepL x = true := by
  cases hx : rc.keepL x
  · simp only [rc, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [m, Fdg.rmap] at h
  · rfl

/-- `rc`'s relation, seen through the join's map, is `mc`'s. -/
theorem absS_comp {s s' : Sys n} (he : rc.absS s = rc.projS s') : mc.absS s = m.absS s' := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i
    simp only [RMap.absS, RMap.store, mc]
    split
    · next hw => exact refines_word rc he (keepW_sub hw) i
    · rfl
  · funext c
    have hl : ∀ x, mc.locals (s.cpu c).l x = m.locals (s'.cpu c).l x := by
      intro x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, mc, hx, ite_true]
        exact refines_local rc he c (keepL_sub hx)
      · simp [RMap.locals, mc, hx]
    refine Cpu.ext' ?_ ?_ (funext hl)
    · show m.φ (rc.φ (s.cpu c).pc) = m.φ (s'.cpu c).pc
      rw [refines_pc rc he c]
    · exact (rel_id rc he c).symm
  · funext t
    have e := rel_ctx rc he t
    have hpc : rc.φ (s.ctx t).pc = (s'.ctx t).pc := by
      have := congrArg Ctxt.pc e; simpa [RMap.absT, RMap.projT] using this
    have hl : ∀ x, rc.keepL x = true → (s.ctx t).l x = (s'.ctx t).l x := by
      intro x hx
      have := congrArg (fun q => q.l x) e
      simpa [RMap.absT, RMap.projT, RMap.locals, hx] using this
    simp only [RMap.absS, RMap.absT, mc]
    congr 1
    · rw [hpc]
    · funext x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, hx, ite_true]
        exact hl x (keepL_sub hx)
      · simp [RMap.locals, hx]

/-- A CPU of `progR`, read in the table's program, is the related CPU of
`prog` read there. -/
theorem abs_comp {s s' : Sys n} (he : rc.absS s = rc.projS s') (c : Fin n) :
    mc.abs (s.cpu c) = m.abs (s'.cpu c) :=
  congrFun (congrArg Sys.cpu (absS_comp he)) c

/-! ## The relation -/

/-- Every state `progR` reaches is, through `rc`, a state `prog`
reaches. -/
theorem refines {s : Sys n} (h : Reach progR (init n) s) :
    ∃ s', Reach prog (init n) s' ∧ rc.absS s = rc.projS s' :=
  Reach_refines rc respects_ok sim_ok phi0 h

/-- Every state the joined program with the lock's real bodies
reaches is, through the composed map, a state the table's program
reaches. -/
theorem joined {s : Sys n} (h : Reach progR (init n) s) :
    ∃ a, Reach progP (init n) a ∧ mc.absS s = m.projS a := by
  obtain ⟨s', hr, he⟩ := refines h
  obtain ⟨a, ha, he'⟩ := CallsFdg.joined hr
  exact ⟨a, ha, (absS_comp he).trans he'⟩

/-- Every state `progR` reaches stands beside a state of the logical
program, through the composed map. -/
theorem beside {s : Sys n} (h : Reach progR (init n) s) : ∃ a : Sys n, CJ mc s a := by
  obtain ⟨aP, hr, he⟩ := joined h
  refine CallsFdg.cj_of (M := mc) rfl rfl hr (fun w i hw => ?_)
    (fun c => congrFun (congrArg Sys.cpu he) c)
  have := congrFun (congrFun (congrArg Sys.g he) w) i
  have hw' : m.keepW w = true := hw
  simpa [RMap.absS, RMap.projS, RMap.store, mc, hw'] using this

/-! ## The theorems, of `progR` -/

/-- `CallsFdg.open_file_count_j` of `progR`. -/
theorem open_file_count {s : Sys n} (h : Reach progR (init n) s) :
    ∃ a : Sys n, CJ mc s a ∧ ∀ x, 1 ≤ x → s.g "fcnt" x =
      countBelow a.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (mc.abs c)).count x) := by
  obtain ⟨a, j⟩ := beside h
  exact ⟨a, j, CallsFdg.open_file_count_j j⟩

/-- `CallsFdg.freed_unnamed_j` of `progR`: no CPU holds a file whose
count is zero, inside a call or out. -/
theorem freed_unheld {s : Sys n} (h : Reach progR (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) (c : Fin n) : x ∉ heldF (mc.abs (s.cpu c)) := by
  obtain ⟨a, j⟩ := beside h
  exact (CallsFdg.freed_unnamed_j j x hx hz).2 c

/-- `CallsFdg.call_holds_j` of `progR`. -/
theorem call_holds {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : mc.φ (s.cpu c).pc = 733) : heldF (mc.abs (s.cpu c)) = [(s.cpu c).l "f"] := by
  obtain ⟨a, j⟩ := beside h
  exact CallsFdg.call_holds_j j c hp

/-- `CallsFdg.call_file_j` of `progR`. -/
theorem call_file {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : 733 ≤ mc.φ (s.cpu c).pc ∧ mc.φ (s.cpu c).pc ≤ 738) : (s.cpu c).l "f" ≠ 0 := by
  obtain ⟨a, j⟩ := beside h
  exact CallsFdg.call_file_j j c hp

/-- `CallsFdg.call_live_j` of `progR`: the file a call holds is not
freed under it. -/
theorem call_live {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : mc.φ (s.cpu c).pc = 733) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨a, j⟩ := beside h
  exact CallsFdg.call_live_j j c hp

/-- `CallsFdg.resv_own_at_j` of `progR`: fd_commit's and
fd_unreserve's stores are to a slot below FD_MAX whose mark, the
table's storage's word, is set. -/
theorem resv_own_at {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : mc.φ (s.cpu c).pc ∈ markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    s.g "prsv" (s.g "stor" ((s.cpu c).l "fdt") * 1024 + (s.cpu c).l "fd") = 1 ∧
    ∃ a : Sys n, CJ mc s a ∧
      1 ≤ (heldR (a.cpu c)).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
      ∀ c', c' ≠ c → (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ heldR (a.cpu c') := by
  obtain ⟨a, j⟩ := beside h
  obtain ⟨h1, -, h3, h4, h5⟩ := CallsFdg.resv_own_at_j j c hp
  exact ⟨h1, h3, a, j, h4, h5⟩

/-- `CallsFdg.call_holds_hf_j` of `progR`. -/
theorem call_holds_hf {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : holdsHf (mc.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ heldF (mc.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") := by
  obtain ⟨a, j⟩ := beside h
  exact CallsFdg.call_holds_hf_j j c hp

/-- `CallsFdg.call_holds_ab_j` of `progR`. -/
theorem call_holds_ab {s : Sys n} (h : Reach progR (init n) s) (c : Fin n)
    (hp : holdsAB (mc.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ heldF (mc.abs (s.cpu c)) ∧ (s.cpu c).l "fb" ∈ heldF (mc.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") := by
  obtain ⟨a, j⟩ := beside h
  exact CallsFdg.call_holds_ab_j j c hp

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdgC.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines
/-- info: 'Files.CallsFdgC.beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beside
/-- info: 'Files.CallsFdgC.call_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live
/-- info: 'Files.CallsFdgC.resv_own_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at

end Files.CallsFdgC
