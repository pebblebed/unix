-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_lend
import files.calls_fdg_ci

/-!
# files/calls_fdg_inv_lend.lean

The descriptor calls joined to the growing table, with the HAND-OFF
acquire and release inlined (PEB-1099, S4b; at the hand-off bodies since PEB-1144):
files/calls_fdg_inv.lean's nine theorems, which are of the previous
bodies' program (`progR`), stated of files/calls_fdg_lend.lean's
`progLend`. That file's refinement of `progLend` to the joined
program over the lock's specification (`refines_lend`, by the
hand-off bodies' contract) is composed with files/calls_fdg_sim.lean's
simulation of that program onto the table's (`joined_lend`), and so
`progLend`'s states stand beside states of the logical program
(`beside_lend`: files/calls_fdg_ci.lean's `CJ` of the composed map
`ml`). Every theorem of files/calls_fdg_ci.lean is then of
`progLend`'s states; they are stated here in
files/calls_fdg_inv.lean's statements, with `ml` for its `mc`.

This module reaches both pairs of bodies, and is named for it in
tools/sealcheck.allow (kind carry). The hand-off ones it reaches
through files/calls_fdg_lend.lean. The previous ones it reaches only
because files/calls_fdg_ci.lean, whose theorems of the joined
program over the lock's SPECIFICATION are what is composed here,
stands on files/calls_fdg_tab.lean, which takes its kept words from
files/fdg_cinv.lean. Nothing of the previous bodies is used or
stated: no theorem here names `progR`, `acquire` or `release`, and
none is new of them.

Not stated here: that `progLend` is the joined test written with
the hand-off bodies (the switching piece's, PEB-1099, S5; see
files/calls_fdg_lend.lean). Sequential consistency only: the x86-TSO
theorems (files/calls_fdg_tso.lean) are of the previous bodies
(PEB-1125, part 2).
-/

set_option warningAsError true

namespace Files.CallsFdgL
open Model Concurrency.Adaptive.Spec
open Files.Fdg (progP heldF heldR SB)
open Files.CallsFdg (m prog markStores holdsHf holdsAB CJ)

variable {n : Nat}

/-! ## The composed map -/

/-- From `progLend` to the table's program (`progP`): the hand-off
contract's pc map, then the join's; the join's words and locals. -/
def ml : RMap := { keepW := m.keepW, keepL := m.keepL, φ := fun p => m.φ (lmap.φ p) }

/-- No word the join keeps is the lock's own, the hand-off bodies'
among them. -/
theorem gate2Words_out : ∀ w ∈ gate2Words, m.keepW w = false := by decide
/-- No local the join keeps is the lock's own. -/
theorem gate2Locals_out : ∀ x ∈ gate2Locals, m.keepL x = false := by decide

/-- The join's words are kept by the hand-off contract's map. -/
theorem keepW_sub_lend {w : String} (h : m.keepW w = true) : lmap.keepW w = true := by
  cases hw : lmap.keepW w
  · have hc : gate2Words.contains w = true := by
      have : (!gate2Words.contains w) = false := hw
      simpa using this
    have := gate2Words_out w (by simpa using hc)
    rw [h] at this; cases this
  · rfl

/-- The join's locals are kept by the hand-off contract's map. -/
theorem keepL_sub_lend {x : String} (h : m.keepL x = true) : lmap.keepL x = true := by
  cases hx : lmap.keepL x
  · have hc : gate2Locals.contains x = true := by
      have : (!gate2Locals.contains x) = false := hx
      simpa using this
    have := gate2Locals_out x (by simpa using hc)
    rw [h] at this; cases this
  · rfl

/-- The contract's relation, seen through the join's map, is `ml`'s. -/
theorem absS_comp_lend {s s' : Sys n} (he : lmap.absS s = lmap.projS s') : ml.absS s = m.absS s' := by
  refine Sys.ext' ?_ ?_ ?_
  · funext w i
    simp only [RMap.absS, RMap.store, ml]
    split
    · next hw => exact refines_word lmap he (keepW_sub_lend hw) i
    · rfl
  · funext c
    have hl : ∀ x, ml.locals (s.cpu c).l x = m.locals (s'.cpu c).l x := by
      intro x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, ml, hx, ite_true]
        exact refines_local lmap he c (keepL_sub_lend hx)
      · simp [RMap.locals, ml, hx]
    refine Cpu.ext' ?_ ?_ (funext hl)
    · show m.φ (lmap.φ (s.cpu c).pc) = m.φ (s'.cpu c).pc
      rw [refines_pc lmap he c]
    · exact (rel_id lmap he c).symm
  · funext t
    have e := rel_ctx lmap he t
    have hpc : lmap.φ (s.ctx t).pc = (s'.ctx t).pc := by
      have := congrArg Ctxt.pc e; simpa [RMap.absT, RMap.projT] using this
    have hl : ∀ x, lmap.keepL x = true → (s.ctx t).l x = (s'.ctx t).l x := by
      intro x hx
      have := congrArg (fun q => q.l x) e
      simpa [RMap.absT, RMap.projT, RMap.locals, hx] using this
    simp only [RMap.absS, RMap.absT, ml]
    congr 1
    · rw [hpc]
    · funext x
      by_cases hx : m.keepL x = true
      · simp only [RMap.locals, hx, ite_true]
        exact hl x (keepL_sub_lend hx)
      · simp [RMap.locals, hx]

/-- A CPU of `progLend`, read in the table's program, is the related
CPU of `prog` read there. -/
theorem abs_comp_lend {s s' : Sys n} (he : lmap.absS s = lmap.projS s') (c : Fin n) :
    ml.abs (s.cpu c) = m.abs (s'.cpu c) :=
  congrFun (congrArg Sys.cpu (absS_comp_lend he)) c

/-! ## The relation -/

/-- Every state the joined program with the hand-off bodies reaches
is, through the composed map, a state the table's program reaches. -/
theorem joined_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ a, Reach progP (init n) a ∧ ml.absS s = m.projS a := by
  obtain ⟨s', hr, he⟩ := refines_lend h
  obtain ⟨a, ha, he'⟩ := CallsFdg.joined hr
  exact ⟨a, ha, (absS_comp_lend he).trans he'⟩

/-- Every state `progLend` reaches stands beside a state of the
logical program, through the composed map. -/
theorem beside_lend {s : Sys n} (h : Reach progLend (init n) s) : ∃ a : Sys n, CJ ml s a := by
  obtain ⟨aP, hr, he⟩ := joined_lend h
  refine CallsFdg.cj_of (M := ml) rfl rfl hr (fun w i hw => ?_)
    (fun c => congrFun (congrArg Sys.cpu he) c)
  have := congrFun (congrFun (congrArg Sys.g he) w) i
  have hw' : m.keepW w = true := hw
  simpa [RMap.absS, RMap.projS, RMap.store, ml, hw'] using this

/-! ## The theorems, of `progLend` -/

/-- `CallsFdg.open_file_count_j` of `progLend`. -/
theorem open_file_count_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ a : Sys n, CJ ml s a ∧ ∀ x, 1 ≤ x → s.g "fcnt" x =
      countBelow a.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (ml.abs c)).count x) := by
  obtain ⟨a, j⟩ := beside_lend h
  exact ⟨a, j, CallsFdg.open_file_count_j j⟩

/-- `CallsFdg.freed_unnamed_j` of `progLend`: no CPU holds a file
whose count is zero, inside a call or out. -/
theorem freed_unheld_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) (c : Fin n) : x ∉ heldF (ml.abs (s.cpu c)) := by
  obtain ⟨a, j⟩ := beside_lend h
  exact (CallsFdg.freed_unnamed_j j x hx hz).2 c

/-- `CallsFdg.call_holds_j` of `progLend`. -/
theorem call_holds_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : ml.φ (s.cpu c).pc = 733) : heldF (ml.abs (s.cpu c)) = [(s.cpu c).l "f"] := by
  obtain ⟨a, j⟩ := beside_lend h
  exact CallsFdg.call_holds_j j c hp

/-- `CallsFdg.call_file_j` of `progLend`. -/
theorem call_file_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : 733 ≤ ml.φ (s.cpu c).pc ∧ ml.φ (s.cpu c).pc ≤ 738) : (s.cpu c).l "f" ≠ 0 := by
  obtain ⟨a, j⟩ := beside_lend h
  exact CallsFdg.call_file_j j c hp

/-- `CallsFdg.call_live_j` of `progLend`: the file a call holds is
not freed under it. -/
theorem call_live_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : ml.φ (s.cpu c).pc = 733) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨a, j⟩ := beside_lend h
  exact CallsFdg.call_live_j j c hp

/-- `CallsFdg.resv_own_at_j` of `progLend`: fd_commit's and
fd_unreserve's stores are to a slot below FD_MAX whose mark, the
table's storage's word, is set. -/
theorem resv_own_at_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : ml.φ (s.cpu c).pc ∈ markStores) :
    (s.cpu c).l "fd" < 1024 ∧
    s.g "prsv" (s.g "stor" ((s.cpu c).l "fdt") * 1024 + (s.cpu c).l "fd") = 1 ∧
    ∃ a : Sys n, CJ ml s a ∧
      1 ≤ (heldR (a.cpu c)).count ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ∧
      ∀ c', c' ≠ c → (s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd" ∉ heldR (a.cpu c') := by
  obtain ⟨a, j⟩ := beside_lend h
  obtain ⟨h1, -, h3, h4, h5⟩ := CallsFdg.resv_own_at_j j c hp
  exact ⟨h1, h3, a, j, h4, h5⟩

/-- `CallsFdg.call_holds_hf_j` of `progLend`. -/
theorem call_holds_hf_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : holdsHf (ml.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "hf" ∈ heldF (ml.abs (s.cpu c)) ∧ (s.cpu c).l "hf" ≠ 0 ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "hf") := by
  obtain ⟨a, j⟩ := beside_lend h
  exact CallsFdg.call_holds_hf_j j c hp

/-- `CallsFdg.call_holds_ab_j` of `progLend`. -/
theorem call_holds_ab_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hp : holdsAB (ml.φ (s.cpu c).pc) = true) :
    (s.cpu c).l "fa" ∈ heldF (ml.abs (s.cpu c)) ∧ (s.cpu c).l "fb" ∈ heldF (ml.abs (s.cpu c)) ∧
      1 ≤ s.g "fcnt" ((s.cpu c).l "fa") ∧ 1 ≤ s.g "fcnt" ((s.cpu c).l "fb") := by
  obtain ⟨a, j⟩ := beside_lend h
  exact CallsFdg.call_holds_ab_j j c hp

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.CallsFdgL.beside_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beside_lend
/-- info: 'Files.CallsFdgL.open_file_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count_lend
/-- info: 'Files.CallsFdgL.call_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_live_lend
/-- info: 'Files.CallsFdgL.resv_own_at_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resv_own_at_lend

end Files.CallsFdgL
