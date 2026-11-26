-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_tso_chk
import files.fdg_cinv

/-!
# files/fdg_tso_key.lean

Written by files/fdg_tso_regen.py; do not edit. The check of
files/fdg_tso_chk.lean (`insCheck`) run by the kernel over the
3211 instructions of `progC`, a hundred a chunk, down the list
with the pc map read from its trie (model/Trie.lean), and `key`,
the check at any pc.
-/

set_option warningAsError true

namespace Files.Fdg
open Model

/-- The check at one pc of the literal program. -/
def chkAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => insCheck rmap.φ p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_chkAt (lo n : Nat)
    (h : seqAll (fun p ins => insCheck rmap.φ p ins) lo ((progCL.drop lo).take n) = true) :
    (List.range' lo n).all chkAt = true :=
  all_range'_seq (L := progCL) (f := fun p ins => insCheck rmap.φ p ins)
    (fun p a hc => by simp only [chkAt, hc]) (fun p hc => by simp only [chkAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie
(fdg_cinv.lean's `rmap_eq`). -/
macro "chk_chunk" : tactic =>
  `(tactic| (refine all_chkAt _ _ ?_
             simp only [insCheck, chkWin, chkWinA, refsSt, chkWinN, nsBr, ntBr, pubSt, chkN2, n2Br,
               chkStor, chkP, chkT, chkRefs, rmap_eq]
             decide +kernel))

set_option maxRecDepth 100000 in
theorem tchk0 : (List.range' 0 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk1 : (List.range' 100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk2 : (List.range' 200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk3 : (List.range' 300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk4 : (List.range' 400 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk5 : (List.range' 500 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk6 : (List.range' 600 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk7 : (List.range' 700 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk8 : (List.range' 800 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk9 : (List.range' 900 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk10 : (List.range' 1000 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk11 : (List.range' 1100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk12 : (List.range' 1200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk13 : (List.range' 1300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk14 : (List.range' 1400 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk15 : (List.range' 1500 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk16 : (List.range' 1600 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk17 : (List.range' 1700 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk18 : (List.range' 1800 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk19 : (List.range' 1900 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk20 : (List.range' 2000 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk21 : (List.range' 2100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk22 : (List.range' 2200 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk23 : (List.range' 2300 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk24 : (List.range' 2400 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk25 : (List.range' 2500 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk26 : (List.range' 2600 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk27 : (List.range' 2700 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk28 : (List.range' 2800 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk29 : (List.range' 2900 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk30 : (List.range' 3000 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk31 : (List.range' 3100 100).all chkAt = true := by chk_chunk
set_option maxRecDepth 100000 in
theorem tchk32 : (List.range' 3200 11).all chkAt = true := by chk_chunk

set_option maxRecDepth 100000 in
theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) :
    insCheck rmap.φ pc ins = true := by
  rw [progC_eq] at hins
  have hp : pc < 3211 := by
    have := (List.getElem?_eq_some_iff.1 hins).1
    have e : progCL.length = 3211 := by decide +kernel
    omega
  have hmem : ∀ lo len, lo ≤ pc → pc < lo + len → pc ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  have hc : chkAt pc = true := by
    by_cases h0 : pc < 100
    · exact List.all_eq_true.1 tchk0 pc (hmem 0 100 (by omega) (by omega))
    by_cases h1 : pc < 200
    · exact List.all_eq_true.1 tchk1 pc (hmem 100 100 (by omega) (by omega))
    by_cases h2 : pc < 300
    · exact List.all_eq_true.1 tchk2 pc (hmem 200 100 (by omega) (by omega))
    by_cases h3 : pc < 400
    · exact List.all_eq_true.1 tchk3 pc (hmem 300 100 (by omega) (by omega))
    by_cases h4 : pc < 500
    · exact List.all_eq_true.1 tchk4 pc (hmem 400 100 (by omega) (by omega))
    by_cases h5 : pc < 600
    · exact List.all_eq_true.1 tchk5 pc (hmem 500 100 (by omega) (by omega))
    by_cases h6 : pc < 700
    · exact List.all_eq_true.1 tchk6 pc (hmem 600 100 (by omega) (by omega))
    by_cases h7 : pc < 800
    · exact List.all_eq_true.1 tchk7 pc (hmem 700 100 (by omega) (by omega))
    by_cases h8 : pc < 900
    · exact List.all_eq_true.1 tchk8 pc (hmem 800 100 (by omega) (by omega))
    by_cases h9 : pc < 1000
    · exact List.all_eq_true.1 tchk9 pc (hmem 900 100 (by omega) (by omega))
    by_cases h10 : pc < 1100
    · exact List.all_eq_true.1 tchk10 pc (hmem 1000 100 (by omega) (by omega))
    by_cases h11 : pc < 1200
    · exact List.all_eq_true.1 tchk11 pc (hmem 1100 100 (by omega) (by omega))
    by_cases h12 : pc < 1300
    · exact List.all_eq_true.1 tchk12 pc (hmem 1200 100 (by omega) (by omega))
    by_cases h13 : pc < 1400
    · exact List.all_eq_true.1 tchk13 pc (hmem 1300 100 (by omega) (by omega))
    by_cases h14 : pc < 1500
    · exact List.all_eq_true.1 tchk14 pc (hmem 1400 100 (by omega) (by omega))
    by_cases h15 : pc < 1600
    · exact List.all_eq_true.1 tchk15 pc (hmem 1500 100 (by omega) (by omega))
    by_cases h16 : pc < 1700
    · exact List.all_eq_true.1 tchk16 pc (hmem 1600 100 (by omega) (by omega))
    by_cases h17 : pc < 1800
    · exact List.all_eq_true.1 tchk17 pc (hmem 1700 100 (by omega) (by omega))
    by_cases h18 : pc < 1900
    · exact List.all_eq_true.1 tchk18 pc (hmem 1800 100 (by omega) (by omega))
    by_cases h19 : pc < 2000
    · exact List.all_eq_true.1 tchk19 pc (hmem 1900 100 (by omega) (by omega))
    by_cases h20 : pc < 2100
    · exact List.all_eq_true.1 tchk20 pc (hmem 2000 100 (by omega) (by omega))
    by_cases h21 : pc < 2200
    · exact List.all_eq_true.1 tchk21 pc (hmem 2100 100 (by omega) (by omega))
    by_cases h22 : pc < 2300
    · exact List.all_eq_true.1 tchk22 pc (hmem 2200 100 (by omega) (by omega))
    by_cases h23 : pc < 2400
    · exact List.all_eq_true.1 tchk23 pc (hmem 2300 100 (by omega) (by omega))
    by_cases h24 : pc < 2500
    · exact List.all_eq_true.1 tchk24 pc (hmem 2400 100 (by omega) (by omega))
    by_cases h25 : pc < 2600
    · exact List.all_eq_true.1 tchk25 pc (hmem 2500 100 (by omega) (by omega))
    by_cases h26 : pc < 2700
    · exact List.all_eq_true.1 tchk26 pc (hmem 2600 100 (by omega) (by omega))
    by_cases h27 : pc < 2800
    · exact List.all_eq_true.1 tchk27 pc (hmem 2700 100 (by omega) (by omega))
    by_cases h28 : pc < 2900
    · exact List.all_eq_true.1 tchk28 pc (hmem 2800 100 (by omega) (by omega))
    by_cases h29 : pc < 3000
    · exact List.all_eq_true.1 tchk29 pc (hmem 2900 100 (by omega) (by omega))
    by_cases h30 : pc < 3100
    · exact List.all_eq_true.1 tchk30 pc (hmem 3000 100 (by omega) (by omega))
    by_cases h31 : pc < 3200
    · exact List.all_eq_true.1 tchk31 pc (hmem 3100 100 (by omega) (by omega))
    · exact List.all_eq_true.1 tchk32 pc (hmem 3200 11 (by omega) (by omega))
  simpa [chkAt, hins] using hc

end Files.Fdg
