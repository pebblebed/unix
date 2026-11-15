-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_mem

/-!
# time/callout_loc.lean

The callouts' step theorem at the 136 instructions that write no
memory, one theorem a pc (`st_<pc>`). Most are the closer's; some
twenty need a word: where the pass takes up its cursor (28, 32) and
moves it on (43), where it has lowered the hint (40) and where it
decides to return (70), the tests of an unlink's next callout (57,
155), the set's test of the old head (118), the cancel's test of the
armed word (144, where `Inv.on_list` puts the callout on its list),
the dead branch of the set (102, 103), the choice of a callout (85),
and the cancel's round: its loop head (133), the load of the running
word (161, where `Inv.no_run` makes the cancel done if the word does
not name its callout) and the jump after it asks for another round
(164). The stores are time/callout_st.lean's and callout_ls.lean's,
the locked instructions callout_rmw.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

theorem st_0 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_1 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_2 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_3 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_5 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 5) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_6 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 6) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_7 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 7) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_8 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_9 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_10 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_11 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_12 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_13 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_14 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_15 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_16 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_17 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_18 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_19 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_20 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_22 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_23 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_24 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_25 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_26 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_27 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_28 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  rw [me]
  exact ⟨[], Q _, ⟨rfl, (h.chain _).head_eq⟩, fun a ha => by simp at ha⟩

theorem st_30 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_31 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_32 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) Q := by
  have hsc := h.scan_ok k (Or.inl ⟨by omega, by omega⟩) (by unfold scanAt; omega)
    (fun x => by unfold leaving; omega)
  rw [lq_me (Or.inl (by omega)), (h.cpu k).me (by omega)] at hsc
  cl_olocal hp

theorem st_33 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_34 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_35 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_36 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_37 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_38 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_39 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_40 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  · have := of_decide_eq_false hc
    left; omega

theorem st_42 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_43 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) Q := by
  have hch := h.chain (s.cpu k).id
  cl_olocal hp
  obtain ⟨A, B, ⟨hQ, hcu⟩, hA⟩ := scan
  cases B with
  | nil => exact absurd hcu cuNZ
  | cons b r =>
    simp only [head0] at hcu
    rw [hQ] at hch
    refine ⟨A ++ [b], r, ⟨by rw [hQ]; simp, ?_⟩, fun a ha => ?_⟩
    · rw [hcu]; exact (chain_next hch : Nxt s.g b (head0 r))
    · rcases List.mem_append.1 ha with h1 | h1
      · exact hA a h1
      · simp at h1; rw [h1, ← hcu]; exact hintCu

theorem st_44 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 44) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_45 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_46 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 46) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_47 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_48 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_49 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  obtain ⟨A, B, hcut, -⟩ := scan
  exact hcut.cu_mem cuNZ

theorem st_50 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_51 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_53 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_55 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_57 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) Q := by
  have hgap := (h.cpu k).pGap (by omega)
  have hme := (h.cpu k).me (by omega)
  cl_obr hp
  · intro _
    rw [hme]; exact h.gap_nil hgap hc

theorem st_59 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_62 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_63 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_64 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_65 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_67 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  · intro ⟨_, hd⟩
    have := (h.cpu k).dueN (by omega); omega

theorem st_68 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_69 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_70 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) Q := by
  have hmin := h.minLe (s.cpu k).id
  cl_obr hp
  · intro a ha
    have hlt := of_decide_eq_true hc
    rcases sAll a ha with h1 | h1 <;> omega

theorem st_71 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) Q := by
  cl_olocal hp

theorem st_72 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_73 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_74 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  · intro ⟨_, hd⟩
    have := (h.cpu k).dueN (by omega); omega

theorem st_76 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_77 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_78 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_79 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_81 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_82 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_83 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_84 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_85 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  by_cases hv : v < 4 <;> simp [hv]

theorem st_86 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_87 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_89 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_90 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_91 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_92 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_93 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_95 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_96 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_97 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_98 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_99 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_100 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_101 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  have hf := (h.setFresh k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1
  rw [← sA] at hf; exact absurd hf hc

theorem st_102 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) Q := by
  exact absurd hp (by have := (h.cpu k).dead; omega)

theorem st_103 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) Q := by
  exact absurd hp (by have := (h.cpu k).dead; omega)

theorem st_104 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_105 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_110 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_111 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_113 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_114 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) Q := by
  cl_olocal hp

theorem st_118 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) Q := by
  have hch := h.chain (s.cpu k).id
  cl_obr hp
  · rw [← sCu, hc] at hch
    rw [hch.zero]; trivial

theorem st_120 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_123 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 123) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_124 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 124) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_126 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 126) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_127 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_129 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 129) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_130 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 130) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_131 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 131) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_132 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 132) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_133 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 133) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  intro hx _
  have := (h.cpu k).cAg01 (by omega)
  exact Or.inl ⟨hx, by omega⟩

theorem st_134 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 134) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_135 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 135) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_136 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 136) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_138 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 138) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_139 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 139) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_140 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 140) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_141 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 141) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_142 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 142) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_143 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 143) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_144 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 144) :
    Inv (step prog s k v) Q := by
  have harm : (s.cpu k).l "a" ≠ 0 → s.g "armed" ((s.cpu k).l "co") = 1 := by
    intro ha
    rcases h.armed01 ((s.cpu k).l "co") with h0 | h1
    · rw [← (h.cpu k).cA hp] at h0; exact absurd h0 ha
    · exact h1
  have hon : s.g "armed" ((s.cpu k).l "co") = 1 → (s.cpu k).l "co" ∈ Q ((s.cpu k).l "cc") := by
    intro ha
    have hcc := (h.cpu k).cCc (by omega)
    rw [hcc]
    exact h.on_list k _ (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩) (Or.inr (Or.inr ⟨by omega, by omega⟩))
      ((lq_cc (by omega) (by omega)).trans hcc) ha (by unfold offWin; omega) (by unfold popped popAt; omega)
  cl_obr hp
  all_goals first | exact harm hc | exact hon (harm hc)

theorem st_145 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 145) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_146 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 146) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_147 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 147) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_148 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 148) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_150 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 150) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_151 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 151) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_153 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 153) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_155 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 155) :
    Inv (step prog s k v) Q := by
  have hgap := (h.cpu k).cGap (by omega)
  cl_obr hp
  · intro _
    exact h.gap_nil hgap hc

theorem st_157 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 157) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_159 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 159) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_160 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 160) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_161 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 161) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  intro hx hrn
  subst hx
  have cCc := (h.cpu k).cCc (by omega)
  refine ⟨(h.cpu k).cA0 (by omega), ?_⟩
  have := h.no_run k ((s.cpu k).l "co") (Or.inr (Or.inr ⟨by omega, by omega⟩))
    ((lq_cc (by omega) (by omega)).trans cCc) (by rw [← cCc]; exact hrn)
    (by unfold popped popAt; omega)
  intro j h1
  have hj := this j
  simp only [popped, popAt, h1, true_and] at hj
  omega

theorem st_162 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 162) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_163 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 163) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_164 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 164) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  intro _ h0
  have := (h.cpu k).cAg1 hp; omega

theorem st_166 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 166) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_167 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 167) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_168 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 168) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_170 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 170) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_171 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 171) :
    Inv (step prog s k v) Q := by
  cl_local hp

end Time.Callout
