-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_step

/-!
# time/callout_loc.lean

The callouts' step theorem at the 126 instructions that write no
memory, one theorem a pc (`st_<pc>`). Most are the closer's; twenty
need a word: the set's and the cancel's walks (85 to 93, 124 to
138), the dead branch of the set (74 to 76), the end of the cancel's
walk (140), the choice of a callout (58), the arm of the pass that
found nothing due (47), and the cancel's round: its loop head (111),
the load of the running word (141, where `Inv.no_run` makes the
cancel done if the word does not name its callout) and the jump
after it asks for another round (144). The stores are
time/callout_st.lean's and callout_ls.lean's, the locked
instructions callout_rmw.lean's.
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
  cl_br hp

theorem st_10 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_11 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_12 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_13 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_14 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_15 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_16 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_17 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_18 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_19 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_20 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_21 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_22 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_24 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_25 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_26 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_27 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_28 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_29 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_30 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_31 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_32 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_33 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_34 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_35 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) Q := by
  cl_local hp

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

theorem st_52 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_46 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 46) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_47 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  rintro ⟨-, h1⟩
  have := (h.cpu k).dueN hp; omega

theorem st_49 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_50 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_56 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_57 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_58 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  by_cases hv : v < 4 <;> simp [hv]

theorem st_59 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_60 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_62 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_63 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_64 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_65 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_66 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_68 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_69 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_70 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_71 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_72 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_73 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_74 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  have hf := (h.setFresh k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1
  rw [← sA] at hf; exact absurd hf hc

theorem st_75 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) Q := absurd hp (h.cpu k).dead.1

theorem st_76 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) Q := absurd hp (h.cpu k).dead.2

theorem st_77 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_78 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_84 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_85 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  exact ⟨[], Q (s.cpu k).id, ⟨rfl, sPv0, me ▸ (h.chain _).head_eq⟩, by simp⟩

theorem st_86 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_87 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  obtain ⟨A, B, hw, hA, hB⟩ := sWalk
  refine ⟨A, B, hw, hA, fun hne => ?_⟩
  rcases sGo with hg | hg
  · exact hB hg
  · have hcu : (s.cpu k).l "cu" = 0 := by omega
    exfalso
    obtain ⟨hq, _, hcuB⟩ := hw
    have hm : head0 B ∈ Q (s.cpu k).id := by
      rw [hq]; cases B with
      | nil => exact absurd rfl hne
      | cons b B' => simp [head0]
    exact (h.chain _).mem_ne_zero hm (hcuB ▸ hcu)

theorem st_88 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_89 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  obtain ⟨A, B, hw, hA⟩ := sWalk
  have hB : B ≠ [] := by
    intro hB; subst hB; exact sCuNZ hw.2.2
  refine ⟨A, B, hw, hA, hB, ?_⟩
  rw [← hw.2.2, ← sCd]; exact of_decide_eq_true hc

theorem st_90 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_91 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  obtain ⟨A, B, hw, hA, hB⟩ := sWalk
  exact ⟨A, B, hw, hA, fun _ => hB⟩

theorem st_92 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  obtain ⟨A, B, ⟨hq, _, hcu⟩, hA⟩ := sWalk
  cases B with
  | nil => exact absurd hcu sCuNZ
  | cons b B' =>
    have hb : (s.cpu k).l "cu" = b := hcu
    refine ⟨A ++ [b], B', by rw [hq]; simp, by simp, by rw [last0_snoc, hb], fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hA a ha
    · have : a = b := by simpa using ha
      subst this; rw [← hb]; exact sLe

theorem st_93 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  obtain ⟨hcp, A, B, hq, hne, hpv, hA⟩ := sWalk93
  refine ⟨A, B, ⟨hq, hpv, ?_⟩, hA, fun hg => ?_⟩
  · have := (hq ▸ h.chain (s.cpu k).id).last_link hne
    rw [hcp, hpv]; exact this
  · omega

theorem st_94 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_96 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_98 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_101 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_102 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_104 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_105 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_107 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_108 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_109 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_113 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_114 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_116 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 116) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_117 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_118 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_119 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 119) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_120 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_121 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_122 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 122) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  · rcases h.armed01 ((s.cpu k).l "co") with h0 | h1
    · rw [← cA] at h0; exact absurd h0 hc
    · exact h1

theorem st_123 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 123) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_124 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 124) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  exact ⟨[], Q ((s.cpu k).l "cc"), ⟨rfl, cPv0, (h.chain _).head_eq⟩, by simp⟩

theorem st_125 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 125) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_126 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 126) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  rcases cGo with hg | hg
  · exact hg
  · exfalso
    have hcu : (s.cpu k).l "cu" = 0 := by omega
    obtain ⟨A, B, ⟨hq, _, hcuB⟩, hA⟩ := cWalk (by omega)
    have hB : B = [] := by
      cases B with
      | nil => rfl
      | cons b B' =>
        exact absurd (hcuB.symm.trans hcu) ((h.chain ((s.cpu k).l "cc")).mem_ne_zero (a := b) (by rw [hq]; simp))
    subst hB
    have hon := h.on_list k ((s.cpu k).l "co") (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
      (Or.inr (Or.inr ⟨by omega, by omega⟩))
      ((lq_cc (by omega) (by omega)).trans cCc)
      (cArmed (by omega)) (by unfold offWin; omega) (by unfold popped popAt; omega)
    rw [← cCc, hq, List.append_nil] at hon
    exact hA hon

theorem st_127 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_128 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 128) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_129 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 129) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_131 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 131) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_134 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 134) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_135 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 135) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_136 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 136) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_137 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 137) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  obtain ⟨A, B, ⟨hq, _, hcu⟩, hA⟩ := cWalk
  refine ⟨cNe, ?_⟩
  cases B with
  | nil => exact absurd hcu cCuNZ.1
  | cons b B' =>
    have hb : (s.cpu k).l "cu" = b := hcu
    refine ⟨A ++ [b], B', by rw [hq]; simp, by simp, by rw [last0_snoc, hb], fun ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hA ha
    · have : (s.cpu k).l "co" = b := by simpa using ha
      exact cNe (hb.trans this.symm)

theorem st_138 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 138) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  · intro _ hg; have := (h.cpu k).cGo1 hp; omega
  · intro _
    obtain ⟨hcp, _, A, B, hq, hne, hpv, hA⟩ := cWalk138
    refine ⟨A, B, ⟨hq, hpv, ?_⟩, hA⟩
    have := (hq ▸ h.chain ((s.cpu k).l "cc")).last_link hne
    rw [hcp, hpv]; exact this

theorem st_139 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 139) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_140 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 140) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  intro hx _; exact Or.inl ⟨hx, (h.cpu k).cEnd hp⟩

theorem st_146 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 146) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_147 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 147) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_150 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 150) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_151 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 151) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_43 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_44 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 44) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_51 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_55 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_110 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_111 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) Q := by
  cl_obr hp
  intro hx _
  have := (h.cpu k).cAg01 (by omega)
  exact Or.inl ⟨hx, by omega⟩

theorem st_112 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_141 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 141) :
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

theorem st_142 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 142) :
    Inv (step prog s k v) Q := by
  cl_br hp

theorem st_143 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 143) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_144 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 144) :
    Inv (step prog s k v) Q := by
  cl_olocal hp
  intro _ h0
  have := (h.cpu k).cAg1 hp; omega

theorem st_148 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 148) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_45 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) Q := by
  cl_local hp

theorem st_54 {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) Q := by
  cl_local hp

end Time.Callout
