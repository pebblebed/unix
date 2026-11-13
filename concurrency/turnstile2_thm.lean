-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w6l
import concurrency.turnstile2_w5s
import concurrency.turnstile2_w5h

/-!
# concurrency/turnstile2_thm.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant (PLAN.md,
B2's T.7): every step keeps `Inv` (`inv_step`), so every reachable
state satisfies it (`inv_reach`, with `inv_init` of
concurrency/turnstile2_lem.lean).

The proof is cases on the pc by model/Tactics.lean's `pc_cases`, each
case closed by the step lemma the earlier grains proved
(turnstile2_step.lean to turnstile2_w6l.lean), all of one form: `Inv`,
its witness `W` with `ListsOK` and every CPU's `CpuOK`, the CPU and the
pc. At a branch (pcs 15, 21, 29, 48, 50, 56, 62, 66, 73, 79, 82, 97,
100, 105, 109, 116) the two sides are cases on its condition, `_t` and
`_f`. The pcs 3, 47, 124 and 125 are `step_tail`'s, 4 to 7
`step_pre`'s, 9 to 13 `step_spin`'s and 41 to 45 `step_sleep`'s. No
CPU is at 53, 65 or 102 (`CpuOK.dead`), none past 125 (`CpuOK.pcMax`).
No lemma takes a hypothesis beyond its pc and its condition.

The cases are four theorems by window of the pc, as
concurrency/turnstile_step.lean's are, so each window is released when
it is done (HACKING.md, "Lean heap"). This module alone builds in
about two seconds once its imports are built (2026-11-12, a
cloud container on two threads): each case is one application.
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The step theorem, by window of the pc -/

theorem inv_step_0_32 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 32) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 32 with hp
  · omega
  · exact step_0 h hL hC k v hp   -- pc 0
  · exact step_1 h hL hC k v hp   -- pc 1
  · exact step_2 h hL hC k v hp   -- pc 2
  · exact step_tail h hL hC k v (Or.inl hp)   -- pc 3
  · exact step_pre h hL hC k v (Or.inl hp)   -- pc 4
  · exact step_pre h hL hC k v (Or.inr (Or.inl hp))   -- pc 5
  · exact step_pre h hL hC k v (Or.inr (Or.inr (Or.inl hp)))   -- pc 6
  · exact step_pre h hL hC k v (Or.inr (Or.inr (Or.inr hp)))   -- pc 7
  · exact step_8 h hL hC k v hp   -- pc 8
  · exact step_spin h hL hC k v (by omega)   -- pc 9
  · exact step_spin h hL hC k v (by omega)   -- pc 10
  · exact step_spin h hL hC k v (by omega)   -- pc 11
  · exact step_spin h hL hC k v (by omega)   -- pc 12
  · exact step_spin h hL hC k v (by omega)   -- pc 13
  · exact step_14 h hL hC k v hp   -- pc 14
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 15
    · exact step_15_t h hL hC k v hp hc
    · exact step_15_f h hL hC k v hp hc
  · exact step_16 h hL hC k v hp   -- pc 16
  · exact step_17 h hL hC k v hp   -- pc 17
  · exact step_18 h hL hC k v hp   -- pc 18
  · exact step_19 h hL hC k v hp   -- pc 19
  · exact step_20 h hL hC k v hp   -- pc 20
  · by_cases hc : (s.cpu k).l "ts" = 0   -- pc 21
    · exact step_21_t h hL hC k v hp hc
    · exact step_21_f h hL hC k v hp hc
  · exact step_22 h hL hC k v hp   -- pc 22
  · exact step_23 h hL hC k v hp   -- pc 23
  · exact step_24 h hL hC k v hp   -- pc 24
  · exact step_25 h hL hC k v hp   -- pc 25
  · exact step_26 h hL hC k v hp   -- pc 26
  · exact step_27 h hL hC k v hp   -- pc 27
  · exact step_28 h hL hC k v hp   -- pc 28
  · by_cases hc : (s.cpu k).l "tl" = 0   -- pc 29
    · exact step_29_t h hL hC k v hp hc
    · exact step_29_f h hL hC k v hp hc
  · exact step_30 h hL hC k v hp   -- pc 30
  · exact step_31 h hL hC k v hp   -- pc 31
  · omega

theorem inv_step_32_64 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hlo : 32 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 64) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 32 .. 64 with hp
  · omega
  · exact step_32 h hL hC k v hp   -- pc 32
  · exact step_33 h hL hC k v hp   -- pc 33
  · exact step_34 h hL hC k v hp   -- pc 34
  · exact step_35 h hL hC k v hp   -- pc 35
  · exact step_36 h hL hC k v hp   -- pc 36
  · exact step_37 h hL hC k v hp   -- pc 37
  · exact step_38 h hL hC k v hp   -- pc 38
  · exact step_39 h hL hC k v hp   -- pc 39
  · exact step_40 h hL hC k v hp   -- pc 40
  · exact step_sleep h hL hC k v (by omega)   -- pc 41
  · exact step_sleep h hL hC k v (by omega)   -- pc 42
  · exact step_sleep h hL hC k v (by omega)   -- pc 43
  · exact step_sleep h hL hC k v (by omega)   -- pc 44
  · exact step_sleep h hL hC k v (by omega)   -- pc 45
  · exact step_46 h hL hC k v hp   -- pc 46
  · exact step_tail h hL hC k v (Or.inr (Or.inl hp))   -- pc 47
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 48
    · exact step_48_t h hL hC k v hp hc
    · exact step_48_f h hL hC k v hp hc
  · exact step_49 h hL hC k v hp   -- pc 49
  · by_cases hc : (s.cpu k).l "ts" = 0   -- pc 50
    · exact step_50_t h hL hC k v hp hc
    · exact step_50_f h hL hC k v hp hc
  · exact step_51 h hL hC k v hp   -- pc 51
  · exact step_52 h hL hC k v hp   -- pc 52
  · exact absurd hp (hC k).dead.1   -- pc 53
  · exact step_54 h hL hC k v hp   -- pc 54
  · exact step_55 h hL hC k v hp   -- pc 55
  · by_cases hc : (s.cpu k).l "t" = 0   -- pc 56
    · exact step_56_t h hL hC k v hp hc
    · exact step_56_f h hL hC k v hp hc
  · exact step_57 h hL hC k v hp   -- pc 57
  · exact step_58 h hL hC k v hp   -- pc 58
  · exact step_59 h hL hC k v hp   -- pc 59
  · exact step_60 h hL hC k v hp   -- pc 60
  · exact step_61 h hL hC k v hp   -- pc 61
  · by_cases hc : (s.cpu k).l "pv" = 0   -- pc 62
    · exact step_62_t h hL hC k v hp hc
    · exact step_62_f h hL hC k v hp hc
  · exact step_63 h hL hC k v hp   -- pc 63
  · omega

theorem inv_step_64_96 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hlo : 64 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 96) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 64 .. 96 with hp
  · omega
  · exact step_64 h hL hC k v hp   -- pc 64
  · exact absurd hp (hC k).dead.2.1   -- pc 65
  · by_cases hc : (s.cpu k).l "n" = 0   -- pc 66
    · exact step_66_t h hL hC k v hp hc
    · exact step_66_f h hL hC k v hp hc
  · exact step_67 h hL hC k v hp   -- pc 67
  · exact step_68 h hL hC k v hp   -- pc 68
  · exact step_69 h hL hC k v hp   -- pc 69
  · exact step_70 h hL hC k v hp   -- pc 70
  · exact step_71 h hL hC k v hp   -- pc 71
  · exact step_72 h hL hC k v hp   -- pc 72
  · by_cases hc : (s.cpu k).l "c" = 1   -- pc 73
    · exact step_73_t h hL hC k v hp hc
    · exact step_73_f h hL hC k v hp hc
  · exact step_74 h hL hC k v hp   -- pc 74
  · exact step_75 h hL hC k v hp   -- pc 75
  · exact step_76 h hL hC k v hp   -- pc 76
  · exact step_77 h hL hC k v hp   -- pc 77
  · exact step_78 h hL hC k v hp   -- pc 78
  · by_cases hc : (s.cpu k).l "m" = (s.cpu k).l "ts"   -- pc 79
    · exact step_79_t h hL hC k v hp hc
    · exact step_79_f h hL hC k v hp hc
  · exact step_80 h hL hC k v hp   -- pc 80
  · exact step_81 h hL hC k v hp   -- pc 81
  · by_cases hc : (s.cpu k).l "t" = 0   -- pc 82
    · exact step_82_t h hL hC k v hp hc
    · exact step_82_f h hL hC k v hp hc
  · exact step_83 h hL hC k v hp   -- pc 83
  · exact step_84 h hL hC k v hp   -- pc 84
  · exact step_85 h hL hC k v hp   -- pc 85
  · exact step_86 h hL hC k v hp   -- pc 86
  · exact step_87 h hL hC k v hp   -- pc 87
  · exact step_88 h hL hC k v hp   -- pc 88
  · exact step_89 h hL hC k v hp   -- pc 89
  · exact step_90 h hL hC k v hp   -- pc 90
  · exact step_91 h hL hC k v hp   -- pc 91
  · exact step_92 h hL hC k v hp   -- pc 92
  · exact step_93 h hL hC k v hp   -- pc 93
  · exact step_94 h hL hC k v hp   -- pc 94
  · exact step_95 h hL hC k v hp   -- pc 95
  · omega

theorem inv_step_96_126 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hlo : 96 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 126) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 96 .. 126 with hp
  · omega
  · exact step_96 h hL hC k v hp   -- pc 96
  · by_cases hc : (s.cpu k).l "m" = (s.cpu k).l "l"   -- pc 97
    · exact step_97_t h hL hC k v hp hc
    · exact step_97_f h hL hC k v hp hc
  · exact step_98 h hL hC k v hp   -- pc 98
  · exact step_99 h hL hC k v hp   -- pc 99
  · by_cases hc : (s.cpu k).l "q" = (s.cpu k).l "p"   -- pc 100
    · exact step_100_t h hL hC k v hp hc
    · exact step_100_f h hL hC k v hp hc
  · exact step_101 h hL hC k v hp   -- pc 101
  · exact absurd hp (hC k).dead.2.2   -- pc 102
  · exact step_103 h hL hC k v hp   -- pc 103
  · exact step_104 h hL hC k v hp   -- pc 104
  · by_cases hc : (s.cpu k).l "pv" = 0   -- pc 105
    · exact step_105_t h hL hC k v hp hc
    · exact step_105_f h hL hC k v hp hc
  · exact step_106 h hL hC k v hp   -- pc 106
  · exact step_107 h hL hC k v hp   -- pc 107
  · exact step_108 h hL hC k v hp   -- pc 108
  · by_cases hc : (s.cpu k).l "n" = 0   -- pc 109
    · exact step_109_t h hL hC k v hp hc
    · exact step_109_f h hL hC k v hp hc
  · exact step_110 h hL hC k v hp   -- pc 110
  · exact step_111 h hL hC k v hp   -- pc 111
  · exact step_112 h hL hC k v hp   -- pc 112
  · exact step_113 h hL hC k v hp   -- pc 113
  · exact step_114 h hL hC k v hp   -- pc 114
  · exact step_115 h hL hC k v hp   -- pc 115
  · by_cases hc : (s.cpu k).l "tl" = 0   -- pc 116
    · exact step_116_t h hL hC k v hp hc
    · exact step_116_f h hL hC k v hp hc
  · exact step_117 h hL hC k v hp   -- pc 117
  · exact step_118 h hL hC k v hp   -- pc 118
  · exact step_119 h hL hC k v hp   -- pc 119
  · exact step_120 h hL hC k v hp   -- pc 120
  · exact step_121 h hL hC k v hp   -- pc 121
  · exact step_122 h hL hC k v hp   -- pc 122
  · exact step_123 h hL hC k v hp   -- pc 123
  · exact step_tail h hL hC k v (Or.inr (Or.inr (Or.inl hp)))   -- pc 124
  · exact step_tail h hL hC k v (Or.inr (Or.inr (Or.inr hp)))   -- pc 125
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  obtain ⟨W, hL, hC⟩ := h.lists
  have hmax := (hC k).pcMax
  by_cases h32 : (s.cpu k).pc < 32
  · exact inv_step_0_32 h hL hC k v (by omega) h32
  by_cases h64 : (s.cpu k).pc < 64
  · exact inv_step_32_64 h hL hC k v (by omega) h64
  by_cases h96 : (s.cpu k).pc < 96
  · exact inv_step_64_96 h hL hC k v (by omega) h96
  exact inv_step_96_126 h hL hC k v (by omega) (by omega)

/-! ## Every reachable state -/

theorem inv_reach {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- info: 'Concurrency.Turnstile2.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step

/-- info: 'Concurrency.Turnstile2.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach

end Concurrency.Turnstile2
