-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_thm

/-!
# scheduler/runqueue3_bound.lean

The section bound of scheduler/runqueue3.lean's program, as
scheduler/runqueue2_bound.lean's: a ranking function over the pcs of
a lock section that every step inside the section decreases, so a CPU
takes at most `SECTION_MAX` of its own steps between its ticket being
served and its release (`section_bounded`).

The mend adds a loop to two sections: the scan of the thread's
lending counts, a trip a level below its base, six steps a trip. Its
rank counts the levels not yet read, `NPRIO - sq`, which a trip
lowers because `sq` is below the base and the base is a level (`sqB`,
`bsB`). The sections, in the scheduler's constant:

    the pick       30 + 10 * NPRIO   as it was (SECTION_MAX)
    the requeue    39 + 6 * NPRIO    was 41: the scan for the two
                                     stores of qof, and since
                                     PEB-1099's S6 the count of a
                                     loan taken back, six steps
                                     (REQUEUE_SECTION_MAX)
    the enqueue    19 + 6 * NPRIO    was 15: the exchange of qof,
                                     the load of the base and the
                                     scan (ENQUEUE_SECTION_MAX)

`SECTION_MAX`, the largest, is what it was for every `NPRIO` of at
least 3 (the requeue's 39 + 6 * NPRIO is at most 30 + 10 * NPRIO
there; proved at the kernel's NPRIO, 4).
-/

set_option warningAsError true
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- Steps remaining, at most, in the lock section. -/
def rank (c : Cpu) : Nat :=
  if c.pc = 87 then 39 + 6 * NPRIO
  else if c.pc = 88 then 38 + 6 * NPRIO
  else if c.pc = 89 ∨ c.pc = 108 then 1
  else if c.pc = 94 then 37 + 6 * NPRIO
  else if c.pc = 95 then 36 + 6 * NPRIO
  else if 96 ≤ c.pc ∧ c.pc ≤ 100 then (131 - c.pc) + 6 * (NPRIO - c.l "sq")
  else if c.pc = 103 then 31 + 6 * (NPRIO - c.l "sq")
  else if c.pc = 104 then 36 + 6 * (NPRIO - c.l "sq")
  else if c.pc = 101 ∨ c.pc = 105 then 34
  else if c.pc = 106 then 33
  else if c.pc = 107 then 32
  else if 113 ≤ c.pc ∧ c.pc ≤ 143 then 144 - c.pc
  else if c.pc = 26 then 30 + 10 * NPRIO
  else if c.pc = 27 then 29 + 10 * NPRIO
  else if 28 ≤ c.pc ∧ c.pc ≤ 36 then
    (if c.l "t" ≠ 0 then
       (if c.pc = 31 then 18 else if c.pc = 32 then 17 else if c.pc = 33 then 16
        else if c.pc = 34 then 15 else if c.pc = 36 then 14 else 13)
     else 18 + (NPRIO - c.l "p") * 10 +
       (if c.pc = 28 then 9 else if c.pc = 29 then 8 else if c.pc = 30 then 7
        else if c.pc = 31 then 6 else if c.pc = 35 then 2 else if c.pc = 36 then 10 else 0))
  else if 37 ≤ c.pc ∧ c.pc ≤ 48 then 49 - c.pc
  else if c.pc = 160 then 19 + 6 * NPRIO
  else if c.pc = 161 then 18 + 6 * NPRIO
  else if c.pc = 162 then 17 + 6 * NPRIO
  else if 163 ≤ c.pc ∧ c.pc ≤ 167 then (179 - c.pc) + 6 * (NPRIO - c.l "sq")
  else if c.pc = 170 then 12 + 6 * (NPRIO - c.l "sq")
  else if c.pc = 171 then 17 + 6 * (NPRIO - c.l "sq")
  else if c.pc = 168 ∨ c.pc = 172 then 15
  else if 173 ≤ c.pc ∧ c.pc ≤ 186 then 187 - c.pc
  else 0

/-- The bound, in model steps: the run-queue lock class is held for
at most this many. -/
def SECTION_MAX : Nat := 30 + 10 * NPRIO
/-- The requeue's section: its second look, the scan, the removal and
the insert. -/
def REQUEUE_SECTION_MAX : Nat := 39 + 6 * NPRIO
/-- The enqueue's section: the exchange, the scan, the insert and the
state store. -/
def ENQUEUE_SECTION_MAX : Nat := 19 + 6 * NPRIO

theorem rank_le (c : Cpu) : rank c ≤ SECTION_MAX := by
  unfold rank SECTION_MAX NPRIO
  by_cases h0 : c.pc = 87
  · simp only [h0, and_self, ↓reduceIte]; omega
  simp only [h0, and_self, ↓reduceIte]
  by_cases h1 : c.pc = 88
  · simp only [h1, and_self, ↓reduceIte]; omega
  simp only [h1, and_self, ↓reduceIte]
  by_cases h2 : c.pc = 89 ∨ c.pc = 108
  · simp only [h2, and_self, ↓reduceIte]; omega
  simp only [h2, and_self, ↓reduceIte]
  by_cases h3 : c.pc = 94
  · simp only [h3, and_self, ↓reduceIte]; omega
  simp only [h3, and_self, ↓reduceIte]
  by_cases h4 : c.pc = 95
  · simp only [h4, and_self, ↓reduceIte]; omega
  simp only [h4, and_self, ↓reduceIte]
  by_cases h5 : 96 ≤ c.pc ∧ c.pc ≤ 100
  · simp only [h5, and_self, ↓reduceIte]; omega
  simp only [h5, and_self, ↓reduceIte]
  by_cases h6 : c.pc = 103
  · simp only [h6, and_self, ↓reduceIte]; omega
  simp only [h6, and_self, ↓reduceIte]
  by_cases h7 : c.pc = 104
  · simp only [h7, and_self, ↓reduceIte]; omega
  simp only [h7, and_self, ↓reduceIte]
  by_cases h8 : c.pc = 101 ∨ c.pc = 105
  · simp only [h8, and_self, ↓reduceIte]; omega
  simp only [h8, and_self, ↓reduceIte]
  by_cases h9 : c.pc = 106
  · simp only [h9, and_self, ↓reduceIte]; omega
  simp only [h9, and_self, ↓reduceIte]
  by_cases h10 : c.pc = 107
  · simp only [h10, and_self, ↓reduceIte]; omega
  simp only [h10, and_self, ↓reduceIte]
  by_cases h11 : 113 ≤ c.pc ∧ c.pc ≤ 143
  · simp only [h11, and_self, ↓reduceIte]; omega
  simp only [h11, and_self, ↓reduceIte]
  by_cases h12 : c.pc = 26
  · simp only [h12, and_self, ↓reduceIte]; omega
  simp only [h12, and_self, ↓reduceIte]
  by_cases h13 : c.pc = 27
  · simp only [h13, and_self, ↓reduceIte]; omega
  simp only [h13, and_self, ↓reduceIte]
  by_cases h14 : 28 ≤ c.pc ∧ c.pc ≤ 36
  · simp only [h14, and_self, ↓reduceIte]; (repeat' split) <;> omega
  simp only [h14, and_self, ↓reduceIte]
  by_cases h15 : 37 ≤ c.pc ∧ c.pc ≤ 48
  · simp only [h15, and_self, ↓reduceIte]; omega
  simp only [h15, and_self, ↓reduceIte]
  by_cases h16 : c.pc = 160
  · simp only [h16, and_self, ↓reduceIte]; omega
  simp only [h16, and_self, ↓reduceIte]
  by_cases h17 : c.pc = 161
  · simp only [h17, and_self, ↓reduceIte]; omega
  simp only [h17, and_self, ↓reduceIte]
  by_cases h18 : c.pc = 162
  · simp only [h18, and_self, ↓reduceIte]; omega
  simp only [h18, and_self, ↓reduceIte]
  by_cases h19 : 163 ≤ c.pc ∧ c.pc ≤ 167
  · simp only [h19, and_self, ↓reduceIte]; omega
  simp only [h19, and_self, ↓reduceIte]
  by_cases h20 : c.pc = 170
  · simp only [h20, and_self, ↓reduceIte]; omega
  simp only [h20, and_self, ↓reduceIte]
  by_cases h21 : c.pc = 171
  · simp only [h21, and_self, ↓reduceIte]; omega
  simp only [h21, and_self, ↓reduceIte]
  by_cases h22 : c.pc = 168 ∨ c.pc = 172
  · simp only [h22, and_self, ↓reduceIte]; omega
  simp only [h22, and_self, ↓reduceIte]
  by_cases h23 : 173 ≤ c.pc ∧ c.pc ≤ 186
  · simp only [h23, and_self, ↓reduceIte]; omega
  simp only [h23, and_self, ↓reduceIte]
  omega

theorem rank_le_requeue (c : Cpu) (h : 87 ≤ c.pc ∧ c.pc ≤ 143) : rank c ≤ REQUEUE_SECTION_MAX := by
  unfold rank REQUEUE_SECTION_MAX NPRIO
  by_cases h0 : c.pc = 87
  · simp only [h0, and_self, ↓reduceIte]; omega
  simp only [h0, and_self, ↓reduceIte]
  by_cases h1 : c.pc = 88
  · simp only [h1, and_self, ↓reduceIte]; omega
  simp only [h1, and_self, ↓reduceIte]
  by_cases h2 : c.pc = 89 ∨ c.pc = 108
  · simp only [h2, and_self, ↓reduceIte]; omega
  simp only [h2, and_self, ↓reduceIte]
  by_cases h3 : c.pc = 94
  · simp only [h3, and_self, ↓reduceIte]; omega
  simp only [h3, and_self, ↓reduceIte]
  by_cases h4 : c.pc = 95
  · simp only [h4, and_self, ↓reduceIte]; omega
  simp only [h4, and_self, ↓reduceIte]
  by_cases h5 : 96 ≤ c.pc ∧ c.pc ≤ 100
  · simp only [h5, and_self, ↓reduceIte]; omega
  simp only [h5, and_self, ↓reduceIte]
  by_cases h6 : c.pc = 103
  · simp only [h6, and_self, ↓reduceIte]; omega
  simp only [h6, and_self, ↓reduceIte]
  by_cases h7 : c.pc = 104
  · simp only [h7, and_self, ↓reduceIte]; omega
  simp only [h7, and_self, ↓reduceIte]
  by_cases h8 : c.pc = 101 ∨ c.pc = 105
  · simp only [h8, and_self, ↓reduceIte]; omega
  simp only [h8, and_self, ↓reduceIte]
  by_cases h9 : c.pc = 106
  · simp only [h9, and_self, ↓reduceIte]; omega
  simp only [h9, and_self, ↓reduceIte]
  by_cases h10 : c.pc = 107
  · simp only [h10, and_self, ↓reduceIte]; omega
  simp only [h10, and_self, ↓reduceIte]
  by_cases h11 : 113 ≤ c.pc ∧ c.pc ≤ 143
  · simp only [h11, and_self, ↓reduceIte]; omega
  simp only [h11, and_self, ↓reduceIte]
  by_cases h12 : c.pc = 26
  · simp only [h12, and_self, ↓reduceIte]; omega
  simp only [h12, and_self, ↓reduceIte]
  by_cases h13 : c.pc = 27
  · simp only [h13, and_self, ↓reduceIte]; omega
  simp only [h13, and_self, ↓reduceIte]
  by_cases h14 : 28 ≤ c.pc ∧ c.pc ≤ 36
  · simp only [h14, and_self, ↓reduceIte]; (repeat' split) <;> omega
  simp only [h14, and_self, ↓reduceIte]
  by_cases h15 : 37 ≤ c.pc ∧ c.pc ≤ 48
  · simp only [h15, and_self, ↓reduceIte]; omega
  simp only [h15, and_self, ↓reduceIte]
  by_cases h16 : c.pc = 160
  · simp only [h16, and_self, ↓reduceIte]; omega
  simp only [h16, and_self, ↓reduceIte]
  by_cases h17 : c.pc = 161
  · simp only [h17, and_self, ↓reduceIte]; omega
  simp only [h17, and_self, ↓reduceIte]
  by_cases h18 : c.pc = 162
  · simp only [h18, and_self, ↓reduceIte]; omega
  simp only [h18, and_self, ↓reduceIte]
  by_cases h19 : 163 ≤ c.pc ∧ c.pc ≤ 167
  · simp only [h19, and_self, ↓reduceIte]; omega
  simp only [h19, and_self, ↓reduceIte]
  by_cases h20 : c.pc = 170
  · simp only [h20, and_self, ↓reduceIte]; omega
  simp only [h20, and_self, ↓reduceIte]
  by_cases h21 : c.pc = 171
  · simp only [h21, and_self, ↓reduceIte]; omega
  simp only [h21, and_self, ↓reduceIte]
  by_cases h22 : c.pc = 168 ∨ c.pc = 172
  · simp only [h22, and_self, ↓reduceIte]; omega
  simp only [h22, and_self, ↓reduceIte]
  by_cases h23 : 173 ≤ c.pc ∧ c.pc ≤ 186
  · simp only [h23, and_self, ↓reduceIte]; omega
  simp only [h23, and_self, ↓reduceIte]
  omega

theorem rank_le_enqueue (c : Cpu) (h : 160 ≤ c.pc ∧ c.pc ≤ 186) : rank c ≤ ENQUEUE_SECTION_MAX := by
  unfold rank ENQUEUE_SECTION_MAX NPRIO
  by_cases h0 : c.pc = 87
  · simp only [h0, and_self, ↓reduceIte]; omega
  simp only [h0, and_self, ↓reduceIte]
  by_cases h1 : c.pc = 88
  · simp only [h1, and_self, ↓reduceIte]; omega
  simp only [h1, and_self, ↓reduceIte]
  by_cases h2 : c.pc = 89 ∨ c.pc = 108
  · simp only [h2, and_self, ↓reduceIte]; omega
  simp only [h2, and_self, ↓reduceIte]
  by_cases h3 : c.pc = 94
  · simp only [h3, and_self, ↓reduceIte]; omega
  simp only [h3, and_self, ↓reduceIte]
  by_cases h4 : c.pc = 95
  · simp only [h4, and_self, ↓reduceIte]; omega
  simp only [h4, and_self, ↓reduceIte]
  by_cases h5 : 96 ≤ c.pc ∧ c.pc ≤ 100
  · simp only [h5, and_self, ↓reduceIte]; omega
  simp only [h5, and_self, ↓reduceIte]
  by_cases h6 : c.pc = 103
  · simp only [h6, and_self, ↓reduceIte]; omega
  simp only [h6, and_self, ↓reduceIte]
  by_cases h7 : c.pc = 104
  · simp only [h7, and_self, ↓reduceIte]; omega
  simp only [h7, and_self, ↓reduceIte]
  by_cases h8 : c.pc = 101 ∨ c.pc = 105
  · simp only [h8, and_self, ↓reduceIte]; omega
  simp only [h8, and_self, ↓reduceIte]
  by_cases h9 : c.pc = 106
  · simp only [h9, and_self, ↓reduceIte]; omega
  simp only [h9, and_self, ↓reduceIte]
  by_cases h10 : c.pc = 107
  · simp only [h10, and_self, ↓reduceIte]; omega
  simp only [h10, and_self, ↓reduceIte]
  by_cases h11 : 113 ≤ c.pc ∧ c.pc ≤ 143
  · simp only [h11, and_self, ↓reduceIte]; omega
  simp only [h11, and_self, ↓reduceIte]
  by_cases h12 : c.pc = 26
  · simp only [h12, and_self, ↓reduceIte]; omega
  simp only [h12, and_self, ↓reduceIte]
  by_cases h13 : c.pc = 27
  · simp only [h13, and_self, ↓reduceIte]; omega
  simp only [h13, and_self, ↓reduceIte]
  by_cases h14 : 28 ≤ c.pc ∧ c.pc ≤ 36
  · simp only [h14, and_self, ↓reduceIte]; (repeat' split) <;> omega
  simp only [h14, and_self, ↓reduceIte]
  by_cases h15 : 37 ≤ c.pc ∧ c.pc ≤ 48
  · simp only [h15, and_self, ↓reduceIte]; omega
  simp only [h15, and_self, ↓reduceIte]
  by_cases h16 : c.pc = 160
  · simp only [h16, and_self, ↓reduceIte]; omega
  simp only [h16, and_self, ↓reduceIte]
  by_cases h17 : c.pc = 161
  · simp only [h17, and_self, ↓reduceIte]; omega
  simp only [h17, and_self, ↓reduceIte]
  by_cases h18 : c.pc = 162
  · simp only [h18, and_self, ↓reduceIte]; omega
  simp only [h18, and_self, ↓reduceIte]
  by_cases h19 : 163 ≤ c.pc ∧ c.pc ≤ 167
  · simp only [h19, and_self, ↓reduceIte]; omega
  simp only [h19, and_self, ↓reduceIte]
  by_cases h20 : c.pc = 170
  · simp only [h20, and_self, ↓reduceIte]; omega
  simp only [h20, and_self, ↓reduceIte]
  by_cases h21 : c.pc = 171
  · simp only [h21, and_self, ↓reduceIte]; omega
  simp only [h21, and_self, ↓reduceIte]
  by_cases h22 : c.pc = 168 ∨ c.pc = 172
  · simp only [h22, and_self, ↓reduceIte]; omega
  simp only [h22, and_self, ↓reduceIte]
  by_cases h23 : 173 ≤ c.pc ∧ c.pc ≤ 186
  · simp only [h23, and_self, ↓reduceIte]; omega
  simp only [h23, and_self, ↓reduceIte]
  omega

/-- Every step inside a lock section decreases the rank. -/
theorem rank_dec {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hin : inCrit (s.cpu k)) (hin' : inCrit ((step prog s k v).cpu k)) :
    rank ((step prog s k v).cpu k) < rank (s.cpu k) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hk := hQ.cpus k
  have hN := NPRIO_pos
  rcases (by unfold inCrit at hin; omega :
      (s.cpu k).pc = 87 ∨ (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 94 ∨
      (s.cpu k).pc = 95 ∨ (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 98 ∨
      (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨
      (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 106 ∨
      (s.cpu k).pc = 107 ∨ (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 113 ∨ (s.cpu k).pc = 114 ∨
      (s.cpu k).pc = 115 ∨ (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 118 ∨
      (s.cpu k).pc = 119 ∨ (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 121 ∨ (s.cpu k).pc = 122 ∨
      (s.cpu k).pc = 123 ∨ (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 126 ∨
      (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 128 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 130 ∨
      (s.cpu k).pc = 131 ∨ (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 134 ∨
      (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 137 ∨ (s.cpu k).pc = 138 ∨
      (s.cpu k).pc = 139 ∨ (s.cpu k).pc = 140 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 142 ∨
      (s.cpu k).pc = 143 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨
      (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨
      (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨
      (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 39 ∨ (s.cpu k).pc = 40 ∨
      (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44 ∨
      (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 48 ∨
      (s.cpu k).pc = 160 ∨ (s.cpu k).pc = 161 ∨ (s.cpu k).pc = 162 ∨ (s.cpu k).pc = 163 ∨
      (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 166 ∨ (s.cpu k).pc = 167 ∨
      (s.cpu k).pc = 168 ∨ (s.cpu k).pc = 169 ∨ (s.cpu k).pc = 170 ∨ (s.cpu k).pc = 171 ∨
      (s.cpu k).pc = 172 ∨ (s.cpu k).pc = 173 ∨ (s.cpu k).pc = 174 ∨ (s.cpu k).pc = 175 ∨
      (s.cpu k).pc = 176 ∨ (s.cpu k).pc = 177 ∨ (s.cpu k).pc = 178 ∨ (s.cpu k).pc = 179 ∨
      (s.cpu k).pc = 180 ∨ (s.cpu k).pc = 181 ∨ (s.cpu k).pc = 182 ∨ (s.cpu k).pc = 183 ∨
      (s.cpu k).pc = 184 ∨ (s.cpu k).pc = 185 ∨ (s.cpu k).pc = 186) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "on" = (s.cpu k).l "q" + 1
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · have h1 := hk.sqB (by omega)
    have h2 : (s.cpu k).l "bs" < 4 := hk.bsB (by omega)
    step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · exact absurd hp hk.dead.2.2.1
  · have h1 := hk.sqB (by omega)
    have h2 : (s.cpu k).l "bs" < 4 := hk.bsB (by omega)
    step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "lv" = (s.cpu k).l "p"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "pv" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "nx" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "hh" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "lv" < (s.cpu k).l "p"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : 2 < (s.cpu k).l "nb" + 1
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · have h0 := hk.p27 hp
    step_simp hp; simp [rank, hp, h0, NPRIO]
  · have hs := hk.s21 (Or.inl hp)
    by_cases hlt : (s.cpu k).l "p" < 4
    · -- within the four levels: on, or out at the limit (PEB-726)
      by_cases hlw : (s.cpu k).l "p" < (s.cpu k).l "lw" + 1
      · step_simp hp; simp [hlt, hlw, rank, hp]
        rcases hs with ⟨ht, _, _⟩ | ⟨ht, hpN, _⟩
        · simp [ht]
        · exact absurd hpN (by unfold NPRIO; omega)
      · step_simp hp; simp [hlt, hlw, rank, hp]
        rcases hs with ⟨ht, hpN, _⟩ | ⟨ht, hpN, _⟩
        · (simp [ht, NPRIO]) <;> omega
        · exact absurd hpN (by unfold NPRIO; omega)
    · step_simp hp; simp [hlt, rank, hp]
      rcases hs with ⟨ht, hpN, _⟩ | ⟨ht, hpN, _⟩
      · (simp [ht]) <;> omega
      · (simp [ht]) <;> omega
  · have hs := hk.s22 hp
    step_simp hp; simp [rank, hp, hs.1.1]
  · have hs := hk.s23 hp
    step_simp hp; simp [rank, hp, hs.1.1]
    by_cases ht : s.g "qhead" ((s.cpu k).l "i") = 0 <;> simp [ht] <;> omega
  · have hs := hk.s24 (Or.inl hp)
    by_cases ht : (s.cpu k).l "t" = 0
    · step_simp hp; simp [ht, rank, hp]
    · step_simp hp; simp [ht, rank, hp]
  · have ht := hk.s25 hp
    step_simp hp; simp [rank, hp, ht]
  · have hs := hk.s26 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s27 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s28 hp
    step_simp hp; simp [rank, hp, hs.1]; omega
  · have hs := hk.s21 (Or.inr hp)
    step_simp hp; simp [rank, hp]
    rcases hs with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> simp [ht]
  · by_cases hc : (s.cpu k).l "t" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "nx" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "t" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · have h1 := hk.sqB (by omega)
    have h2 : (s.cpu k).l "bs" < 4 := hk.bsB (by omega)
    step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · exact absurd hp hk.dead.2.2.2.2
  · have h1 := hk.sqB (by omega)
    have h2 : (s.cpu k).l "bs" < 4 := hk.bsB (by omega)
    step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · by_cases hc : (s.cpu k).l "hh" = 0
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
    · step_simp hp; (simp [hc, rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · step_simp hp; (simp [rank, hp, NPRIO, upd_apply]) <;> omega
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step prog s k v) vs

/-- `k` is inside a lock section at every state the run passes
through, the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k) ∧ allIn k (step prog s k v) vs

theorem Inv.runK {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat) : Inv (runK k s vs) := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (inv_step s k v h)

theorem rank_trace {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) :
    vs.length + rank ((runK k s vs).cpu k) ≤ rank (s.cpu k) := by
  induction vs generalizing s with
  | nil => simp [runK]
  | cons v vs ih =>
    obtain ⟨hc, hin'⟩ := hin
    have hmid : inCrit ((step prog s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin'.1
    have hd := rank_dec h k v hc hmid
    have := ih (inv_step s k v h) hin' (by simpa [runK] using hend)
    simp only [runK, List.length_cons]
    omega

/-- A CPU inside a lock section leaves it within `SECTION_MAX` of its
own steps: a run of `k` alone that stays in the section is that
short. This is the run-queue lock class's CORE_MAX, in model steps,
the requeue's and the enqueue's sections with their scans among
those bounded. -/
theorem section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ SECTION_MAX := by
  have := rank_trace (inv_reach h) k vs hin hend
  have := rank_le (s.cpu k)
  omega

/-- The requeue's section, from any pc of it. -/
theorem requeue_section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (vs : List Nat) (hpc : 87 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 143) (hin : allIn k s vs)
    (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ REQUEUE_SECTION_MAX := by
  have := rank_trace (inv_reach h) k vs hin hend
  have := rank_le_requeue (s.cpu k) hpc
  omega

/-- The enqueue's section, from any pc of it. -/
theorem enqueue_section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (vs : List Nat) (hpc : 160 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 186) (hin : allIn k s vs)
    (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ ENQUEUE_SECTION_MAX := by
  have := rank_trace (inv_reach h) k vs hin hend
  have := rank_le_enqueue (s.cpu k) hpc
  omega

/-- info: 'Scheduler.RunQueue3.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end Scheduler.RunQueue3
