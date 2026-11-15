-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_bound
import model.Lag

/-!
# time/callout_wait.lean

The callout lock's wait (PLAN.md, X12c; owed since X9d and written
out, not proved, in X12a): of time/callout.lean's program, for any
number of CPUs, a CPU that holds a ticket for a callout lock and is
still in the spin is inside the section within
`CALLOUT_WAIT_MAX n = 6 + (n - 1) * (6 + CALLOUT_SECTION_MAX)` steps
of the CPUs it waits on (`lock_wait_bounded`): the CPUs whose tickets
are ahead of its own, each for the rest of its spin and its section,
and then itself for the last of its own spin.

The CPU awaited (`AwL`) is the one whose ticket is the owner word's,
whether it is still in its spin or in the section: the ticket lock
serves in order, so that is the only CPU whose steps the waiter
needs. The ranking (`MeasW`; model/Progress.lean, recipe 11) is the
waiter's own spin (`spin`: at most six steps from the owner word's
reaching its ticket to its leaving the spin, counted by where it
stands in the spin and whether the owner word it read is stale; six
before it is served) plus, over the CPUs whose ticket for the same
lock is ahead of the waiter's (`ahead`), the section's rank for the
one inside it (callout_bound.lean's `rk`, a function of that CPU
alone since X12c) and `spin + CALLOUT_SECTION_MAX` for one still
spinning. An arrival takes the lock's next ticket, which is behind
the waiter's, and is not in the sum. A release serves the next
ticket: the releaser's term goes (it is at least 1) and every other
term stays at or below what it was, a spinner's spin being at most
the six it was budgeted while unserved.

X12a's ranking, corrected in one place: it budgeted
`6 + CALLOUT_SECTION_MAX` for a spinner and so do we, but the waiter
itself also spins after it is served, which is the `6 +` in front;
with the four instructions from the mask to the ticket (read, not
proved: they wait on nobody) a segment from its mask to its unmask
is within `4 + n * (6 + CALLOUT_SECTION_MAX)`, which
arch/x86_64/hal/intr_off_max.lean's CALLOUT_SEG_MAX n is at least.

What is proved is a bound in steps of the CPUs awaited, as every
bound of this kind here is; that an awaited CPU exists and moves is
the scheduler's and the mask's (the section's CPU is masked and
holds a preemption count).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

instance (c : Cpu) : Decidable (holding c) := by unfold holding; infer_instance
instance (c : Cpu) : Decidable (inCrit c) := by unfold inCrit; infer_instance

/-- Steps a CPU in a lock's spin has left there once the owner word
`o` is its ticket; six, the most, while it is not. -/
def spin (o : Nat) (c : Cpu) : Nat :=
  if c.l "tk" ≠ o then 6
  else if c.pc = 22 ∨ c.pc = 95 ∨ c.pc = 138 then 2
  else if c.pc = 23 ∨ c.pc = 96 ∨ c.pc = 139 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if c.pc = 24 ∨ c.pc = 97 ∨ c.pc = 140 then 4
  else if c.pc = 25 ∨ c.pc = 98 ∨ c.pc = 141 then 3
  else (if c.l "sv" = c.l "tk" then 2 else 6)

theorem spin_le (o : Nat) (c : Cpu) : spin o c ≤ 6 := by
  unfold spin; repeat' split
  all_goals omega

theorem spin_pos (o : Nat) (c : Cpu) : 0 < spin o c := by
  unfold spin; repeat' split
  all_goals omega

theorem spin_ne {o : Nat} {c : Cpu} (h : c.l "tk" ≠ o) : spin o c = 6 := by
  simp [spin, h]

/-- Holding a ticket for lock `q` ahead of ticket `t`. -/
def ahead (q t : Nat) (c : Cpu) : Prop := holding c ∧ lq c = q ∧ c.l "tk" < t

instance (q t : Nat) (c : Cpu) : Decidable (ahead q t c) := by unfold ahead; infer_instance

/-- What a CPU ahead of ticket `t` at lock `q` has left before it has
released: its section's rank inside the section, the rest of its spin
and a section while it spins. -/
def term (q t o : Nat) (c : Cpu) : Nat :=
  if ahead q t c then (if inCrit c then rk c else spin o c + CALLOUT_SECTION_MAX) else 0

set_option hygiene false in
/-- One step of CPU `i`, its term before and after. -/
syntax "tm " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tm $hp:ident) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               by_cases hq : lq (s.cpu i) = q <;> by_cases ht : (s.cpu i).l "tk" < t <;>
               (try simp only [lq, $hp:ident, Nat.reduceLeDiff, and_self, and_true, true_and, and_false,
                  false_and, ite_true, ite_false] at hq) <;>
               first
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht]; done)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht] <;> omega)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht] <;> split <;> omega)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht] <;> (repeat' split) <;> omega)))
  | `(tactic| tm $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               by_cases hq : lq (s.cpu i) = q <;> by_cases ht : (s.cpu i).l "tk" < t <;>
               (try simp only [lq, $hp:ident, Nat.reduceLeDiff, and_self, and_true, true_and, and_false,
                  false_and, ite_true, ite_false] at hq) <;>
               first
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht, $ls,*]; done)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht, $ls,*] <;> omega)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht, $ls,*] <;> split <;> omega)
                | (simp [term, ahead, spin, holding, inCrit, lq, rk, lp, CALLOUT_SECTION_MAX,
                    CALLOUT_RUN_MAX, CALLOUT_BATCH, $hp:ident, upd_apply, hq, ht, $ls,*] <;> (repeat' split) <;> omega)))

set_option maxHeartbeats 1600000 in
theorem term_own_0 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 0 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 23) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 0 .. 24 with hp
  · omega
  · tm hp with []
  · tm hp   -- 1
  · by_cases hc0 : (s.cpu i).l "op" = 0   -- 2
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 3
  · tm hp   -- 4
  · tm hp   -- 5
  · by_cases hc0 : (s.cpu i).l "op" = 1   -- 6
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 7
  · tm hp   -- 8
  · tm hp   -- 9
  · by_cases hc0 : (s.cpu i).l "now" < (s.cpu i).l "hm"   -- 10
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 11
  · tm hp   -- 12
  · tm hp   -- 13
  · by_cases hc0 : (s.cpu i).l "op" = 2   -- 14
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 15
  · tm hp   -- 16
  · tm hp   -- 17
  · by_cases hc0 : (s.cpu i).l "more" = 1   -- 18
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 19
  · tm hp   -- 20
  · tm hp   -- 21
  · tm hp   -- 22
  · by_cases hc0 : (s.cpu i).l "sv" = (s.cpu i).l "tk"   -- 23
    · tm hp with [hc0]
    · tm hp with [hc0]
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_24 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 24 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 47) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 24 .. 48 with hp
  · omega
  · tm hp   -- 24
  · tm hp   -- 25
  · tm hp   -- 26
  · by_cases hc0 : (s.cpu i).l "st" = 0   -- 27
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 28
  · tm hp   -- 29
  · tm hp   -- 30
  · tm hp   -- 31
  · tm hp   -- 32
  · tm hp   -- 33
  · tm hp   -- 34
  · by_cases hc0 : (s.cpu i).l "cu" = 0   -- 35
    · by_cases hc1 : (s.cpu i).l "due" = 0
      · by_cases hc2 : (s.cpu i).l "n" < 16
        · tm hp with [hc0, hc1, hc2]
        · tm hp with [hc0, hc1, hc2]
      · by_cases hc2 : (s.cpu i).l "n" < 16
        · tm hp with [hc0, hc1, hc2]
        · tm hp with [hc0, hc1, hc2]
    · by_cases hc1 : (s.cpu i).l "due" = 0
      · by_cases hc2 : (s.cpu i).l "n" < 16
        · tm hp with [hc0, hc1, hc2]
        · tm hp with [hc0, hc1, hc2]
      · by_cases hc2 : (s.cpu i).l "n" < 16
        · tm hp with [hc0, hc1, hc2]
        · tm hp with [hc0, hc1, hc2]
  · tm hp   -- 36
  · tm hp   -- 37
  · by_cases hc0 : (s.cpu i).l "now" < (s.cpu i).l "rd"   -- 38
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 39
  · by_cases hc0 : (s.cpu i).l "rd" < (s.cpu i).l "mn"   -- 40
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 41
  · tm hp   -- 42
  · tm hp   -- 43
  · tm hp   -- 44
  · tm hp   -- 45
  · tm hp   -- 46
  · tm hp   -- 47
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_48 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 48 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 71) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 48 .. 72 with hp
  · omega
  · by_cases hc0 : (s.cpu i).l "due" = 1   -- 48
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 49
  · tm hp   -- 50
  · tm hp   -- 51
  · tm hp   -- 52
  · by_cases hc0 : (s.cpu i).l "pv" = 0   -- 53
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 54
  · tm hp   -- 55
  · tm hp   -- 56
  · by_cases hc0 : (s.cpu i).l "nx" = 0   -- 57
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 58
  · tm hp   -- 59
  · tm hp   -- 60
  · tm hp   -- 61
  · tm hp   -- 62
  · tm hp   -- 63
  · tm hp   -- 64
  · tm hp   -- 65
  · tm hp   -- 66
  · by_cases hc0 : (s.cpu i).l "cu" = 0   -- 67
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 68
  · tm hp   -- 69
  · by_cases hc0 : (s.cpu i).l "now" < (s.cpu i).l "mn"   -- 70
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 71
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_72 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 72 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 95) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 72 .. 96 with hp
  · omega
  · tm hp   -- 72
  · tm hp   -- 73
  · tm hp   -- 74
  · tm hp   -- 75
  · tm hp   -- 76
  · tm hp   -- 77
  · by_cases hc0 : (s.cpu i).l "due" = 1   -- 78
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 79
  · tm hp   -- 80
  · tm hp   -- 81
  · tm hp   -- 82
  · tm hp   -- 83
  · tm hp   -- 84
  · tm hp   -- 85
  · tm hp   -- 86
  · by_cases hc0 : (s.cpu i).l "op" = 3   -- 87
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 88
  · by_cases hc0 : (s.cpu i).l "o" = 0   -- 89
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 90
  · tm hp   -- 91
  · tm hp   -- 92
  · tm hp   -- 93
  · tm hp   -- 94
  · tm hp   -- 95
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_96 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 96 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 119) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 96 .. 120 with hp
  · omega
  · by_cases hc0 : (s.cpu i).l "sv" = (s.cpu i).l "tk"   -- 96
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 97
  · tm hp   -- 98
  · tm hp   -- 99
  · tm hp   -- 100
  · by_cases hc0 : (s.cpu i).l "a" = 0   -- 101
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 102
  · tm hp   -- 103
  · tm hp   -- 104
  · tm hp   -- 105
  · tm hp   -- 106
  · tm hp   -- 107
  · tm hp   -- 108
  · tm hp   -- 109
  · tm hp   -- 110
  · by_cases hc0 : (s.cpu i).l "d" < (s.cpu i).l "mn"   -- 111
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 112
  · tm hp   -- 113
  · tm hp   -- 114
  · tm hp   -- 115
  · tm hp   -- 116
  · tm hp   -- 117
  · by_cases hc0 : (s.cpu i).l "cu" = 0   -- 118
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 119
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_120 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 120 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 143) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 120 .. 144 with hp
  · omega
  · tm hp   -- 120
  · tm hp   -- 121
  · tm hp   -- 122
  · tm hp   -- 123
  · tm hp   -- 124
  · tm hp   -- 125
  · tm hp   -- 126
  · tm hp   -- 127
  · tm hp   -- 128
  · by_cases hc0 : (s.cpu i).l "o" = 1   -- 129
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 130
  · tm hp   -- 131
  · tm hp   -- 132
  · by_cases hc0 : (s.cpu i).l "again" = 1   -- 133
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 134
  · tm hp   -- 135
  · tm hp   -- 136
  · tm hp   -- 137
  · tm hp   -- 138
  · by_cases hc0 : (s.cpu i).l "sv" = (s.cpu i).l "tk"   -- 139
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 140
  · tm hp   -- 141
  · tm hp   -- 142
  · tm hp   -- 143
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_144 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 144 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 167) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 144 .. 168 with hp
  · omega
  · by_cases hc0 : (s.cpu i).l "a" = 0   -- 144
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 145
  · tm hp   -- 146
  · tm hp   -- 147
  · by_cases hc0 : (s.cpu i).l "sc" = (s.cpu i).l "co"   -- 148
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 149
  · tm hp   -- 150
  · by_cases hc0 : (s.cpu i).l "pv" = 0   -- 151
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 152
  · tm hp   -- 153
  · tm hp   -- 154
  · by_cases hc0 : (s.cpu i).l "nx" = 0   -- 155
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 156
  · tm hp   -- 157
  · tm hp   -- 158
  · tm hp   -- 159
  · tm hp   -- 160
  · tm hp   -- 161
  · by_cases hc0 : (s.cpu i).l "rn" = (s.cpu i).l "co"   -- 162
    · tm hp with [hc0]
    · tm hp with [hc0]
  · tm hp   -- 163
  · tm hp   -- 164
  · tm hp   -- 165
  · tm hp   -- 166
  · tm hp   -- 167
  · omega

set_option maxHeartbeats 1600000 in
theorem term_own_168 (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q)
    (hr : 168 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 171) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  pc_cases (s.cpu i).pc : 168 .. 172 with hp
  · omega
  · tm hp   -- 168
  · tm hp   -- 169
  · tm hp   -- 170
  · tm hp   -- 171
  · omega

/-- A step of CPU `i`, of whatever instruction: its term does not
grow, and shrinks if `i` is ahead and its ticket is the owner's. The
owner word is the one before the step on both sides: a release, which
changes it, leaves the releaser holding nothing. -/
theorem term_own (q t : Nat) (i : Fin n) (v : Nat) (hnext : t < s.g "cl_next" q) :
    term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) ≤ term q t (s.g "cl_owner" q) (s.cpu i) ∧
    ((s.cpu i).l "tk" = s.g "cl_owner" q → 0 < term q t (s.g "cl_owner" q) (s.cpu i) →
      term q t (s.g "cl_owner" q) ((step prog s i v).cpu i) <
        term q t (s.g "cl_owner" q) (s.cpu i)) := by
  by_cases hN : (s.cpu i).pc < 172
  · by_cases h0 : (s.cpu i).pc ≤ 23
    · exact term_own_0 q t i v hnext ⟨by omega, h0⟩
    · by_cases h24 : (s.cpu i).pc ≤ 47
      · exact term_own_24 q t i v hnext ⟨by omega, h24⟩
      · by_cases h48 : (s.cpu i).pc ≤ 71
        · exact term_own_48 q t i v hnext ⟨by omega, h48⟩
        · by_cases h72 : (s.cpu i).pc ≤ 95
          · exact term_own_72 q t i v hnext ⟨by omega, h72⟩
          · by_cases h96 : (s.cpu i).pc ≤ 119
            · exact term_own_96 q t i v hnext ⟨by omega, h96⟩
            · by_cases h120 : (s.cpu i).pc ≤ 143
              · exact term_own_120 q t i v hnext ⟨by omega, h120⟩
              · by_cases h144 : (s.cpu i).pc ≤ 167
                · exact term_own_144 q t i v hnext ⟨by omega, h144⟩
                · exact term_own_168 q t i v hnext ⟨by omega, by omega⟩
  · have hnone : prog[(s.cpu i).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [progL_length]; omega
    simp only [step, hnone]
    exact ⟨Nat.le_refl _, fun _ h => absurd h (by
      have : ¬ holding (s.cpu i) := by unfold holding; omega
      simp [term, ahead, this])⟩


/-! ## The waiter's own spin -/

set_option hygiene false in
syntax "sp " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| sp $hp:ident) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               by_cases ho : (s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) <;>
               simp only [lq, $hp:ident, Nat.reduceLeDiff, and_self, and_true, true_and, and_false,
                  false_and, ite_true, ite_false] at ho <;>
               first
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho]; done)
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho] <;> omega)
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho] <;> (repeat' split) <;> omega)
                | (simp_all [spin, inCrit, lq, $hp:ident, upd_apply]; done)
                | (simp_all [spin, inCrit, lq, $hp:ident, upd_apply] <;> (repeat' split) <;> omega)))
  | `(tactic| sp $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               by_cases ho : (s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) <;>
               simp only [lq, $hp:ident, Nat.reduceLeDiff, and_self, and_true, true_and, and_false,
                  false_and, ite_true, ite_false] at ho <;>
               first
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho, $ls,*]; done)
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho, $ls,*] <;> omega)
                | (simp [spin, inCrit, lq, $hp:ident, upd_apply, ho, $ls,*] <;> (repeat' split) <;> omega)
                | (simp_all [spin, inCrit, lq, $hp:ident, upd_apply, $ls,*]; done)
                | (simp_all [spin, inCrit, lq, $hp:ident, upd_apply, $ls,*] <;> (repeat' split) <;> omega)))

theorem spin_own_run (k : Fin n) (v : Nat) (hr : 22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26)
    (hw' : ¬ inCrit ((step prog s k v).cpu k)) :
    lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
    ((step prog s k v).cpu k).l "tk" = (s.cpu k).l "tk" ∧
    (step prog s k v).g = s.g ∧
    spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) ≤
      spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) ∧
    ((s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
      spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) <
        spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)) := by
  revert hw'
  pc_cases (s.cpu k).pc : 22 .. 27 with hp
  · omega
  · sp hp   -- 22
  · by_cases hc0 : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- 23
    · sp hp with [hc0]
    · sp hp with [hc0]
  · sp hp   -- 24
  · sp hp   -- 25
  · sp hp   -- 26
  · omega

theorem spin_own_set (k : Fin n) (v : Nat) (hr : 95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 99)
    (hw' : ¬ inCrit ((step prog s k v).cpu k)) :
    lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
    ((step prog s k v).cpu k).l "tk" = (s.cpu k).l "tk" ∧
    (step prog s k v).g = s.g ∧
    spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) ≤
      spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) ∧
    ((s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
      spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) <
        spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)) := by
  revert hw'
  pc_cases (s.cpu k).pc : 95 .. 100 with hp
  · omega
  · sp hp   -- 95
  · by_cases hc0 : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- 96
    · sp hp with [hc0]
    · sp hp with [hc0]
  · sp hp   -- 97
  · sp hp   -- 98
  · sp hp   -- 99
  · omega

theorem spin_own_can (k : Fin n) (v : Nat) (hr : 138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 142)
    (hw' : ¬ inCrit ((step prog s k v).cpu k)) :
    lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
    ((step prog s k v).cpu k).l "tk" = (s.cpu k).l "tk" ∧
    (step prog s k v).g = s.g ∧
    spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) ≤
      spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) ∧
    ((s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
      spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) <
        spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)) := by
  revert hw'
  pc_cases (s.cpu k).pc : 138 .. 143 with hp
  · omega
  · sp hp   -- 138
  · by_cases hc0 : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- 139
    · sp hp with [hc0]
    · sp hp with [hc0]
  · sp hp   -- 140
  · sp hp   -- 141
  · sp hp   -- 142
  · omega


/-- A step of a CPU in a lock's spin that leaves it in the spin: the
lock and the ticket are the same, memory is untouched, and the spin's
count does not grow, and falls if the ticket is the owner's. -/
theorem spin_own (k : Fin n) (v : Nat) (hw : holding (s.cpu k) ∧ ¬ inCrit (s.cpu k))
    (hw' : ¬ inCrit ((step prog s k v).cpu k)) :
    lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
    ((step prog s k v).cpu k).l "tk" = (s.cpu k).l "tk" ∧
    (step prog s k v).g = s.g ∧
    spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) ≤
      spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) ∧
    ((s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
      spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s k v).cpu k) <
        spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)) := by
  have hpc : (22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26) ∨ (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 99) ∨
      (138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 142) := by
    have h1 := hw.1; have h2 := hw.2
    unfold holding at h1; unfold inCrit at h2; omega
  rcases hpc with h | h | h
  · exact spin_own_run k v h hw'
  · exact spin_own_set k v h hw'
  · exact spin_own_can k v h hw'

/-! ## The owner words -/

/-- The owner words are written by the three releases and by nothing
else: a check of the program's text. -/
def ownerCheck : Bool :=
  (List.range progL.length).all fun pc =>
    match progL[pc]? with
    | none => true
    | some ins =>
      match ins.wref? with
      | some r => r.name != "cl_owner" || pc == 75 || pc == 122 || pc == 165
      | none => true

set_option maxRecDepth 100000 in
theorem owner_check : ownerCheck = true := by decide +kernel

/-- A step leaves a lock's owner word as it was, or is the release of
that lock by the CPU inside its section, which then holds nothing. -/
theorem owner_step (i : Fin n) (v : Nat) (q : Nat) :
    (step prog s i v).g "cl_owner" q = s.g "cl_owner" q ∨
    (inCrit (s.cpu i) ∧ lq (s.cpu i) = q ∧
      (step prog s i v).g "cl_owner" q = s.g "cl_owner" q + 1 ∧
      ¬ holding ((step prog s i v).cpu i)) := by
  by_cases h75 : (s.cpu i).pc = 75
  · by_cases hq : (s.cpu i).l "me" = q
    · right; step_simp h75 prog_eq with [progL]
      simp [inCrit, holding, lq, h75, upd_apply, Store.set_def, hq]
    · left; step_simp h75 prog_eq with [progL]
      simp [Store.set_def, Ne.symm hq]
  by_cases h122 : (s.cpu i).pc = 122
  · by_cases hq : (s.cpu i).l "me" = q
    · right; step_simp h122 prog_eq with [progL]
      simp [inCrit, holding, lq, h122, upd_apply, Store.set_def, hq]
    · left; step_simp h122 prog_eq with [progL]
      simp [Store.set_def, Ne.symm hq]
  by_cases h165 : (s.cpu i).pc = 165
  · by_cases hq : (s.cpu i).l "cc" = q
    · right; step_simp h165 prog_eq with [progL]
      simp [inCrit, holding, lq, h165, upd_apply, Store.set_def, hq]
    · left; step_simp h165 prog_eq with [progL]
      simp [Store.set_def, Ne.symm hq]
  left
  rcases hins : prog[(s.cpu i).pc]? with _ | ins
  · unfold step; rw [hins]
  · refine step_g_frame prog s i v hins (fun r hr ⟨e, _⟩ => ?_)
    rw [prog_eq] at hins
    have hlt : (s.cpu i).pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 owner_check _ (List.mem_range.2 hlt)
    simp only [hins, hr, ← e, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    omega

/-! ## The ranking -/

theorem inSeg_of_inCrit {c : Cpu} (h : inCrit c) : inSeg c.pc := by
  unfold inCrit at h; unfold inSeg; omega

theorem term_le (q t o : Nat) (c : Cpu) : term q t o c ≤ 6 + CALLOUT_SECTION_MAX := by
  unfold term; split
  · split
    · rename_i hc; have := rk_le_section c (inSeg_of_inCrit hc); omega
    · have := spin_le o c; omega
  · omega

theorem term_pos {q t o : Nat} {c : Cpu} (h : ahead q t c) : 0 < term q t o c := by
  unfold term; simp only [h, ↓reduceIte]; split
  · rename_i hc; exact rk_pos c (inSeg_of_inCrit hc)
  · have := spin_pos o c; omega

theorem term_zero {q t o : Nat} {c : Cpu} (h : ¬ ahead q t c) : term q t o c = 0 := by
  unfold term; simp only [h, ↓reduceIte]

/-- Serving the next ticket does not raise the term of a CPU that is
not inside the section and whose ticket was not the one served
before. -/
theorem term_succ {q t o : Nat} {c : Cpu} (hc : ahead q t c → ¬ inCrit c ∧ c.l "tk" ≠ o) :
    term q t (o + 1) c ≤ term q t o c := by
  by_cases ha : ahead q t c
  · obtain ⟨h1, h2⟩ := hc ha
    unfold term; simp only [ha, h1, ↓reduceIte, spin_ne h2]
    have := spin_le (o + 1) c; omega
  · rw [term_zero ha]; exact Nat.zero_le _

/-- In a lock's spin: a ticket in hand, not yet inside the section. -/
def Waiting (k : Fin n) (s : Sys n) : Prop := holding (s.cpu k) ∧ ¬ inCrit (s.cpu k)

/-- The CPU the waiter waits on: the one whose ticket for the same
lock is the owner word's, in its spin or in the section. When that is
the waiter's own ticket it is the waiter. -/
def AwL (k : Fin n) (s : Sys n) (j : Fin n) : Prop :=
  holding (s.cpu j) ∧ lq (s.cpu j) = lq (s.cpu k) ∧
    (s.cpu j).l "tk" = s.g "cl_owner" (lq (s.cpu k))

/-- The rank: the waiter's own spin, and what each CPU ahead of it
has left. -/
def MeasW (k : Fin n) (s : Sys n) (m : Nat) : Prop :=
  m = spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) +
    cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))))

/-- **The ranking of the wait** (recipe 11): positive while the
waiter spins, raised by no step of any CPU, lowered by every step of
the CPU whose ticket is being served. -/
theorem wait_ranked (k : Fin n) :
    Ranked prog (init n) (Waiting k) (AwL k) (MeasW k) where
  pos := by
    intro s m _ _ hm
    rw [hm]; have := spin_pos (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k); omega
  step := by
    intro s m i v hr hP hm hP'
    subst hm
    obtain ⟨Q, hQ⟩ := inv_reach hr
    have hLk := (hQ.lock.2.1 k).1 hP.1
    by_cases hik : i = k
    · -- the waiter's own step, in the spin
      subst hik
      obtain ⟨hlq, htk, hg, hle, hlt⟩ := spin_own i v hP hP'.2
      refine ⟨_, rfl, ?_, fun hA => ?_⟩
      all_goals rw [hlq, htk, hg]
      · refine Nat.add_le_add hle (cpuSum_mono fun c => ?_)
        by_cases hci : c = i
        · subst hci
          rw [term_zero (by rw [← htk]; unfold ahead; omega)]; exact Nat.zero_le _
        · rw [step_other (s := s) i c v (Ne.symm hci)]
          exact Nat.le_refl _
      · refine Nat.add_lt_add_of_lt_of_le (hlt hA.2.2) (cpuSum_mono fun c => ?_)
        by_cases hci : c = i
        · subst hci
          rw [term_zero (by rw [← htk]; unfold ahead; omega)]; exact Nat.zero_le _
        · rw [step_other (s := s) i c v (Ne.symm hci)]
          exact Nat.le_refl _
    · -- another CPU's step
      have hk : (step prog s i v).cpu k = s.cpu k := step_other i k v hik
      have hoth : ∀ c, c ≠ i → (step prog s i v).cpu c = s.cpu c :=
        fun c hc => step_other i c v (Ne.symm hc)
      have hown := term_own (lq (s.cpu k)) ((s.cpu k).l "tk") i v hLk.2
      -- a CPU ahead whose ticket is the owner's
      have hahead : holding (s.cpu i) → lq (s.cpu i) = lq (s.cpu k) →
          (s.cpu i).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
          ahead (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) := by
        intro h1 h2 h3
        have hne := hQ.lock.2.2 i k hik h1 hP.1 h2
        exact ⟨h1, h2, by omega⟩
      refine ⟨_, rfl, ?_⟩
      rw [hk]
      rcases owner_step (s := s) i v (lq (s.cpu k)) with ho | ⟨hci, hqi, ho, hnh⟩
      · rw [ho]
        have hterm : ∀ c, term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))
            ((step prog s i v).cpu c) ≤
            term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))) (s.cpu c) := by
          intro c
          by_cases hc : c = i
          · subst hc; exact hown.1
          · rw [hoth c hc]; exact Nat.le_refl _
        refine ⟨Nat.add_le_add_left (cpuSum_mono hterm) _, fun hA => ?_⟩
        exact Nat.add_lt_add_left (cpuSum_lt hterm i
          (hown.2 hA.2.2 (term_pos (hahead hA.1 hA.2.1 hA.2.2)))) _
      · -- the release of the waiter's lock: the next ticket is served
        rw [ho]
        have htki : (s.cpu i).l "tk" = s.g "cl_owner" (lq (s.cpu k)) := by
          have := (hQ.lock.2.1 i).2.2 hci; rw [hqi] at this; exact this
        have hai := hahead (holding_of_inCrit hci) hqi htki
        have hkne : (s.cpu k).l "tk" ≠ s.g "cl_owner" (lq (s.cpu k)) := by
          have := hai.2.2; omega
        have hterm : ∀ c, term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)) + 1)
            ((step prog s i v).cpu c) ≤
            term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))) (s.cpu c) := by
          intro c
          by_cases hc : c = i
          · subst hc
            rw [term_zero (fun h => hnh h.1)]; exact Nat.zero_le _
          · rw [hoth c hc]
            refine term_succ (fun ha => ⟨fun hcc => ?_, fun he => ?_⟩)
            · exact hc (hQ.lock.mutex c i hcc hci (ha.2.1.trans hqi.symm))
            · exact hQ.lock.2.2 c i hc ha.1 (holding_of_inCrit hci) (ha.2.1.trans hqi.symm)
                (he.trans htki.symm)
        have hlt : term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)) + 1)
            ((step prog s i v).cpu i) <
            term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))) (s.cpu i) := by
          rw [term_zero (fun h => hnh h.1)]; exact term_pos hai
        have hsp : spin (s.g "cl_owner" (lq (s.cpu k)) + 1) (s.cpu k) ≤
            spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) := by
          rw [spin_ne hkne]; exact spin_le _ _
        have := cpuSum_lt hterm i hlt
        exact ⟨by omega, fun _ => by omega⟩

/-! ## The bound -/

theorem sum_le_pred {α : Type} (f : α → Nat) (B : Nat) (k : α) (hk : f k = 0) :
    ∀ (L : List α), k ∈ L → (∀ a ∈ L, f a ≤ B) → (L.map f).sum + B ≤ L.length * B
  | [], h, _ => by simp at h
  | a :: L, h, hb => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases ha : a = k
    · have := sum_map_le_mul f B L (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      rw [ha, hk]; omega
    · have hkL : k ∈ L := (List.mem_cons.1 h).resolve_left (fun e => ha e.symm)
      have := sum_le_pred f B k hk L hkL (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      have := hb a List.mem_cons_self
      omega

/-- The wait for a callout lock, in steps of the CPUs awaited: the
waiter's own spin once served, and a spin and a section for each of
the other CPUs. -/
def CALLOUT_WAIT_MAX (n : Nat) : Nat := 6 + (n - 1) * (6 + CALLOUT_SECTION_MAX)

/-- **The callout lock's wait is bounded.** A CPU with a ticket for a
callout lock, in its spin: along any execution, the CPUs whose
tickets are served before it is inside the section (each in turn, and
at last itself) take at most `CALLOUT_WAIT_MAX n` steps. So a
segment waits behind at most n - 1 tenures, each a spin's end and a
section: the ticket lock's order, of this lock. -/
theorem lock_wait_bounded (k : Fin n) (hr : Reach prog (init n) s)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (Waiting k) (AwL k) s σ c) :
    c ≤ CALLOUT_WAIT_MAX n := by
  have hb := (wait_ranked k).bound hr rfl ha
  have hsp := spin_le (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)
  have hsum : cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))) +
      (6 + CALLOUT_SECTION_MAX) ≤ n * (6 + CALLOUT_SECTION_MAX) := by
    have := sum_le_pred (fun c => term (lq (s.cpu k)) ((s.cpu k).l "tk")
      (s.g "cl_owner" (lq (s.cpu k))) (s.cpu c)) (6 + CALLOUT_SECTION_MAX) k
      (term_zero (by unfold ahead; omega)) (List.finRange n) (List.mem_finRange k)
      (fun a _ => term_le _ _ _ _)
    rwa [List.length_finRange] at this
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  unfold CALLOUT_WAIT_MAX
  have hmul : n * (6 + CALLOUT_SECTION_MAX) =
      (n - 1) * (6 + CALLOUT_SECTION_MAX) + (6 + CALLOUT_SECTION_MAX) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.succ_mul]
  omega

/-- The same as an expression in n tenures: with the waiter's own
section, a callout segment from its ticket to its unmask is within n
times a spin's end and a section. -/
theorem wait_and_section (hn : 1 ≤ n) :
    CALLOUT_WAIT_MAX n + CALLOUT_SECTION_MAX = n * (6 + CALLOUT_SECTION_MAX) := by
  unfold CALLOUT_WAIT_MAX
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Nat.succ_mul]; omega

/-! No `sorry` beneath the theorem. -/

/-- info: 'Time.Callout.lock_wait_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_wait_bounded

end Time.Callout
