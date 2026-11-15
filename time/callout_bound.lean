-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_cap
import model.Progress

/-!
# time/callout_bound.lean

The callout's masked sections bounded (PLAN.md, X11d; X10's row 20):
of time/callout.lean's program, for any number of CPUs, a CPU whose
ticket for a callout lock has been served leaves the section and
unmasks within a constant of its own steps, on every schedule,
whatever the other CPUs do between them:

* `set_bounded`: `callout_set`, from its first instruction under the
  lock (pc 73) to past its `intr_restore`, at most
  `CALLOUT_SET_MAX = 22 + 6 * CALLOUTS_MAX` own steps: the walk to
  the callout's place makes one trip, six instructions, a callout of
  the CPU's list;
* `cancel_bounded`: `callout_cancel`, from pc 121, at most
  `CALLOUT_CANCEL_MAX = 21 + 5 * CALLOUTS_MAX`: its walk to the
  callout, five instructions a trip;
* `run_bounded`: one round of `callout_run_due`, from pc 29, at most
  `CALLOUT_RUN_MAX = 22`, to past its `intr_restore` (pc 50). The
  callout's function is not in it: it is called after the unmask
  (PLAN.md, X12a (i); before, 19 with the function one step under
  the lock). The pass unmasks between callouts, so a round is a
  masked segment. A round of the cancel that goes back to wait for a
  function is a segment of its own, within `CALLOUT_CANCEL_MAX`.

`CALLOUT_SECTION_MAX` is the largest, `callout_set`'s.

The ranking (model/Progress.lean, recipe 11; `seg_ranked`). In the
walks it is the pc's distance to the end plus a trip's length for
each callout of the list from the cursor on: the list's length less
the cursor's place in it (`pos`), which the invariant's `Walk` says
is the length passed (`walk_pos`), and which the load of the next
link raises by one (`prefix_pos`). The list is the invariant's
(callout_inv.lean, `Inv.chain`), its length at most CALLOUTS_MAX
(callout_cap.lean, `armed_capped`). A step of the CPU itself is
checked instruction by instruction (`own_run`, `own_set`,
`own_can`). A step of another CPU leaves the section's CPU alone,
and leaves the list its walk is on as it was (`list_other`): every
instruction but five keeps every list (`inv_keep`), and the five
stores to a head or a link are made inside a section of another
lock, to another list's head or to a callout on another list.

What is not here. The wait for the lock: the masked segment begins
at the `intr_disable` before the ticket is taken, and a CPU spins,
masked, until the tickets ahead of its own have been served. By the
ticket lock's order those are at most n - 1 tenures, each within
`CALLOUT_SECTION_MAX` of its holder's steps once served; that is
whole2_live.lean's `tenure_bounded` for the run queue's lock and is
not proved of this one (PLAN.md, X11d). The function's own run, a
wake or `sleepq_kick`, is no longer part of a callout segment: it
runs unmasked, outside the lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## A place in a list -/

/-- The place of `x` in a list: its length if `x` is not in it. -/
def pos (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: L => if a = x then 0 else pos x L + 1

theorem pos_lt {x : Nat} : ∀ {L : List Nat}, x ∈ L → pos x L < L.length
  | [], h => by simp at h
  | a :: L, h => by
    simp only [pos, List.length_cons]
    split
    · omega
    · rename_i hne
      rcases List.mem_cons.1 h with e | e
      · exact absurd e.symm hne
      · have := pos_lt e; omega

theorem pos_out {x : Nat} : ∀ {L : List Nat}, x ∉ L → pos x L = L.length
  | [], _ => rfl
  | a :: L, h => by
    have hne : ¬ a = x := fun e => h (by rw [← e]; exact List.mem_cons.2 (Or.inl rfl))
    have := pos_out (L := L) (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [pos, hne, ↓reduceIte, List.length_cons, this]

theorem pos_split {x : Nat} : ∀ {A : List Nat} (B : List Nat), x ∉ A →
    pos x (A ++ x :: B) = A.length
  | [], B, _ => by simp [pos]
  | a :: A, B, h => by
    have hne : ¬ a = x := fun e => h (by rw [← e]; exact List.mem_cons.2 (Or.inl rfl))
    have := pos_split (A := A) B (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [List.cons_append, pos, hne, ↓reduceIte, this, List.length_cons]

theorem mid_notin {b : Nat} {B : List Nat} : ∀ {A : List Nat}, (A ++ b :: B).Nodup → b ∉ A
  | [], _ => by simp
  | a :: A, h => by
    rw [List.cons_append, List.nodup_cons] at h
    intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact h.1 (by rw [← e]; exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
    · exact mid_notin h.2 e

theorem last0_split : ∀ {A : List Nat}, A ≠ [] → ∃ A0 x, A = A0 ++ [x] ∧ x = last0 A
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | a :: b :: r, _ => by
    obtain ⟨A0, x, e, hx⟩ := last0_split (A := b :: r) (by simp)
    exact ⟨a :: A0, x, by rw [e]; rfl, hx⟩

/-- The cursor's place is the length passed. -/
theorem walk_pos {L A B : List Nat} {pv cu : Nat} (hw : Walk L pv cu A B) (hnd : L.Nodup)
    (h0 : (0 : Nat) ∉ L) : pos cu L = A.length := by
  obtain ⟨rfl, -, rfl⟩ := hw
  cases B with
  | nil =>
    have h0' : (0 : Nat) ∉ A := by simpa using h0
    simp [head0, pos_out h0']
  | cons b B => exact pos_split B (mid_notin hnd)

/-- The place of the last callout passed is one short of the length
passed. -/
theorem prefix_pos {A B : List Nat} (hne : A ≠ []) (hnd : (A ++ B).Nodup) :
    pos (last0 A) (A ++ B) + 1 = A.length := by
  obtain ⟨A0, x, rfl, hx⟩ := last0_split hne
  rw [← hx]
  have e2 : A0 ++ [x] ++ B = A0 ++ x :: B := by simp
  rw [e2] at hnd ⊢
  rw [pos_split B (mid_notin hnd)]
  simp

/-- A cursor that is not null is on the list. -/
theorem walk_mem {L A B : List Nat} {pv cu : Nat} (hw : Walk L pv cu A B) (hcu : cu ≠ 0) :
    cu ∈ L := by
  obtain ⟨rfl, -, rfl⟩ := hw
  cases B with
  | nil => exact absurd rfl hcu
  | cons b B => exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))

/-! ## The ranking -/

/-- The callouts of `L` from `x` on. -/
def rem (L : List Nat) (x : Nat) : Nat := L.length - pos x L

/-- A masked section with the ticket served: the pass's round from
its first load to its `intr_restore`, `callout_set`'s, the cancel's. -/
def inSeg (p : Nat) : Prop := (29 ≤ p ∧ p ≤ 50) ∨ (73 ≤ p ∧ p ≤ 102) ∨ (121 ≤ p ∧ p ≤ 147)

/-- Steps left to the unmask, at most, with `L` the list walked. -/
def rk (L : List Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 50 then 51 - c.pc
  else if c.pc ≤ 86 then (95 - c.pc) + 6 * L.length
  else if c.pc = 87 then 8 + (if c.l "go" = 1 then 6 * rem L (c.l "cu") else 0)
  else if c.pc = 88 then 7 + 6 * rem L (c.l "cu")
  else if c.pc = 89 then 6 + 6 * rem L (c.l "cu")
  else if c.pc = 90 then 11
  else if c.pc = 91 then 10 + (if c.l "go" = 1 then 6 * rem L (c.l "cu") else 0)
  else if c.pc = 92 then 5 + 6 * rem L (c.l "cu")
  else if c.pc = 93 then 4 + 6 * rem L (c.l "cu")
  else if c.pc = 94 then 9 + (if c.l "go" = 1 then 6 * rem L (c.l "cu") else 0)
  else if c.pc ≤ 98 then 102 - c.pc
  else if c.pc ≤ 102 then 103 - c.pc
  else if c.pc ≤ 125 then (142 - c.pc) + 5 * L.length
  else if c.pc = 126 then 5 + (if c.l "go" = 1 then 11 + 5 * rem L (c.l "cu") else 0)
  else if c.pc = 127 then 15 + 5 * rem L (c.l "cu")
  else if c.pc ≤ 130 then 142 - c.pc
  else if c.pc = 131 then 11
  else if c.pc ≤ 136 then 143 - c.pc
  else if c.pc = 137 then 14 + 5 * rem L (c.l "cu")
  else if c.pc = 138 then 13 + 5 * rem L (c.l "cu")
  else if c.pc = 139 then 6 + (if c.l "go" = 1 then 11 + 5 * rem L (c.l "cu") else 0)
  else if c.pc = 140 then 4
  else 148 - c.pc

set_option hygiene false in
/-- One step of the section's CPU: the lock is the same and the rank
is lower. -/
syntax "ck " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ck $hp:ident) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               first
                | (simp [rk, rem, lq, inSeg, $hp:ident, upd_apply]; done)
                | (simp [rk, rem, lq, inSeg, $hp:ident, upd_apply] <;> omega)))
  | `(tactic| ck $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               first
                | (simp [rk, rem, lq, inSeg, $hp:ident, upd_apply, $ls,*]; done)
                | (simp [rk, rem, lq, inSeg, $hp:ident, upd_apply, $ls,*] <;> omega)))

theorem own_run (L : List Nat) (k : Fin n) (v : Nat)
    (hr : 29 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 50)
    : inSeg ((step prog s k v).cpu k).pc →
      lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
      rk L ((step prog s k v).cpu k) < rk L (s.cpu k) := by
  pc_cases (s.cpu k).pc : 29 .. 51 with hp
  · omega
  · ck hp   -- 29
  · ck hp   -- 30
  · by_cases hc : (s.cpu k).l "rc" = 0   -- 31
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 32
  · ck hp   -- 33
  · by_cases hc : (s.cpu k).l "now" < (s.cpu k).l "rd"   -- 34
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 35
  · ck hp   -- 36
  · ck hp   -- 37
  · by_cases hc : (s.cpu k).l "due" = 1   -- 38
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 39
  · ck hp   -- 40
  · ck hp   -- 41
  · ck hp   -- 42
  · ck hp   -- 43
  · ck hp   -- 44
  · ck hp   -- 45
  · ck hp   -- 46
  · ck hp   -- 47
  · ck hp   -- 48
  · ck hp   -- 49
  · ck hp   -- 50
  · omega

theorem own_set (L : List Nat) (k : Fin n) (v : Nat)
    (hr : 73 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 102)
    (f89 : (s.cpu k).pc = 89 → pos ((s.cpu k).l "cu") L < L.length)
    (f93 : (s.cpu k).pc = 93 → (s.cpu k).l "go" = 1 ∧ pos ((s.cpu k).l "cu") L < L.length ∧
      pos (s.g "cnext" ((s.cpu k).l "cu")) L = pos ((s.cpu k).l "cu") L + 1)
    : inSeg ((step prog s k v).cpu k).pc →
      lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
      rk L ((step prog s k v).cpu k) < rk L (s.cpu k) := by
  pc_cases (s.cpu k).pc : 73 .. 103 with hp
  · omega
  · ck hp   -- 73
  · by_cases hc : (s.cpu k).l "a" = 0   -- 74
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 75
  · ck hp   -- 76
  · ck hp   -- 77
  · ck hp   -- 78
  · ck hp   -- 79
  · ck hp   -- 80
  · ck hp   -- 81
  · ck hp   -- 82
  · ck hp   -- 83
  · ck hp   -- 84
  · ck hp   -- 85
  · ck hp   -- 86
  · by_cases hcu : (s.cpu k).l "cu" = 0   -- 87
    · by_cases hgo : (s.cpu k).l "go" = 1
      · ck hp with [hcu, hgo]
      · ck hp with [hcu, hgo]
    · by_cases hgo : (s.cpu k).l "go" = 1
      · ck hp with [hcu, hgo]
      · ck hp with [hcu, hgo]
  · ck hp   -- 88
  · have f := f89 hp
    by_cases hc : (s.cpu k).l "d" < (s.cpu k).l "cd"   -- 89
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 90
  · ck hp   -- 91
  · ck hp   -- 92
  · obtain ⟨hgo, f, hnx⟩ := f93 hp
    ck hp with [hgo, hnx]   -- 93
  · ck hp   -- 94
  · ck hp   -- 95
  · by_cases hc : (s.cpu k).l "pv" = 0   -- 96
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 97
  · ck hp   -- 98
  · ck hp   -- 99
  · ck hp   -- 100
  · ck hp   -- 101
  · ck hp   -- 102
  · omega

theorem own_can (L : List Nat) (k : Fin n) (v : Nat)
    (hr : 121 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 147)
    (f136 : (s.cpu k).pc = 136 → (s.cpu k).l "go" = 0)
    (f138 : (s.cpu k).pc = 138 → (s.cpu k).l "go" = 1 ∧ pos ((s.cpu k).l "cu") L < L.length ∧
      pos (s.g "cnext" ((s.cpu k).l "cu")) L = pos ((s.cpu k).l "cu") L + 1)
    : inSeg ((step prog s k v).cpu k).pc →
      lq ((step prog s k v).cpu k) = lq (s.cpu k) ∧
      rk L ((step prog s k v).cpu k) < rk L (s.cpu k) := by
  pc_cases (s.cpu k).pc : 121 .. 148 with hp
  · omega
  · ck hp   -- 121
  · by_cases hc : (s.cpu k).l "a" = 0   -- 122
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 123
  · ck hp   -- 124
  · ck hp   -- 125
  · by_cases hcu : (s.cpu k).l "cu" = 0   -- 126
    · by_cases hgo : (s.cpu k).l "go" = 1
      · ck hp with [hcu, hgo]
      · ck hp with [hcu, hgo]
    · by_cases hgo : (s.cpu k).l "go" = 1
      · ck hp with [hcu, hgo]
      · ck hp with [hcu, hgo]
  · by_cases hc : (s.cpu k).l "cu" = (s.cpu k).l "co"   -- 127
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 128
  · by_cases hc : (s.cpu k).l "pv" = 0   -- 129
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 130
  · ck hp   -- 131
  · ck hp   -- 132
  · ck hp   -- 133
  · ck hp   -- 134
  · ck hp   -- 135
  · have hgo := f136 hp
    ck hp with [hgo]   -- 136
  · ck hp   -- 137
  · obtain ⟨hgo, f, hnx⟩ := f138 hp
    ck hp with [hgo, hnx]   -- 138
  · ck hp   -- 139
  · ck hp   -- 140
  · ck hp   -- 141
  · by_cases hc : (s.cpu k).l "rn" = (s.cpu k).l "co"   -- 142
    · ck hp with [hc]
    · ck hp with [hc]
  · ck hp   -- 143
  · ck hp   -- 144
  · ck hp   -- 145
  · ck hp   -- 146
  · ck hp   -- 147
  · omega


/-! ## Positive inside -/

macro "rp " hp:ident : tactic =>
  `(tactic| first
     | (simp [rk, $hp:ident]; done)
     | (simp [rk, $hp:ident] <;> omega)
     | (simp [rk, $hp:ident] <;> split <;> omega))

theorem rk_pos_run (L : List Nat) (c : Cpu) (hr : 29 ≤ c.pc ∧ c.pc ≤ 50) : 0 < rk L c := by
  pc_cases c.pc : 29 .. 51 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos_set (L : List Nat) (c : Cpu) (hr : 73 ≤ c.pc ∧ c.pc ≤ 102) : 0 < rk L c := by
  pc_cases c.pc : 73 .. 103 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos_can (L : List Nat) (c : Cpu) (hr : 121 ≤ c.pc ∧ c.pc ≤ 147) : 0 < rk L c := by
  pc_cases c.pc : 121 .. 148 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos (L : List Nat) (c : Cpu) (h : inSeg c.pc) : 0 < rk L c := by
  rcases h with h | h | h
  · exact rk_pos_run L c h
  · exact rk_pos_set L c h
  · exact rk_pos_can L c h

/-! ## The lists under a step -/

theorem inv_keep {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat)
    (h5 : (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 97 ∧ (s.cpu k).pc ≠ 99 ∧ (s.cpu k).pc ≠ 130 ∧
      (s.cpu k).pc ≠ 132) : Inv (step prog s k v) Q := by
  pc_cases (s.cpu k).pc : 152 with hp
  · exact st_0 h k v hp
  · exact st_1 h k v hp
  · exact st_2 h k v hp
  · exact st_3 h k v hp
  · exact st_4 h k v hp
  · exact st_5 h k v hp
  · exact st_6 h k v hp
  · exact st_7 h k v hp
  · exact st_8 h k v hp
  · exact st_9 h k v hp
  · exact st_10 h k v hp
  · exact st_11 h k v hp
  · exact st_12 h k v hp
  · exact st_13 h k v hp
  · exact st_14 h k v hp
  · exact st_15 h k v hp
  · exact st_16 h k v hp
  · exact st_17 h k v hp
  · exact st_18 h k v hp
  · exact st_19 h k v hp
  · exact st_20 h k v hp
  · exact st_21 h k v hp
  · exact st_22 h k v hp
  · exact st_23 h k v hp
  · exact st_24 h k v hp
  · exact st_25 h k v hp
  · exact st_26 h k v hp
  · exact st_27 h k v hp
  · exact st_28 h k v hp
  · exact st_29 h k v hp
  · exact st_30 h k v hp
  · exact st_31 h k v hp
  · exact st_32 h k v hp
  · exact st_33 h k v hp
  · exact st_34 h k v hp
  · exact st_35 h k v hp
  · exact st_36 h k v hp
  · exact st_37 h k v hp
  · exact st_38 h k v hp
  · exact st_39 h k v hp
  · omega
  · exact st_41 h k v hp
  · exact st_42 h k v hp
  · exact st_43 h k v hp
  · exact st_44 h k v hp
  · exact st_45 h k v hp
  · exact st_46 h k v hp
  · exact st_47 h k v hp
  · exact st_48 h k v hp
  · exact st_49 h k v hp
  · exact st_50 h k v hp
  · exact st_51 h k v hp
  · exact st_52 h k v hp
  · exact st_53 h k v hp
  · exact st_54 h k v hp
  · exact st_55 h k v hp
  · exact st_56 h k v hp
  · exact st_57 h k v hp
  · exact st_58 h k v hp
  · exact st_59 h k v hp
  · exact st_60 h k v hp
  · exact st_61 h k v hp
  · exact st_62 h k v hp
  · exact st_63 h k v hp
  · exact st_64 h k v hp
  · exact st_65 h k v hp
  · exact st_66 h k v hp
  · exact st_67 h k v hp
  · exact st_68 h k v hp
  · exact st_69 h k v hp
  · exact st_70 h k v hp
  · exact st_71 h k v hp
  · exact st_72 h k v hp
  · exact st_73 h k v hp
  · exact st_74 h k v hp
  · exact st_75 h k v hp
  · exact st_76 h k v hp
  · exact st_77 h k v hp
  · exact st_78 h k v hp
  · exact st_79 h k v hp
  · exact st_80 h k v hp
  · exact st_81 h k v hp
  · exact st_82 h k v hp
  · exact st_83 h k v hp
  · exact st_84 h k v hp
  · exact st_85 h k v hp
  · exact st_86 h k v hp
  · exact st_87 h k v hp
  · exact st_88 h k v hp
  · exact st_89 h k v hp
  · exact st_90 h k v hp
  · exact st_91 h k v hp
  · exact st_92 h k v hp
  · exact st_93 h k v hp
  · exact st_94 h k v hp
  · exact st_95 h k v hp
  · exact st_96 h k v hp
  · omega
  · exact st_98 h k v hp
  · omega
  · exact st_100 h k v hp
  · exact st_101 h k v hp
  · exact st_102 h k v hp
  · exact st_103 h k v hp
  · exact st_104 h k v hp
  · exact st_105 h k v hp
  · exact st_106 h k v hp
  · exact st_107 h k v hp
  · exact st_108 h k v hp
  · exact st_109 h k v hp
  · exact st_110 h k v hp
  · exact st_111 h k v hp
  · exact st_112 h k v hp
  · exact st_113 h k v hp
  · exact st_114 h k v hp
  · exact st_115 h k v hp
  · exact st_116 h k v hp
  · exact st_117 h k v hp
  · exact st_118 h k v hp
  · exact st_119 h k v hp
  · exact st_120 h k v hp
  · exact st_121 h k v hp
  · exact st_122 h k v hp
  · exact st_123 h k v hp
  · exact st_124 h k v hp
  · exact st_125 h k v hp
  · exact st_126 h k v hp
  · exact st_127 h k v hp
  · exact st_128 h k v hp
  · exact st_129 h k v hp
  · omega
  · exact st_131 h k v hp
  · omega
  · exact st_133 h k v hp
  · exact st_134 h k v hp
  · exact st_135 h k v hp
  · exact st_136 h k v hp
  · exact st_137 h k v hp
  · exact st_138 h k v hp
  · exact st_139 h k v hp
  · exact st_140 h k v hp
  · exact st_141 h k v hp
  · exact st_142 h k v hp
  · exact st_143 h k v hp
  · exact st_144 h k v hp
  · exact st_145 h k v hp
  · exact st_146 h k v hp
  · exact st_147 h k v hp
  · exact st_148 h k v hp
  · exact st_149 h k v hp
  · exact st_150 h k v hp
  · exact st_151 h k v hp
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [progL_length]; omega
    simp only [step, hnone]; exact h


/-- The invariant's lists are memory's, so two witnesses agree. -/
theorem Q_unique {Q Q' : Nat → List Nat} (h : Inv s Q) (h' : Inv s Q') (c : Nat) : Q' c = Q c :=
  (list_is h (h'.chain c))

theorem step_other (j k : Fin n) (v : Nat) (hjk : j ≠ k) :
    (step prog s j v).cpu k = s.cpu k := by
  unfold step
  split
  · rfl
  · simp [upd_apply, Ne.symm hjk]
  · simp [Ne.symm hjk]
  · simp [Ne.symm hjk]

/-- A list's chain after a store to another list's head. -/
theorem chain_set_head {g : Store} {q : Nat} {M : List Nat}
    (hc : Chain (Nxt g) (g "chead" q) M) (i x : Nat) (hi : q ≠ i) :
    Chain (Nxt (g.set "chead" i x)) ((g.set "chead" i x) "chead" q) M := by
  have e : (g.set "chead" i x) "chead" q = g "chead" q := by simp [Store.set_def, hi]
  rw [e]
  exact hc.congr_on fun a _ b => by simp [Nxt, Store.set_def]

/-- A list's chain after a store to the link of a callout off it. -/
theorem chain_set_next {g : Store} {q : Nat} {M : List Nat}
    (hc : Chain (Nxt g) (g "chead" q) M) (a x : Nat) (ha : a ∉ M) :
    Chain (Nxt (g.set "cnext" a x)) ((g.set "cnext" a x) "chead" q) M := by
  have e : (g.set "cnext" a x) "chead" q = g "chead" q := by simp [Store.set_def]
  rw [e]
  exact hc.congr_on fun b hb c => by
    have : b ≠ a := fun e => ha (e ▸ hb)
    simp [Nxt, Store.set_def, this]

/-- **Another CPU's step leaves a section's list as it was.** -/
theorem list_other {Q Q' : Nat → List Nat} (h : Inv s Q) (j k : Fin n) (hjk : j ≠ k)
    (hk : inCrit (s.cpu k)) (v : Nat) (h' : Inv (step prog s j v) Q') :
    Q' (lq (s.cpu k)) = Q (lq (s.cpu k)) := by
  by_cases h5 : (s.cpu j).pc ≠ 40 ∧ (s.cpu j).pc ≠ 97 ∧ (s.cpu j).pc ≠ 99 ∧ (s.cpu j).pc ≠ 130 ∧
      (s.cpu j).pc ≠ 132
  · exact Q_unique (inv_keep h j v h5) h' _
  · have hc := h.cpu j
    have hne : inCrit (s.cpu j) → lq (s.cpu k) ≠ lq (s.cpu j) := fun hj e =>
      hjk (h.lock.mutex j k hj hk e.symm)
    have hoff : ∀ x, x ∈ Q (lq (s.cpu j)) → inCrit (s.cpu j) → x ∉ Q (lq (s.cpu k)) :=
      fun x hx hj hx' => hne hj (((h.mem _ x hx').2).symm.trans (h.mem _ x hx).2)
    refine (list_is h' ?_).symm
    have hp : (s.cpu j).pc = 40 ∨ (s.cpu j).pc = 97 ∨ (s.cpu j).pc = 99 ∨ (s.cpu j).pc = 130 ∨
        (s.cpu j).pc = 132 := by omega
    rcases hp with hp | hp | hp | hp | hp
    · have hi : prog[(s.cpu j).pc]? = some (.store (Ref.at "chead" (.var "me")) (.var "nx")) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi]
      have hj : inCrit (s.cpu j) := by unfold inCrit; omega
      have := hne hj
      rw [lq_me (c := s.cpu j) (by omega)] at this
      exact chain_set_head (h.chain _) _ _ this
    · have hi : prog[(s.cpu j).pc]? = some (.store (Ref.at "chead" (.var "me")) (.var "co")) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi]
      have hj : inCrit (s.cpu j) := by unfold inCrit; omega
      have := hne hj
      rw [lq_me (c := s.cpu j) (by omega)] at this
      exact chain_set_head (h.chain _) _ _ this
    · have hi : prog[(s.cpu j).pc]? = some (.store (Ref.at "cnext" (.var "pv")) (.var "co")) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi]
      have hj : inCrit (s.cpu j) := by unfold inCrit; omega
      obtain ⟨A, B, hw, -⟩ := hc.sWalk (by omega)
      have hpv := hc.sPvM hp
      have hA : A ≠ [] := fun e => hpv (by rw [hw.2.1, e]; rfl)
      have hmem : (s.cpu j).l "pv" ∈ Q (lq (s.cpu j)) := by
        rw [lq_me (c := s.cpu j) (by omega), hc.me (by omega), hw.1, hw.2.1]
        exact List.mem_append.2 (Or.inl (last0_mem hA))
      exact chain_set_next (h.chain _) _ _ (hoff _ hmem hj)
    · have hi : prog[(s.cpu j).pc]? = some (.store (Ref.at "chead" (.var "cc")) (.var "nx")) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi]
      have hj : inCrit (s.cpu j) := by unfold inCrit; omega
      have := hne hj
      rw [lq_cc (c := s.cpu j) (by omega) (by omega)] at this
      exact chain_set_head (h.chain _) _ _ this
    · have hi : prog[(s.cpu j).pc]? = some (.store (Ref.at "cnext" (.var "pv")) (.var "nx")) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi]
      have hj : inCrit (s.cpu j) := by unfold inCrit; omega
      obtain ⟨A, B, hw, -⟩ := hc.cWalk (by omega) (by unfold cancelDone; omega)
      have hpv := hc.cPvM hp
      have hA : A ≠ [] := fun e => hpv (by rw [hw.2.1, e]; rfl)
      have hmem : (s.cpu j).l "pv" ∈ Q (lq (s.cpu j)) := by
        rw [lq_cc (c := s.cpu j) (by omega) (by omega), hw.1, hw.2.1]
        exact List.mem_append.2 (Or.inl (last0_mem hA))
      exact chain_set_next (h.chain _) _ _ (hoff _ hmem hj)

/-! ## The ranking is one -/

/-- Outside the lock the rank reads no list. -/
theorem rk_out (L L' : List Nat) {c : Cpu} (hs : inSeg c.pc) (hc : ¬ inCrit c) :
    rk L c = rk L' c := by
  have hp : c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 101 ∨ c.pc = 102 ∨ c.pc = 146 ∨ c.pc = 147 := by
    unfold inSeg at hs; unfold inCrit at hc; omega
  rcases hp with hp | hp | hp | hp | hp | hp <;> simp [rk, hp]

/-- Nor after a store that changes one. -/
theorem rk_five (L L' : List Nat) {c : Cpu}
    (hp : c.pc = 41 ∨ c.pc = 98 ∨ c.pc = 100 ∨ c.pc = 131 ∨ c.pc = 133) : rk L c = rk L' c := by
  rcases hp with hp | hp | hp | hp | hp <;> simp [rk, hp]

theorem five_next (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 130 ∨
      (s.cpu k).pc = 132) :
    ((step prog s k v).cpu k).pc = 41 ∨ ((step prog s k v).cpu k).pc = 98 ∨
    ((step prog s k v).cpu k).pc = 100 ∨ ((step prog s k v).cpu k).pc = 131 ∨
    ((step prog s k v).cpu k).pc = 133 := by
  rcases hp with hp | hp | hp | hp | hp <;>
  · step_simp hp prog_eq with [progL]
    simp [upd_apply]

/-- The load of the next link: what the two walks' invariants say of
the cursor before it and after. -/
theorem next_pos {L A A' B B' : List Nat} {pv cu' : Nat} (hnd : L.Nodup) (h0 : (0 : Nat) ∉ L)
    (hL : L = A ++ B) (hA : A ≠ []) (hpv : pv = last0 A) (hw : Walk L pv cu' A' B') :
    pos pv L < L.length ∧ pos cu' L = pos pv L + 1 := by
  have hmem : pv ∈ L := by rw [hL, hpv]; exact List.mem_append.2 (Or.inl (last0_mem hA))
  have hA' : A' ≠ [] := fun e => h0 (by
    have : pv = 0 := by rw [hw.2.1, e]; rfl
    rw [← this]; exact hmem)
  have e1 := walk_pos hw hnd h0
  have e2 : pos pv L + 1 = A'.length := by
    have := prefix_pos (B := B') hA' (by rw [← hw.1]; exact hnd)
    rw [← hw.1, ← hw.2.1] at this
    exact this
  exact ⟨pos_lt hmem, by omega⟩

/-- In a masked section with its ticket served. -/
def InSeg (k : Fin n) (s : Sys n) : Prop := inSeg (s.cpu k).pc

/-- `m` is `k`'s rank in `s`, over the invariant's list at its lock. -/
def Meas (k : Fin n) (s : Sys n) (m : Nat) : Prop :=
  ∃ Q, Inv s Q ∧ m = rk (Q (lq (s.cpu k))) (s.cpu k)

/-- A step of the section's own CPU lowers its rank. -/
theorem meas_own {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat)
    (hP : inSeg (s.cpu k).pc) (hP' : inSeg ((step prog s k v).cpu k).pc) :
    ∃ Q', Inv (step prog s k v) Q' ∧
      rk (Q' (lq ((step prog s k v).cpu k))) ((step prog s k v).cpu k) <
        rk (Q (lq (s.cpu k))) (s.cpu k) := by
  have hc := h.cpu k
  have h0 : ∀ q, (0 : Nat) ∉ Q q := fun q hm => Chain.mem_ne_zero (h.chain q) hm rfl
  by_cases h5 : (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 97 ∧ (s.cpu k).pc ≠ 99 ∧ (s.cpu k).pc ≠ 130 ∧
      (s.cpu k).pc ≠ 132
  · have h' := inv_keep h k v h5
    have hc' := h'.cpu k
    refine ⟨Q, h', ?_⟩
    rcases hP with hr | hr | hr
    · obtain ⟨e, hlt⟩ := own_run (Q (lq (s.cpu k))) k v hr hP'
      rw [e]; exact hlt
    · have hlq : lq (s.cpu k) = (s.cpu k).id := by
        rw [lq_me (by omega)]; exact hc.me (by omega)
      have f89 : (s.cpu k).pc = 89 →
          pos ((s.cpu k).l "cu") (Q (lq (s.cpu k))) < (Q (lq (s.cpu k))).length := fun hp => by
        obtain ⟨A, B, hw, -⟩ := hc.sWalk (by omega)
        rw [hlq]
        exact pos_lt (walk_mem hw (hc.sCuNZ (by omega)))
      have f93 : (s.cpu k).pc = 93 → (s.cpu k).l "go" = 1 ∧
          pos ((s.cpu k).l "cu") (Q (lq (s.cpu k))) < (Q (lq (s.cpu k))).length ∧
          pos (s.g "cnext" ((s.cpu k).l "cu")) (Q (lq (s.cpu k))) =
            pos ((s.cpu k).l "cu") (Q (lq (s.cpu k))) + 1 := fun hp => by
        obtain ⟨ecu, A, B, hL, hA, hpv, -⟩ := hc.sWalk93 hp
        have epc : ((step prog s k v).cpu k).pc = 94 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e1 : ((step prog s k v).cpu k).l "cu" = s.g "cnext" ((s.cpu k).l "cu") := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e2 : ((step prog s k v).cpu k).l "pv" = (s.cpu k).l "pv" := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e3 : ((step prog s k v).cpu k).id = (s.cpu k).id := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        obtain ⟨A', B', hw, -⟩ := hc'.sWalk (by omega)
        rw [e1, e2, e3, ecu] at hw
        rw [hlq, ecu]
        exact ⟨hc.sGo1 (by omega), next_pos (h.nodup _) (h0 _) hL hA hpv hw⟩
      obtain ⟨e, hlt⟩ := own_set (Q (lq (s.cpu k))) k v hr f89 f93 hP'
      rw [e]; exact hlt
    · have hlq : lq (s.cpu k) = (s.cpu k).l "cc" := lq_cc (by omega) (by omega)
      have f138 : (s.cpu k).pc = 138 → (s.cpu k).l "go" = 1 ∧
          pos ((s.cpu k).l "cu") (Q (lq (s.cpu k))) < (Q (lq (s.cpu k))).length ∧
          pos (s.g "cnext" ((s.cpu k).l "cu")) (Q (lq (s.cpu k))) =
            pos ((s.cpu k).l "cu") (Q (lq (s.cpu k))) + 1 := fun hp => by
        obtain ⟨ecu, -, A, B, hL, hA, hpv, -⟩ := hc.cWalk138 hp
        have hgo := hc.cGo1 hp
        have epc : ((step prog s k v).cpu k).pc = 139 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e1 : ((step prog s k v).cpu k).l "cu" = s.g "cnext" ((s.cpu k).l "cu") := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e2 : ((step prog s k v).cpu k).l "pv" = (s.cpu k).l "pv" := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e4 : ((step prog s k v).cpu k).l "cc" = (s.cpu k).l "cc" := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        have e5 : ((step prog s k v).cpu k).l "go" = (s.cpu k).l "go" := by
          step_simp hp prog_eq with [progL]; simp [upd_apply]
        obtain ⟨A', B', hw, -⟩ := hc'.cWalk (by omega) (by unfold cancelDone; rw [e5]; omega)
        rw [e1, e2, e4, ecu] at hw
        rw [hlq, ecu]
        exact ⟨hgo, next_pos (h.nodup _) (h0 _) hL hA hpv hw⟩
      obtain ⟨e, hlt⟩ := own_can (Q (lq (s.cpu k))) k v hr (fun hp => hc.cGo0 hp) f138 hP'
      rw [e]; exact hlt
  · obtain ⟨Q', h'⟩ := inv_step h k v
    refine ⟨Q', h', ?_⟩
    have h5' : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 99 ∨ (s.cpu k).pc = 130 ∨
        (s.cpu k).pc = 132 := by omega
    have hn := five_next k v h5'
    rw [rk_five (Q' (lq ((step prog s k v).cpu k))) (Q (lq (s.cpu k))) hn]
    rcases hP with hr | hr | hr
    · exact (own_run (Q (lq (s.cpu k))) k v hr hP').2
    · refine (own_set (Q (lq (s.cpu k))) k v hr ?_ ?_ hP').2 <;> (intro hp; exfalso; omega)
    · refine (own_can (Q (lq (s.cpu k))) k v hr ?_ ?_ hP').2 <;> (intro hp; exfalso; omega)

/-- **The ranking** (recipe 11), the CPU awaited being the section's
own: positive in the section, raised by no step of any CPU, lowered
by every step of its own. -/
theorem seg_ranked (k : Fin n) :
    Ranked prog (init n) (InSeg k) (fun _ j => j = k) (Meas k) where
  pos := by
    intro s m _ hP hm
    obtain ⟨Q, -, rfl⟩ := hm
    exact rk_pos _ _ hP
  step := by
    intro s m j v _ hP hm hP'
    obtain ⟨Q, hQ, rfl⟩ := hm
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨Q', h', hlt⟩ := meas_own hQ j v hP hP'
      exact ⟨_, ⟨Q', h', rfl⟩, Nat.le_of_lt hlt, fun _ => hlt⟩
    · obtain ⟨Q', h'⟩ := inv_step hQ j v
      have hc := step_other (s := s) j k v hjk
      refine ⟨_, ⟨Q', h', rfl⟩, ?_, fun e => absurd e hjk⟩
      rw [hc]
      by_cases hk : inCrit (s.cpu k)
      · rw [list_other hQ j k hjk hk v h']; exact Nat.le_refl _
      · rw [rk_out _ (Q (lq (s.cpu k))) hP hk]; exact Nat.le_refl _

/-! ## The bounds -/

/-- `callout_set`'s section, to its unmask. -/
def CALLOUT_SET_MAX : Nat := 22 + 6 * Threads.CALLOUTS_MAX
/-- `callout_cancel`'s. -/
def CALLOUT_CANCEL_MAX : Nat := 21 + 5 * Threads.CALLOUTS_MAX
/-- One round of `callout_run_due`, the function one step. -/
def CALLOUT_RUN_MAX : Nat := 22
/-- The largest: any masked section of the callout lock, from its
ticket's service to the unmask. -/
def CALLOUT_SECTION_MAX : Nat := CALLOUT_SET_MAX

theorem cancel_le_section : CALLOUT_CANCEL_MAX ≤ CALLOUT_SECTION_MAX := by
  unfold CALLOUT_CANCEL_MAX CALLOUT_SECTION_MAX CALLOUT_SET_MAX; omega
theorem run_le_section : CALLOUT_RUN_MAX ≤ CALLOUT_SECTION_MAX := by
  unfold CALLOUT_RUN_MAX CALLOUT_SECTION_MAX CALLOUT_SET_MAX; omega

/-- **`callout_set`'s masked section is bounded.** From its first
instruction under the lock, along any execution, CPU `k` takes at
most `CALLOUT_SET_MAX` steps of its own before it is past its
`intr_restore`. -/
theorem set_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 73)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_SET_MAX := by
  obtain ⟨Q, hQ⟩ := inv_reach hr
  have hb := (seg_ranked k).bound hr ⟨Q, hQ, rfl⟩ ha
  have hcap := armed_capped hr (lq (s.cpu k)) _ (hQ.chain _)
  simp [rk, hp] at hb
  unfold CALLOUT_SET_MAX
  omega

/-- **`callout_cancel`'s masked section is bounded**, likewise, by
`CALLOUT_CANCEL_MAX`. -/
theorem cancel_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 121)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_CANCEL_MAX := by
  obtain ⟨Q, hQ⟩ := inv_reach hr
  have hb := (seg_ranked k).bound hr ⟨Q, hQ, rfl⟩ ha
  have hcap := armed_capped hr (lq (s.cpu k)) _ (hQ.chain _)
  simp [rk, hp] at hb
  unfold CALLOUT_CANCEL_MAX
  omega

/-- **A round of `callout_run_due` is bounded**, by `CALLOUT_RUN_MAX`,
the callout's function one step. -/
theorem run_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 29)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_RUN_MAX := by
  obtain ⟨Q, hQ⟩ := inv_reach hr
  have hb := (seg_ranked k).bound hr ⟨Q, hQ, rfl⟩ ha
  simp [rk, hp] at hb
  unfold CALLOUT_RUN_MAX
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Time.Callout.set_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_bounded

/-- info: 'Time.Callout.cancel_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_bounded

/-- info: 'Time.Callout.run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_bounded

end Time.Callout
