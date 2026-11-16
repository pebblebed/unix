-- Copyright 2026 Pebblebed Management Company, LLC.
import files.sock_step

/-!
# files/sock_cover.lean

The abort covers every socket, and a stale notification is ignored:
of files/sock.lean's program, on files/sock_step.lean's invariant.
files/sock_sim.py checks the same on executions (`cover`, `stale`;
its mutants `nodown` and `nostale` are the program without the
creator's look at `down` and without the compare of sequences).

`abort_covers`: in every reachable state of a table that is down,
every published socket's word is SOCK_DEAD, or an abort's scan has
not yet passed its slot (`abp`), or its creator has published it and
has not yet looked at `down`, or has looked, found the table down
and is about to kill it (`crp`). So once the scans are done and the
creators that were in flight have returned, every socket of an ended
connection is dead, and every socket made on it afterwards is made
dead; `dead_stays` keeps it so, and files/sock_wake.lean's
`word_owed` and `owe_paid` say each kill is followed by the wake of
the slot's sleepers. "After an abort no socket is alive" is false as
a state's property (the scan takes steps), as it is of a FUSE
connection's requests (files/fuse_step.lean, `abort_covers`).

`word_step`: a step changes a readiness word only as: a
notification's exchange, from a word whose sequence is below the
notification's (`w < sq * SOCK_SEQ_STEP`) to the notification's
sequence and mask; a creator's reset to 0, of a slot it has claimed
and not published; a kill, to SOCK_DEAD. So the sequence in a
published socket's word only goes up, a notification not newer than
the word changes nothing (`stale_ignored`: its test at pc 55 sends
it to its return), and nothing follows SOCK_DEAD in a published
socket (`dead_stays`: SOCK_DEAD is above every word a notification
can write, its sequence being at most NETSOCK_SEQ_MAX).

Assumed: what files/sock_inv.lean assumes.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Sock
open Model

variable {n : Nat}

/-- An abort's scan that has not yet killed slot `i`. -/
def abp (c : Cpu) (i : Nat) : Prop :=
  c.pc = 96 ∨ ((c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 101) ∧ c.l "i" ≤ i) ∨
    ((c.pc = 99 ∨ c.pc = 100) ∧ c.l "i" < i)

/-- Slot `i`'s creator, after its publication: before its look at
`down`, or having found the table down. -/
def crp (c : Cpu) (i : Nat) : Prop :=
  c.l "i" = i ∧ (c.pc = 18 ∨ (c.pc = 19 ∧ c.l "d" ≠ 0) ∨ c.pc = 20)

/-- A notification's numbers at its pc. -/
structure NOK (c : Cpu) : Prop where
  sqb : 38 ≤ c.pc ∧ c.pc ≤ 67 → c.l "sq" < 140737488355328
  mb  : 39 ≤ c.pc ∧ c.pc ≤ 67 → c.l "m" < 65536
  lo  : 52 ≤ c.pc ∧ c.pc ≤ 67 → c.l "lo" = c.l "sq" * 65536
  nw  : 53 ≤ c.pc ∧ c.pc ≤ 67 → c.l "nw" = c.l "lo" + c.l "m"
  wlt : 56 ≤ c.pc ∧ c.pc ≤ 57 → c.l "w" < c.l "lo"

structure CInv (s : Sys n) : Prop where
  cpu : ∀ k, NOK (s.cpu k)
  cov : s.g "down" 0 ≠ 0 → ∀ i, i < 1024 → 1024 ≤ s.g "st" i →
    s.g "word" i = 9223372036854775837 ∨ (∃ b, abp (s.cpu b) i) ∨ (∃ a, crp (s.cpu a) i)

/-- A step of CPU `k`. -/
theorem CInv.frame {s : Sys n} (h : CInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hdown : g' "down" 0 ≠ 0 → s.g "down" 0 ≠ 0 ∨ ∀ i, abp c' i)
    (hstp : ∀ i, 1024 ≤ g' "st" i → 1024 ≤ s.g "st" i ∨ crp c' i)
    (hword : ∀ i, s.g "word" i = 9223372036854775837 → 1024 ≤ s.g "st" i →
      g' "word" i = 9223372036854775837)
    (habp : ∀ i, i < 1024 → abp (s.cpu k) i → abp c' i ∨ g' "word" i = 9223372036854775837)
    (hcrp : ∀ i, g' "down" 0 ≠ 0 → crp (s.cpu k) i →
      crp c' i ∨ g' "word" i = 9223372036854775837)
    (hk : NOK c') :
    CInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun j => ?_, fun hd i hi hs => ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simpa [upd_apply] using hk
    · simpa [upd_apply, hjk] using h.cpu j
  · have hd' : g' "down" 0 ≠ 0 := hd
    have hs' : 1024 ≤ g' "st" i := hs
    show g' "word" i = 9223372036854775837 ∨ (∃ b, abp (upd s.cpu k c' b) i) ∨
      (∃ a, crp (upd s.cpu k c' a) i)
    rcases hstp i hs' with hso | hc
    · rcases hdown hd' with hdo | ha
      · rcases h.cov hdo i hi hso with h1 | ⟨b, hb⟩ | ⟨a, ha⟩
        · exact Or.inl (hword i h1 hso)
        · by_cases hbk : b = k
          · subst hbk
            rcases habp i hi hb with h2 | h2
            · exact Or.inr (Or.inl ⟨b, by simpa [upd_apply] using h2⟩)
            · exact Or.inl h2
          · exact Or.inr (Or.inl ⟨b, by simpa [upd_apply, hbk] using hb⟩)
        · by_cases hak : a = k
          · subst hak
            rcases hcrp i hd' ha with h2 | h2
            · exact Or.inr (Or.inr ⟨a, by simpa [upd_apply] using h2⟩)
            · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨a, by simpa [upd_apply, hak] using ha⟩)
      · exact Or.inr (Or.inl ⟨k, by simpa [upd_apply] using ha i⟩)
    · exact Or.inr (Or.inr ⟨k, by simpa [upd_apply] using hc⟩)

theorem CInv_init : CInv (init n) := by
  refine ⟨fun k => ?_, fun hd => ?_⟩
  · constructor <;> simp [init]
  · simp [init] at hd

/-- A `choose` is below its bound. -/
theorem choose_lt (v b : Nat) (h : 0 < b) : (if v < b then v else 0) < b := by
  split <;> omega

set_option hygiene false in
/-- The stepping CPU's numbers at the new pc. -/
macro "ncl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c1, c2, c3, c4, c5⟩ := hk
             cut_clauses [$hp:ident, upd_apply, Nat.reduceAdd] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;>
               (first | omega | exact choose_lt _ _ (by omega) | skip)))

set_option hygiene false in
/-- A step that writes none of `down`, `st`, `word`, after
`step_simp`. -/
macro "cbody " hp:ident : tactic =>
  `(tactic| (refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi; left; simpa [Store.set_def] using hi
             · intro i h1 _; simpa [Store.set_def] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

set_option hygiene false in
macro "cloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             cbody $hp))

set_option hygiene false in
/-- A branch. -/
macro "cbr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (cbody $hp)))

set_option hygiene false in
/-- An exchange of `st[x]` for a value that is no id. -/
macro "cst0 " hp:ident : tactic =>
  `(tactic| (refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi; left
               simp only [Store.set_def] at hi
               split at hi
               · omega
               · exact hi
             · intro i h1 _; simpa [Store.set_def] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

set_option hygiene false in
macro "c7 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "st" ((s.cpu k).l "i") = 0
             · simp only [hc, ite_true]
               cst0 $hp
             · simp only [hc, ite_false]
               cbody $hp))

set_option hygiene false in
macro "c25 " hp:ident : tactic => `(tactic| (step_simp $hp prog_eq; cst0 $hp))
set_option hygiene false in
macro "c32 " hp:ident : tactic => `(tactic| (step_simp $hp prog_eq; cst0 $hp))

set_option hygiene false in
/-- The creator's reset, of a slot that is claimed and so not
published. -/
macro "c12 " hp:ident : tactic =>
  `(tactic| (have hcl := (hP.cpu k).claim (by simp [OwnC, $hp:ident])
             step_simp $hp prog_eq
             refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi; left; simpa [Store.set_def] using hi
             · intro i h1 h2
               by_cases e : i = (s.cpu k).l "i"
               · subst e; omega
               · simpa [Store.set_def, e] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

set_option hygiene false in
/-- The publication: the creator is at its look at `down`. -/
macro "c17 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi
               by_cases e : i = (s.cpu k).l "i"
               · right; simp [crp, upd_apply, e]
               · left; simpa [Store.set_def, e] using hi
             · intro i h1 _; simpa [Store.set_def] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

set_option hygiene false in
/-- The creator's look at `down`. -/
macro "c18 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi; left; simpa [Store.set_def] using hi
             · intro i h1 _; simpa [Store.set_def] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; left
               simp only [crp, $hp:ident, upd_apply] at hcr ⊢
               simp at hcr ⊢
               exact ⟨hcr, hd⟩
             · ncl $hp))

set_option hygiene false in
/-- A kill: the word SOCK_DEAD. -/
macro "ckill " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro hd; left; simpa [Store.set_def] using hd
             · intro i hi; left; simpa [Store.set_def] using hi
             · intro i h1 _
               by_cases e : i = (s.cpu k).l "i" <;> simp [Store.set_def, e, h1]
             · intro i hi ha
               by_cases e : i = (s.cpu k).l "i"
               · right; simp [Store.set_def, e]
               · left; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr
               by_cases e : i = (s.cpu k).l "i"
               · right; simp [Store.set_def, e]
               · simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

macro "c20 " hp:ident : tactic => `(tactic| ckill $hp)
macro "c98 " hp:ident : tactic => `(tactic| ckill $hp)

set_option hygiene false in
/-- A notification's exchange: never of a dead word. -/
macro "c56 " hp:ident : tactic =>
  `(tactic| (have hw := (h.cpu k).wlt (by simp [$hp:ident])
             have hl := (h.cpu k).lo (by simp [$hp:ident])
             have hs := (h.cpu k).sqb (by simp [$hp:ident])
             step_simp $hp prog_eq
             by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w"
             · simp only [hc, ite_true]
               refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
               · intro hd; left; simpa [Store.set_def] using hd
               · intro i hi; left; simpa [Store.set_def] using hi
               · intro i h1 _
                 by_cases e : i = (s.cpu k).l "i"
                 · subst e; omega
                 · simpa [Store.set_def, e] using h1
               · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
               · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
               · ncl $hp
             · simp only [hc, ite_false]
               cbody $hp))

set_option hygiene false in
/-- The abort's first instruction: the table down, the scan ahead of
every slot. -/
macro "c95 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine CInv.frame h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · intro _; right; intro i; simp [abp]
             · intro i hi; left; simpa [Store.set_def] using hi
             · intro i h1 _; simpa [Store.set_def] using h1
             · intro i hi ha; simp_all [abp, $hp:ident, upd_apply] <;> omega
             · intro i hd hcr; simp_all [crp, $hp:ident, upd_apply]
             · ncl $hp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem CInv_step (s : Sys n) (k : Fin n) (v : Nat) (hP : PInv s) (h : CInv s) :
    CInv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 104 with hp
  · cbr hp        -- 0
  · cloc hp       -- 1
  · cbr hp        -- 2
  · cbr hp        -- 3
  · cloc hp       -- 4
  · cloc hp       -- 5
  · cbr hp        -- 6
  · c7 hp        -- 7
  · cbr hp        -- 8
  · cloc hp       -- 9
  · cloc hp       -- 10
  · cbr hp        -- 11
  · c12 hp        -- 12
  · cloc hp       -- 13
  · cloc hp       -- 14
  · cloc hp       -- 15
  · cloc hp       -- 16
  · c17 hp        -- 17
  · c18 hp        -- 18
  · cbr hp        -- 19
  · c20 hp        -- 20
  · cloc hp       -- 21
  · cloc hp       -- 22
  · cloc hp       -- 23
  · cloc hp       -- 24
  · c25 hp        -- 25
  · cloc hp       -- 26
  · cloc hp       -- 27
  · cloc hp       -- 28
  · cloc hp       -- 29
  · cloc hp       -- 30
  · cloc hp       -- 31
  · c32 hp        -- 32
  · cloc hp       -- 33
  · cloc hp       -- 34
  · cbr hp        -- 35
  · cloc hp       -- 36
  · cloc hp       -- 37
  · cloc hp       -- 38
  · cbr hp        -- 39
  · cloc hp       -- 40
  · cloc hp       -- 41
  · cloc hp       -- 42
  · cloc hp       -- 43
  · cloc hp       -- 44
  · cloc hp       -- 45
  · cbr hp        -- 46
  · cloc hp       -- 47
  · cloc hp       -- 48
  · cloc hp       -- 49
  · cloc hp       -- 50
  · cloc hp       -- 51
  · cloc hp       -- 52
  · cbr hp        -- 53
  · cloc hp       -- 54
  · cbr hp        -- 55
  · c56 hp        -- 56
  · cbr hp        -- 57
  · cloc hp       -- 58
  · cloc hp       -- 59
  · cloc hp       -- 60
  · cloc hp       -- 61
  · cloc hp       -- 62
  · cloc hp       -- 63
  · cloc hp       -- 64
  · cloc hp       -- 65
  · cloc hp       -- 66
  · cloc hp       -- 67
  · cloc hp       -- 68
  · cbr hp        -- 69
  · cloc hp       -- 70
  · cloc hp       -- 71
  · cbr hp        -- 72
  · cloc hp       -- 73
  · cloc hp       -- 74
  · cbr hp        -- 75
  · cloc hp       -- 76
  · cloc hp       -- 77
  · cloc hp       -- 78
  · cloc hp       -- 79
  · cloc hp       -- 80
  · cbr hp        -- 81
  · cloc hp       -- 82
  · cbr hp        -- 83
  · cloc hp       -- 84
  · cloc hp       -- 85
  · cloc hp       -- 86
  · cloc hp       -- 87
  · cbr hp        -- 88
  · cloc hp       -- 89
  · cloc hp       -- 90
  · cloc hp       -- 91
  · cloc hp       -- 92
  · cloc hp       -- 93
  · cbr hp        -- 94
  · c95 hp        -- 95
  · cloc hp       -- 96
  · cbr hp        -- 97
  · c98 hp        -- 98
  · cloc hp       -- 99
  · cloc hp       -- 100
  · cloc hp       -- 101
  · cloc hp       -- 102
  · cloc hp       -- 103
  · step_halted prog prog_eq h (s.cpu k).pc

theorem CInv_reach {s : Sys n} (hr : Reach prog (init n) s) : CInv s := by
  induction hr with
  | refl => exact CInv_init
  | next i v hr' ih => exact CInv_step _ i v (PInv_reach hr') ih

/-! ## What the invariants say of a run -/

/-- On a table that is down, every published socket's word is
SOCK_DEAD, or an abort's scan has not yet passed it, or its creator
is about to look at `down` or to kill it. -/
theorem abort_covers {s : Sys n} (hr : Reach prog (init n) s) (hd : s.g "down" 0 ≠ 0)
    (i : Nat) (hi : i < 1024) (hs : 1024 ≤ s.g "st" i) :
    s.g "word" i = 2 ^ 63 + 29 ∨ (∃ b, abp (s.cpu b) i) ∨ (∃ a, crp (s.cpu a) i) :=
  (CInv_reach hr).cov hd i hi hs

set_option hygiene false in
macro "ws_q " hp:ident : tactic =>
  `(tactic| (left; step_simp $hp prog_eq; all_goals ((try split) <;> simp [Store.set_def])))

set_option hygiene false in
macro "ws_st " hp:ident : tactic =>
  `(tactic| (left; step_simp $hp prog_eq
             by_cases hc : s.g "st" ((s.cpu k).l "i") = 0 <;> simp [hc, Store.set_def]))

set_option hygiene false in
macro "ws_x " hp:ident : tactic =>
  `(tactic| (have hcl := (PInv_reach hr).cpu k
             step_simp $hp prog_eq
             by_cases he : i = (s.cpu k).l "i"
             · right
               have h1 := hcl.claim
               simp [Store.set_def, he, $hp:ident, OwnC] at h1 ⊢
               (try exact h1)
             · left; simp [Store.set_def, he]))

set_option hygiene false in
macro "ws_cas " hp:ident : tactic =>
  `(tactic| (have hk := (CInv_reach hr).cpu k
             have h1 := hk.wlt (by simp [$hp:ident])
             have h2 := hk.lo (by simp [$hp:ident])
             have h3 := hk.nw (by simp [$hp:ident])
             have h4 := hk.sqb (by simp [$hp:ident])
             have h5 := hk.mb (by simp [$hp:ident])
             step_simp $hp prog_eq
             by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w"
             · by_cases he : i = (s.cpu k).l "i"
               · right; simp [Store.set_def, hc, he, $hp:ident]; omega
               · left; simp [Store.set_def, hc, he]
             · left; simp [Store.set_def, hc]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A step changes a readiness word only as a notification's
exchange from an older sequence to its own sequence and mask, a
creator's reset of a slot it has claimed, or a kill. -/
theorem word_step {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (i : Nat) :
    (step prog s k v).g "word" i = s.g "word" i ∨
      (i = (s.cpu k).l "i" ∧
        (((s.cpu k).pc = 56 ∧ s.g "word" i < (s.cpu k).l "sq" * 65536 ∧
            (s.cpu k).l "sq" < 2 ^ 47 ∧ (s.cpu k).l "m" < 65536 ∧
            (step prog s k v).g "word" i = (s.cpu k).l "sq" * 65536 + (s.cpu k).l "m") ∨
         ((s.cpu k).pc = 12 ∧ s.g "st" i = 1 ∧ (step prog s k v).g "word" i = 0) ∨
         (((s.cpu k).pc = 20 ∨ (s.cpu k).pc = 98) ∧
            (step prog s k v).g "word" i = 2 ^ 63 + 29))) := by
  pc_cases (s.cpu k).pc : 104 with hp
  · ws_q hp    -- 0
  · ws_q hp    -- 1
  · ws_q hp    -- 2
  · ws_q hp    -- 3
  · ws_q hp    -- 4
  · ws_q hp    -- 5
  · ws_q hp    -- 6
  · ws_st hp    -- 7
  · ws_q hp    -- 8
  · ws_q hp    -- 9
  · ws_q hp    -- 10
  · ws_q hp    -- 11
  · ws_x hp    -- 12
  · ws_q hp    -- 13
  · ws_q hp    -- 14
  · ws_q hp    -- 15
  · ws_q hp    -- 16
  · ws_q hp    -- 17
  · ws_q hp    -- 18
  · ws_q hp    -- 19
  · ws_x hp    -- 20
  · ws_q hp    -- 21
  · ws_q hp    -- 22
  · ws_q hp    -- 23
  · ws_q hp    -- 24
  · ws_q hp    -- 25
  · ws_q hp    -- 26
  · ws_q hp    -- 27
  · ws_q hp    -- 28
  · ws_q hp    -- 29
  · ws_q hp    -- 30
  · ws_q hp    -- 31
  · ws_q hp    -- 32
  · ws_q hp    -- 33
  · ws_q hp    -- 34
  · ws_q hp    -- 35
  · ws_q hp    -- 36
  · ws_q hp    -- 37
  · ws_q hp    -- 38
  · ws_q hp    -- 39
  · ws_q hp    -- 40
  · ws_q hp    -- 41
  · ws_q hp    -- 42
  · ws_q hp    -- 43
  · ws_q hp    -- 44
  · ws_q hp    -- 45
  · ws_q hp    -- 46
  · ws_q hp    -- 47
  · ws_q hp    -- 48
  · ws_q hp    -- 49
  · ws_q hp    -- 50
  · ws_q hp    -- 51
  · ws_q hp    -- 52
  · ws_q hp    -- 53
  · ws_q hp    -- 54
  · ws_q hp    -- 55
  · ws_cas hp    -- 56
  · ws_q hp    -- 57
  · ws_q hp    -- 58
  · ws_q hp    -- 59
  · ws_q hp    -- 60
  · ws_q hp    -- 61
  · ws_q hp    -- 62
  · ws_q hp    -- 63
  · ws_q hp    -- 64
  · ws_q hp    -- 65
  · ws_q hp    -- 66
  · ws_q hp    -- 67
  · ws_q hp    -- 68
  · ws_q hp    -- 69
  · ws_q hp    -- 70
  · ws_q hp    -- 71
  · ws_q hp    -- 72
  · ws_q hp    -- 73
  · ws_q hp    -- 74
  · ws_q hp    -- 75
  · ws_q hp    -- 76
  · ws_q hp    -- 77
  · ws_q hp    -- 78
  · ws_q hp    -- 79
  · ws_q hp    -- 80
  · ws_q hp    -- 81
  · ws_q hp    -- 82
  · ws_q hp    -- 83
  · ws_q hp    -- 84
  · ws_q hp    -- 85
  · ws_q hp    -- 86
  · ws_q hp    -- 87
  · ws_q hp    -- 88
  · ws_q hp    -- 89
  · ws_q hp    -- 90
  · ws_q hp    -- 91
  · ws_q hp    -- 92
  · ws_q hp    -- 93
  · ws_q hp    -- 94
  · ws_q hp    -- 95
  · ws_q hp    -- 96
  · ws_q hp    -- 97
  · ws_x hp    -- 98
  · ws_q hp    -- 99
  · ws_q hp    -- 100
  · ws_q hp    -- 101
  · ws_q hp    -- 102
  · ws_q hp    -- 103
  · left
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]

/-- A notification whose sequence is not above the word's changes
nothing: a step that changes a word by a notification finds the
word's sequence below the notification's. -/
theorem stale_ignored {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (i : Nat)
    (hp : 39 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 67)
    (hs : (s.cpu k).l "sq" ≤ s.g "word" i / 65536) :
    (step prog s k v).g "word" i = s.g "word" i := by
  rcases word_step hr k v i with h | ⟨_, ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact h
  · omega
  · omega
  · omega

/-- Nothing follows SOCK_DEAD in a published socket's word. -/
theorem dead_stays {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (i : Nat)
    (hd : s.g "word" i = 2 ^ 63 + 29) (hs : 1024 ≤ s.g "st" i) :
    (step prog s k v).g "word" i = 2 ^ 63 + 29 := by
  rcases word_step hr k v i with h | ⟨_, ⟨_, h, h2, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩⟩
  · rw [h]; exact hd
  · omega
  · omega
  · exact h

/-- info: 'Files.Sock.CInv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CInv_reach
/-- info: 'Files.Sock.word_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word_step

end Files.Sock
