-- Copyright 2026 Pebblebed Management Company, LLC.
import files.sock_inv

/-!
# files/sock_step.lean

The step theorem of files/sock_inv.lean's invariant `PInv`, every
pc, and what it says of a run: `notify_exact`, `one_owner`,
`holder_named`, `id_slot`, `id_ticket`, `draw_fresh`. The statements
and what they assume are files/sock_inv.lean's head.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Sock
open Model

variable {n : Nat}

theorem checked_inside {c : Cpu} (h : Checked c) : Inside c := by
  unfold Checked at h; unfold Inside; omega

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "pcl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hk
             cut_clauses [$hp:ident, upd_apply, OwnC, Quiet, Checked, held, Nat.reduceAdd,
               Store.set_def] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega)))

set_option hygiene false in
/-- A step that writes none of `st`, `pin`, `pout`, `ctr` (or only
counts `ctr` up), after `step_simp`. -/
macro "pbody " hp:ident : tactic =>
  `(tactic| (refine PInv.frame h k _ _ 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i _; simp [Store.set_def]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · simp_all [Checked, $hp:ident, upd_apply]
             · simp_all [owns, OwnC, held, $hp:ident, upd_apply]
             · intro _; left; simp [Store.set_def]
             · pcl $hp))

set_option hygiene false in
macro "ploc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             pbody $hp))

set_option hygiene false in
/-- A branch. -/
macro "pbr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (pbody $hp)))

set_option hygiene false in
/-- The loop's test: out of the loop with `r` still 0. -/
macro "p6 " hp:ident : tactic =>
  `(tactic| (have hr := (h.cpu k).r0 (by simp [$hp:ident])
             step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (pbody $hp)))

set_option hygiene false in
/-- The claim: `st[i]` from 0 to SOCK_CLAIM. -/
macro "p7 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "st" ((s.cpu k).l "i") = 0
             · simp only [hc, ite_true]
               refine PInv.frame h k _ _ ((s.cpu k).l "i") ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · intro i hi; simp [Store.set_def, hi]
               · intro i; simp [Store.set_def]
               · simp [Store.set_def]
               · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
               · intro _; exact h.nox_free hc k
               · intro _; right; left; simp [Store.set_def]
               · simp [Checked, $hp:ident, upd_apply]
               · right; right; exact ⟨by simp [owns, OwnC, upd_apply], hc⟩
               · intro h1; simp [Store.set_def] at h1
               · pcl $hp
             · simp only [hc, ite_false]
               pbody $hp))

set_option hygiene false in
/-- The creator's read of `pin[i]`: equal to `pout[i]` as it read
it, and no notification is inside the slot. -/
macro "p10 " hp:ident : tactic =>
  `(tactic| (have hq : s.g "pin" ((s.cpu k).l "i") = (s.cpu k).l "po" →
                 ¬ chkOf s ((s.cpu k).l "i") := by
               intro e hc
               obtain ⟨j, hj1, hj2⟩ := hc
               have h1 := h.pins ((s.cpu k).l "i")
               have h2 := (h.cpu k).pole (by simp [$hp:ident])
               have h3 := cpuSum_ge s.cpu (insN ((s.cpu k).l "i")) j
               have h4 : insN ((s.cpu k).l "i") (s.cpu j) = 1 := by
                 simp [insN, checked_inside hj1, hj2]
               omega
             step_simp $hp prog_eq
             pbody $hp))

set_option hygiene false in
/-- The publication: `st[i]` from SOCK_CLAIM to the id. -/
macro "p17 " hp:ident : tactic =>
  `(tactic| (have hil := (h.cpu k).ilt (by simp [$hp:ident])
             have htk := (h.cpu k).tk (by simp [$hp:ident])
             have hrid := (h.cpu k).rid $hp
             have hqt := (h.cpu k).quiet (by simp [Quiet, $hp:ident])
             have hrm : (s.cpu k).l "r" % 1024 = (s.cpu k).l "i" := by omega
             have hrg : 1024 ≤ (s.cpu k).l "r" := by omega
             have hr0 : (s.cpu k).l "r" ≠ 0 := by omega
             have hrd : (s.cpu k).l "r" / 1024 ≤ s.g "ctr" 0 := by omega
             step_simp $hp prog_eq
             refine PInv.frame h k _ _ ((s.cpu k).l "i") ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i hi; simp [Store.set_def, hi]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
             · intro _; exact h.nox_own k (by simp [owns, OwnC, $hp:ident])
             · intro _; right; right; exact hqt
             · simp [Checked, $hp:ident, upd_apply]
             · left; simp [owns, OwnC, held, $hp:ident, upd_apply, hr0, hrm]
             · intro _; right; simp [Store.set_def, hrm]; exact hrd
             · pcl $hp))

set_option hygiene false in
/-- The creator gives the slot back. -/
macro "p25 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine PInv.frame h k _ _ ((s.cpu k).l "i") ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i hi; simp [Store.set_def, hi]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
             · intro _; exact h.nox_own k (by simp [owns, OwnC, $hp:ident])
             · intro _; left; simp [Store.set_def]
             · simp [Checked, $hp:ident, upd_apply]
             · right; left; simp [owns, OwnC, held, $hp:ident, upd_apply]
             · intro h1; simp [Store.set_def] at h1
             · pcl $hp))

set_option hygiene false in
/-- The free. -/
macro "p32 " hp:ident : tactic =>
  `(tactic| (have hid := (h.cpu k).id32 $hp
             step_simp $hp prog_eq
             refine PInv.frame h k _ _ ((s.cpu k).l "id" % 1024) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i hi; simp [Store.set_def, hi]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
             · intro _; exact h.nox_own k (by simp [owns, OwnC, held, $hp:ident, hid])
             · intro _; left; simp [Store.set_def]
             · simp [Checked, $hp:ident, upd_apply]
             · right; left; simp [owns, OwnC, held, $hp:ident, upd_apply]
             · intro h1; simp [Store.set_def] at h1
             · pcl $hp))

set_option hygiene false in
/-- A notification enters: `pin[i]` counted up. -/
macro "p44 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine PInv.frame h k _ _ 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i _; simp [Store.set_def]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp only [Store.set_def, insN, Inside, $hp:ident, upd_apply]
               by_cases hi : i = (s.cpu k).l "i" <;> simp [hi] <;> omega
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · simp [Checked, $hp:ident, upd_apply]
             · simp [owns, OwnC, held, $hp:ident, upd_apply]
             · intro _; left; simp [Store.set_def]
             · pcl $hp))

set_option hygiene false in
/-- A notification leaves: `pout[i]` counted up. -/
macro "pout " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine PInv.frame h k _ _ 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i _; simp [Store.set_def]
             · intro i; simp only [Store.set_def]; split <;> simp_all
             · simp [Store.set_def]
             · intro i; simp only [Store.set_def, insN, Inside, $hp:ident, upd_apply]
               by_cases hi : i = (s.cpu k).l "i" <;> simp [hi] <;> omega
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · simp [Checked, $hp:ident, upd_apply]
             · simp [owns, OwnC, held, $hp:ident, upd_apply]
             · intro _; left; simp [Store.set_def]
             · pcl $hp))

macro "p47 " hp:ident : tactic => `(tactic| pout $hp)
macro "p59 " hp:ident : tactic => `(tactic| pout $hp)
macro "p64 " hp:ident : tactic => `(tactic| pout $hp)

set_option hygiene false in
/-- A notification reads `st[i]`: checked if it is the id it names,
which is then a published id. -/
macro "p45 " hp:ident : tactic =>
  `(tactic| (have hge := (h.cpu k).idge (by simp [$hp:ident])
             step_simp $hp prog_eq
             refine PInv.frame h k _ _ 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · intro i _; simp [Store.set_def]
             · intro i; simp [Store.set_def]
             · simp [Store.set_def]
             · intro i; simp [Store.set_def, insN, Inside, $hp:ident, upd_apply]
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · intro hne; exact absurd (by simp [Store.set_def]) hne
             · simp only [Checked, upd_apply]
               intro hc; right; simp at hc ⊢; omega
             · simp [owns, OwnC, held, $hp:ident, upd_apply]
             · intro _; left; simp [Store.set_def]
             · pcl $hp))

set_option hygiene false in
/-- A notification's exchange of the word. -/
macro "p56 " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w"
             · simp only [hc, ite_true]
               pbody $hp
             · simp only [hc, ite_false]
               pbody $hp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem PInv_step (s : Sys n) (k : Fin n) (v : Nat) (h : PInv s) : PInv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 104 with hp
  · pbr hp        -- 0
  · ploc hp       -- 1
  · pbr hp        -- 2
  · pbr hp        -- 3
  · ploc hp       -- 4
  · ploc hp       -- 5
  · p6 hp        -- 6
  · p7 hp        -- 7
  · pbr hp        -- 8
  · ploc hp       -- 9
  · p10 hp        -- 10
  · pbr hp        -- 11
  · ploc hp       -- 12
  · ploc hp       -- 13
  · ploc hp       -- 14
  · ploc hp       -- 15
  · ploc hp       -- 16
  · p17 hp        -- 17
  · ploc hp       -- 18
  · pbr hp        -- 19
  · ploc hp       -- 20
  · ploc hp       -- 21
  · ploc hp       -- 22
  · ploc hp       -- 23
  · ploc hp       -- 24
  · p25 hp        -- 25
  · ploc hp       -- 26
  · ploc hp       -- 27
  · ploc hp       -- 28
  · ploc hp       -- 29
  · ploc hp       -- 30
  · ploc hp       -- 31
  · p32 hp        -- 32
  · ploc hp       -- 33
  · ploc hp       -- 34
  · pbr hp        -- 35
  · ploc hp       -- 36
  · ploc hp       -- 37
  · ploc hp       -- 38
  · pbr hp        -- 39
  · ploc hp       -- 40
  · ploc hp       -- 41
  · ploc hp       -- 42
  · ploc hp       -- 43
  · p44 hp        -- 44
  · p45 hp        -- 45
  · pbr hp        -- 46
  · p47 hp        -- 47
  · ploc hp       -- 48
  · ploc hp       -- 49
  · exact absurd hp (h.cpu k).unr.2.2.1       -- 50
  · ploc hp       -- 51
  · ploc hp       -- 52
  · pbr hp        -- 53
  · ploc hp       -- 54
  · pbr hp        -- 55
  · p56 hp        -- 56
  · pbr hp        -- 57
  · ploc hp       -- 58
  · p59 hp        -- 59
  · ploc hp       -- 60
  · ploc hp       -- 61
  · exact absurd hp (h.cpu k).unr.2.2.2       -- 62
  · ploc hp       -- 63
  · p64 hp        -- 64
  · ploc hp       -- 65
  · ploc hp       -- 66
  · ploc hp       -- 67
  · ploc hp       -- 68
  · pbr hp        -- 69
  · ploc hp       -- 70
  · ploc hp       -- 71
  · pbr hp        -- 72
  · ploc hp       -- 73
  · ploc hp       -- 74
  · pbr hp        -- 75
  · ploc hp       -- 76
  · ploc hp       -- 77
  · ploc hp       -- 78
  · ploc hp       -- 79
  · ploc hp       -- 80
  · pbr hp        -- 81
  · ploc hp       -- 82
  · pbr hp        -- 83
  · ploc hp       -- 84
  · ploc hp       -- 85
  · ploc hp       -- 86
  · ploc hp       -- 87
  · pbr hp        -- 88
  · ploc hp       -- 89
  · ploc hp       -- 90
  · ploc hp       -- 91
  · ploc hp       -- 92
  · ploc hp       -- 93
  · pbr hp        -- 94
  · ploc hp       -- 95
  · ploc hp       -- 96
  · pbr hp        -- 97
  · ploc hp       -- 98
  · ploc hp       -- 99
  · ploc hp       -- 100
  · ploc hp       -- 101
  · ploc hp       -- 102
  · ploc hp       -- 103
  · step_halted prog prog_eq h (s.cpu k).pc

theorem PInv_reach {s : Sys n} (hr : Reach prog (init n) s) : PInv s :=
  Reach.inv PInv_init (fun s i v h => PInv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- A notification at its exchange of the word: its slot holds the
id it names, or is free, or is claimed by a creator that has not yet
found the pins equal. It never writes the word of a socket with
another id, nor a word its creator has reset. -/
theorem notify_exact {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 56) :
    (s.g "st" ((s.cpu k).l "i") = (s.cpu k).l "id" ∨ s.g "st" ((s.cpu k).l "i") = 0 ∨
      s.g "st" ((s.cpu k).l "i") = 1) ∧
    ∀ j, Quiet (s.cpu j) → (s.cpu j).l "i" ≠ (s.cpu k).l "i" := by
  have h := PInv_reach hr
  have hc : Checked (s.cpu k) := by simp [Checked, hp]
  refine ⟨(h.cpu k).k1 hc, fun j hq e => ?_⟩
  exact (h.cpu j).quiet hq ⟨k, hc, e.symm⟩

/-- At most one CPU is the creator or the holder of a slot. -/
theorem one_owner {s : Sys n} (hr : Reach prog (init n) s) (a b : Fin n) (x : Nat)
    (ha : owns (s.cpu a) = x + 1) (hb : owns (s.cpu b) = x + 1) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exact absurd (ha.trans hb.symm) ((PInv_reach hr).excl a b hab (by omega))

/-- The holder of an id finds it in its slot. -/
theorem holder_named {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hh : held (s.cpu k) ≠ 0) :
    s.g "st" (held (s.cpu k) % 1024) = held (s.cpu k) ∧ 1024 ≤ held (s.cpu k) :=
  ((PInv_reach hr).cpu k).heldc hh

/-- A published id's low digits are its slot. -/
theorem id_slot {s : Sys n} (hr : Reach prog (init n) s) (i : Nat) (hi : 1024 ≤ s.g "st" i) :
    s.g "st" i % 1024 = i :=
  ((PInv_reach hr).idok i hi).1

/-- A published id's ticket has been drawn. -/
theorem id_ticket {s : Sys n} (hr : Reach prog (init n) s) (i : Nat) (hi : 1024 ≤ s.g "st" i) :
    s.g "st" i / 1024 ≤ s.g "ctr" 0 :=
  ((PInv_reach hr).idok i hi).2

/-- The id a creator publishes is none that is published: its ticket
is the counter's value at the draw plus one, and no step lowers the
counter (`idok` after the draw). So an id is published once. -/
theorem draw_fresh {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 14) (i : Nat) (hi : 1024 ≤ s.g "st" i) :
    s.g "st" i / 1024 < ((step prog s k 0).cpu k).l "t" + 1 := by
  have h := id_ticket hr i hi
  step_simp hp prog_eq
  simp [upd_apply]
  omega

/-- info: 'Files.Sock.PInv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PInv_reach

end Files.Sock
