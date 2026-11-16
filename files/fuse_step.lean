-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_inv
import model.Frame

/-!
# files/fuse_step.lean

The FUSE connection's step theorem over files/fuse_inv.lean's
invariant, one case a pc of files/fuse.lean's listing, and what the
invariant says of a run. The windows are written by
files/fuse_mkstep.py from the listing (a case by its instruction's
kind) and from the cases given by hand (the writes of a slot's word
in the script, the others in files/fuse_step_hand.txt).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Files.Fuse
open Model

variable {n : Nat}

set_option hygiene false in
/-- The stepping CPU's facts, by name. -/
macro "kopen" : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨k_dead, k_tkt, k_g0, k_ilt, k_fillv, k_uqv, k_nrn, k_nrz, k_sown, k_done, k_fz, k_st5, k_stnd, k_sab, k_sqleS, k_slS, k_rilt, k_rpe, k_rpn, k_rnp, k_rown, k_ige, k_arm, k_sqleR, k_slRa0, k_slRa, k_slRs, k_slRsF, k_slR3, k_slR2F, k_slR2, k_wi, k_wv, k_wown, k_ailt, k_ape, k_ase, k_apn, k_anp, k_ans⟩ := hk))

set_option hygiene false in
/-- The same, cut at the pc: the facts in force, plain. -/
macro "kcut " hp:ident : tactic =>
  `(tactic| (kopen
             cut_simp [$hp:ident, deadPc, HoldF, SeenDone, ROwn, WOwn, SOwn, IsDone] at k_dead k_tkt k_g0 k_ilt k_fillv k_uqv k_nrn k_nrz k_sown k_done k_fz k_st5 k_stnd k_sab k_sqleS k_slS k_rilt k_rpe k_rpn k_rnp k_rown k_ige k_arm k_sqleR k_slRa0 k_slRa k_slRs k_slRsF k_slR3 k_slR2F k_slR2 k_wi k_wv k_wown k_ailt k_ape k_ase k_apn k_anp k_ans ))

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, split and cut; nothing
closed. -/
macro "fcl0 " hp:ident : tactic =>
  `(tactic| (kopen
             cut_clauses2 [$hp:ident, upd_apply, Store.set_def, deadPc, HoldF, SeenDone, ROwn, WOwn,
                           SOwn, IsDone, String.reduceEq, Nat.reduceAdd]))

set_option hygiene false in
/-- What closes a cut clause. -/
macro "fend" : tactic =>
  `(tactic| ((try simp_all) <;>
             (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega) <;>
             (try (unfold InS; omega)) <;>
             (first
              | exact SLR.of trivial
              | exact SLR.of NPB.zero
              | exact SLS.of rfl
              | exact SLR.set_state (by assumption)
              | skip)))

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "fcl " hp:ident : tactic =>
  `(tactic| (fcl0 $hp <;> fend))

set_option hygiene false in
/-- The same after a write of a slot's word, the facts open already. -/
macro "fclw " hp:ident : tactic =>
  `(tactic| (cut_clauses2 [$hp:ident, upd_apply, Store.set_def, deadPc, HoldF, SeenDone, ROwn, WOwn,
                           SOwn, IsDone, String.reduceEq, Nat.reduceAdd] <;> fend))

set_option hygiene false in
/-- A debt to the readers kept. -/
macro "fowR " hp:ident : tactic =>
  `(tactic| (intro ho
             (try cut_simp [OwesR, $hp:ident, upd_apply, String.reduceEq] at ho ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- A debt to a slot's sender kept. -/
macro "fowS " hp:ident : tactic =>
  `(tactic| (intro y ho
             (try cut_simp [OwesS, $hp:ident, upd_apply, String.reduceEq] at ho ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- No ticket gained. -/
macro "ftk " hp:ident : tactic =>
  `(tactic| (intro ht
             (try cut_simp [Tk, $hp:ident, upd_apply, String.reduceEq] at ht ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- No hold gained (the conjunction). -/
macro "fhh2 " hp:ident : tactic =>
  `(tactic| (intro hh
             (try cut_simp [Hold, HoldF, SeenDone, ROwn, WOwn, IsDone, $hp:ident, upd_apply,
                            String.reduceEq] at hh ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- No hold gained. -/
macro "fhh " hp:ident : tactic =>
  `(tactic| (intro hh
             left
             (try cut_simp [Hold, HoldF, SeenDone, ROwn, WOwn, IsDone, $hp:ident, upd_apply,
                            String.reduceEq] at hh ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega) | (kcut $hp; simp_all; done)
                      | (kcut $hp; simp_all; omega))))

set_option hygiene false in
/-- A cover kept, on an aborted connection. -/
macro "fcov " hp:ident : tactic =>
  `(tactic| (intro ha y hy hp3 hcv
             (try cut_simp [Cover, $hp:ident, upd_apply, String.reduceEq] at hcv ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega)
                      | (rcases hcv with h1 | ⟨h1, h2⟩ <;>
                           first | exact h1 | (rw [← h1] at h2; exact absurd h2 hc)))))

set_option hygiene false in
/-- A cover kept. -/
macro "fcov2 " hp:ident : tactic =>
  `(tactic| (intro y hcv
             (try cut_simp [Cover, $hp:ident, upd_apply, String.reduceEq] at hcv ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- A cover of another slot kept across a write. -/
macro "fh5 " hp:ident : tactic =>
  `(tactic| (intro y hy hcv
             (try cut_simp [Cover, $hp:ident, upd_apply, String.reduceEq] at hcv ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega))))

set_option hygiene false in
/-- A role kept: the sender's, the filler's, the reader's. -/
macro "fkeep " hp:ident : tactic =>
  `(tactic| (intro hr
             (try cut_simp [SOwn, HoldF, ROwn, $hp:ident, upd_apply, String.reduceEq] at hr ⊢) <;>
               (first | omega | (simp_all; done) | (simp_all; omega) | (kcut $hp; simp_all; done)
                      | (kcut $hp; simp_all; omega))))

set_option hygiene false in
/-- A pc no instruction leads to. -/
macro "fdead " hp:ident : tactic =>
  `(tactic| exact ((h.cpu k).dead (by rw [$hp:ident]; simp [deadPc])).elim)

set_option hygiene false in
/-- The six conditions of a step that writes no word. -/
macro "flocr " hp:ident : tactic =>
  `(tactic| (refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · fowR $hp
             · fowS $hp
             · ftk $hp
             · fhh $hp
             · fcov $hp
             · fcl $hp
             · fkeep $hp
             · fkeep $hp
             · fkeep $hp))

set_option hygiene false in
/-- An instruction that writes no word. -/
macro "floc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             flocr $hp))

set_option hygiene false in
/-- A branch: its condition as a proposition, in each arm. -/
macro "fsplit " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;>
               (try (rename_i hc
                     first
                     | (replace hc := of_decide_eq_true hc)
                     | (replace hc : ¬ _ := fun hx => hc (decide_eq_true hx))
                     | (simp at hc)
                     | skip
                     try (replace hc := And.intro (of_decide_eq_true hc.1) hc.2)))))

set_option hygiene false in
/-- A branch. -/
macro "fbr " hp:ident : tactic =>
  `(tactic| (fsplit $hp <;> flocr $hp))

set_option hygiene false in
/-- A wake of a slot's sender. -/
macro "fbS " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.bumpS h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · fowR $hp
             · intro y hy ho
               (try cut_simp [OwesS, $hp:ident, upd_apply, String.reduceEq] at ho ⊢) <;>
                 (first | omega | (simp_all; done) | (simp_all; omega))
             · ftk $hp
             · fhh2 $hp
             · fcov2 $hp
             · fcl $hp
             · fkeep $hp
             · fkeep $hp
             · fkeep $hp))

set_option hygiene false in
/-- A wake of the readers. -/
macro "fbR " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.bumpR h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · fowS $hp
             · ftk $hp
             · fhh2 $hp
             · fcov2 $hp
             · fcl $hp
             · fkeep $hp
             · fkeep $hp
             · fkeep $hp))

set_option hygiene false in
/-- The draw of a ticket. -/
macro "fdraw " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.draw h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · fowR $hp
             · fowS $hp
             · simp [upd_apply]
             · fhh2 $hp
             · fcov2 $hp
             · fcl $hp
             · fkeep $hp
             · fkeep $hp
             · fkeep $hp))

set_option hygiene false in
/-- The abort's exchange. -/
macro "fabx " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.abortx h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · simp [OwesR]
             · fowS $hp
             · ftk $hp
             · fhh2 $hp
             · intro h0 y; simp [Cover, upd_apply, h0]
             · intro y hcv; simp [Cover, $hp:ident] at hcv
             · fcl $hp
             · fkeep $hp
             · fkeep $hp
             · fkeep $hp))

set_option hygiene false in
/-- The mount's exchange. -/
macro "fmnt " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "mounted" 0 = 0
             · simp only [hc, ite_true]
               refine Inv.mnt h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · fowR $hp
               · fowS $hp
               · ftk $hp
               · fhh2 $hp
               · fcov2 $hp
               · fcl $hp
               · fkeep $hp
               · fkeep $hp
               · fkeep $hp
             · simp only [hc, ite_false]
               flocr $hp))

-- BEGIN windows (files/fuse_mkstep.py)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · fbr hp   -- 0
  · floc hp   -- 1
  · fbr hp   -- 2
  · floc hp   -- 3
  · floc hp   -- 4
  · fbr hp   -- 5
  · floc hp   -- 6
  · floc hp   -- 7
  · fdead hp   -- 8
  · fdraw hp   -- 9
  · floc hp   -- 10
  · fbr hp   -- 11
  · floc hp   -- 12
  · fbr hp   -- 13
  · -- 14
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = 0
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_none (k := k) h (fun uq hu hin => by rw [hc] at hin; unfold InS at hin; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro hb; exfalso; unfold SPh at hb; omega
      · intro _; simp [HoldF, upd_apply]
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 15
  · floc hp   -- 16
  · floc hp   -- 17
  · floc hp   -- 18
  · floc hp   -- 19
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · fbr hp   -- 20
  · floc hp   -- 21
  · fbr hp   -- 22
  · floc hp   -- 23
  · floc hp   -- 24
  · fdead hp   -- 25
  · floc hp   -- 26
  · fbr hp   -- 27
  · floc hp   -- 28
  · floc hp   -- 29
  · fdead hp   -- 30
  · floc hp   -- 31
  · floc hp   -- 32
  · floc hp   -- 33
  · fbr hp   -- 34
  · -- 35
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inl (by simp [HoldF, hp])) rfl
    · exact h2_none (k := k) h (fun uq hu hin => by rw [k_fillv.2] at hin; unfold InS at hin; omega)
    · exact Or.inr (by simp [OwesR])
    · intro _; unfold Cover; simp [upd_apply, Store.set_def, k_nrn]
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro hb; exfalso; unfold SPh at hb; omega
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · floc hp   -- 36
  · -- 37
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inl (by simp [HoldF, hp])) rfl
    · exact h2_none (k := k) h (fun uq hu hin => by rw [k_fillv.2] at hin; unfold InS at hin; omega)
    · exact Or.inr (by simp [OwesR])
    · intro _; unfold Cover; simp [upd_apply, Store.set_def, k_nrz]
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro _; exact Or.inr (by simp [SOwn, upd_apply, k_nrz])
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · fbR hp   -- 38
  · floc hp   -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · fbr hp   -- 40
  · floc hp   -- 41
  · fbr hp   -- 42
  · floc hp   -- 43
  · -- 44
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 192
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_none (k := k) h (fun uq hu hin => by rw [hc] at hin; unfold InS at hin; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro hb; exfalso; unfold SPh at hb; omega
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · floc hp   -- 45
  · floc hp   -- 46
  · fdead hp   -- 47
  · fbr hp   -- 48
  · -- 49
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 128
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_self (k := k) h (by simp [SOwn, hp]) rfl
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inr (by simp [SOwn, upd_apply])
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · floc hp   -- 50
  · floc hp   -- 51
  · fbr hp   -- 52
  · floc hp   -- 53
  · -- 54
    step_simp hp prog_eq
    refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · fowR hp
    · fowS hp
    · ftk hp
    · intro hh
      have hd := hh
      simp [Hold, HoldF, SeenDone, ROwn, WOwn, IsDone, upd_apply] at hd
      exact Or.inr (by simpa [upd_apply] using h1_done (k := k) h (by simp [SOwn, hp]) hd)
    · fcov hp
    · fcl hp
    · fkeep hp
    · fkeep hp
    · fkeep hp
  · fbr hp   -- 55
  · floc hp   -- 56
  · floc hp   -- 57
  · floc hp   -- 58
  · fbr hp   -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 80 with hp
  · omega
  · floc hp   -- 60
  · floc hp   -- 61
  · floc hp   -- 62
  · floc hp   -- 63
  · fbr hp   -- 64
  · -- 65
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_self (k := k) h (by simp [SOwn, hp]) rfl
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro hb; exfalso; unfold SPh at hb; omega
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 66
  · floc hp   -- 67
  · floc hp   -- 68
  · fdead hp   -- 69
  · floc hp   -- 70
  · floc hp   -- 71
  · floc hp   -- 72
  · fbr hp   -- 73
  · floc hp   -- 74
  · fbr hp   -- 75
  · floc hp   -- 76
  · floc hp   -- 77
  · floc hp   -- 78
  · floc hp   -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 80 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · floc hp   -- 80
  · -- 81
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inr (Or.inl (by simp [SeenDone, hp]))) rfl
    · exact h2_self (k := k) h (by simp [SOwn, hp]) rfl
    · exact Or.inl (by unfold Pend; omega)
    · intro hp3; unfold Pend3 at hp3; omega
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro hb; exfalso; unfold SPh at hb; omega
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · floc hp   -- 82
  · fbr hp   -- 83
  · floc hp   -- 84
  · floc hp   -- 85
  · fbr hp   -- 86
  · floc hp   -- 87
  · floc hp   -- 88
  · fdead hp   -- 89
  · floc hp   -- 90
  · fbr hp   -- 91
  · floc hp   -- 92
  · fbr hp   -- 93
  · floc hp   -- 94
  · floc hp   -- 95
  · fdead hp   -- 96
  · floc hp   -- 97
  · fbr hp   -- 98
  · floc hp   -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 100 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · fbr hp   -- 100
  · -- 101
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 102
  · -- 103
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inl (by simp [ROwn, hp])))) rfl
    · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [k_rown] at hin; unfold InS at hin ⊢; omega)
    · exact Or.inl (by unfold Pend; omega)
    · intro _; unfold Cover; simp [upd_apply, Store.set_def]
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro _; exact Or.inl ⟨by rw [k_rown]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · fbS hp   -- 104
  · floc hp   -- 105
  · fbr hp   -- 106
  · -- 107
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st" + 256
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 108
  · fbS hp   -- 109
  · floc hp   -- 110
  · floc hp   -- 111
  · floc hp   -- 112
  · floc hp   -- 113
  · fdead hp   -- 114
  · floc hp   -- 115
  · -- 116
    fsplit hp
    · flocr hp
    · refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · fowR hp
      · fowS hp
      · ftk hp
      · fhh hp
      · fcov hp
      · fcl0 hp
        case slR2 =>
          exact (k_slR3 (by assumption)).imp
            (fun hx => hx.elim id (fun he => by rw [he]; unfold Pend; omega))
        all_goals fend
      · fkeep hp
      · fkeep hp
      · fkeep hp
  · -- 117
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_none (k := k) h (fun uq hu hin => by rw [hc] at hin; unfold InS at hin; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro hb; exfalso; unfold SPh at hb; omega
      · intro hb; exfalso; omega
      · intro _; simp [ROwn, upd_apply]
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 118
  · -- 119
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inl (by simp [ROwn, hp])))) rfl
    · exact h2_none (k := k) h (fun uq hu hin => by rw [k_rown] at hin; unfold InS at hin; omega)
    · exact Or.inl (by unfold Pend; omega)
    · intro hp3; unfold Pend3 at hp3; omega
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro hb; exfalso; unfold SPh at hb; omega
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 120 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · floc hp   -- 120
  · floc hp   -- 121
  · fdead hp   -- 122
  · floc hp   -- 123
  · -- 124
    step_simp hp prog_eq
    refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · fowR hp
    · fowS hp
    · ftk hp
    · fhh hp
    · fcov hp
    · fcl0 hp
      case slRs =>
        exact ((k_slRs (by assumption)).and (k_slR2 (by assumption))).imp
          (fun hx => NPB.succ hx.1 hx.2)
      all_goals fend
    · fkeep hp
    · fkeep hp
    · fkeep hp
  · floc hp   -- 125
  · fbr hp   -- 126
  · floc hp   -- 127
  · floc hp   -- 128
  · fbr hp   -- 129
  · floc hp   -- 130
  · fbr hp   -- 131
  · floc hp   -- 132
  · floc hp   -- 133
  · floc hp   -- 134
  · floc hp   -- 135
  · fbr hp   -- 136
  · floc hp   -- 137
  · floc hp   -- 138
  · fdead hp   -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · floc hp   -- 140
  · fbr hp   -- 141
  · floc hp   -- 142
  · floc hp   -- 143
  · fdead hp   -- 144
  · floc hp   -- 145
  · floc hp   -- 146
  · floc hp   -- 147
  · floc hp   -- 148
  · fbr hp   -- 149
  · floc hp   -- 150
  · floc hp   -- 151
  · fbr hp   -- 152
  · floc hp   -- 153
  · floc hp   -- 154
  · fdead hp   -- 155
  · floc hp   -- 156
  · fbr hp   -- 157
  · floc hp   -- 158
  · floc hp   -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 160 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 180) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 180 with hp
  · omega
  · fdead hp   -- 160
  · -- 161
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 384
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 162
  · floc hp   -- 163
  · floc hp   -- 164
  · fdead hp   -- 165
  · floc hp   -- 166
  · -- 167
    step_simp hp prog_eq
    kcut hp
    refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact h1_of_hold (k := k) h (Or.inr (Or.inr (Or.inr (by simp [WOwn, hp])))) rfl
    · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [k_wown] at hin; unfold InS at hin ⊢; omega)
    · exact Or.inl (by unfold Pend; omega)
    · intro hp3; unfold Pend3 at hp3; omega
    · fh5 hp
    · fowR hp
    · fowS hp
    · ftk hp
    · exact fun _ => Or.inr (by simp [upd_apply])
    · fclw hp
    · intro _; exact Or.inl ⟨by rw [k_wown]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
    · intro hb; exfalso; omega
    · intro hb; exfalso; omega
  · fbS hp   -- 168
  · floc hp   -- 169
  · fbr hp   -- 170
  · fabx hp   -- 171
  · fbR hp   -- 172
  · fbr hp   -- 173
  · floc hp   -- 174
  · fdead hp   -- 175
  · floc hp   -- 176
  · fbr hp   -- 177
  · -- 178
    step_simp hp prog_eq
    refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · fowR hp
    · fowS hp
    · ftk hp
    · fhh hp
    · intro ha y hy hp3 hcv
      cut_simp [Cover, hp, upd_apply, String.reduceEq] at hcv ⊢
      rcases Nat.lt_or_eq_of_le hcv with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by rw [heq]⟩
    · fcl hp
    · fkeep hp
    · fkeep hp
    · fkeep hp
  · fbr hp   -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w9 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 180 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 200 with hp
  · omega
  · -- 180
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 181
  · fbS hp   -- 182
  · floc hp   -- 183
  · floc hp   -- 184
  · fbr hp   -- 185
  · -- 186
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_trans (k := k) h (by simp [OwesS, upd_apply]) (fun uq hu hin => by rw [hc] at hin; unfold InS at hin ⊢; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro _; exact Or.inl ⟨by rw [hc]; unfold SPh; omega, fun hs => by simp [SOwn, hp] at hs⟩
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · fbr hp   -- 187
  · fbS hp   -- 188
  · floc hp   -- 189
  · floc hp   -- 190
  · -- 191
    fsplit hp
    · flocr hp
    · refine Inv.local h k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · fowR hp
      · fowS hp
      · ftk hp
      · fhh hp
      · intro ha y hy hp3 hcv
        cut_simp [Cover, hp, upd_apply, String.reduceEq] at hcv ⊢
        rcases hcv with h1 | ⟨h1, h2⟩
        · exact h1
        · exfalso
          kcut hp
          rw [h2, ← h1] at hp3
          unfold Pend3 at hp3
          omega
      · fcl hp
      · fkeep hp
      · fkeep hp
      · fkeep hp
  · -- 192
    step_simp hp prog_eq
    kcut hp
    by_cases hc : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "st"
    · simp only [hc, ite_true]
      refine Inv.write h k _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
      · exact h1_of_ph (k := k) h (by rw [hc]; unfold HoldPh; omega)
      · exact h2_none (k := k) h (fun uq hu hin => by rw [hc] at hin; unfold InS at hin; omega)
      · exact Or.inl (by unfold Pend; omega)
      · intro hp3; unfold Pend3 at hp3; omega
      · fh5 hp
      · fowR hp
      · fowS hp
      · ftk hp
      · exact fun _ => Or.inr (by simp [upd_apply])
      · fclw hp
      · intro hb; exfalso; unfold SPh at hb; omega
      · intro hb; exfalso; omega
      · intro hb; exfalso; omega
    · simp only [hc, ite_false]
      flocr hp
  · floc hp   -- 193
  · floc hp   -- 194
  · floc hp   -- 195
  · floc hp   -- 196
  · fbr hp   -- 197
  · floc hp   -- 198
  · floc hp   -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Inv_step_w10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 219) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 219 with hp
  · omega
  · fbr hp   -- 200
  · floc hp   -- 201
  · floc hp   -- 202
  · floc hp   -- 203
  · floc hp   -- 204
  · floc hp   -- 205
  · fbr hp   -- 206
  · floc hp   -- 207
  · fbr hp   -- 208
  · floc hp   -- 209
  · floc hp   -- 210
  · floc hp   -- 211
  · floc hp   -- 212
  · fbr hp   -- 213
  · floc hp   -- 214
  · floc hp   -- 215
  · floc hp   -- 216
  · fmnt hp   -- 217
  · floc hp   -- 218
  · omega

set_option maxRecDepth 20000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hN : (s.cpu k).pc < 219
  · have hw : (0 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 20) ∨ (20 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 40) ∨ (40 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 60) ∨ (60 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 80) ∨ (80 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 100) ∨ (100 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 120) ∨ (120 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 140) ∨ (140 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 160) ∨ (160 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 180) ∨ (180 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 200) ∨ (200 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 219) := by omega
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
    · exact Inv_step_w0 s k v h hw.1 hw.2
    · exact Inv_step_w1 s k v h hw.1 hw.2
    · exact Inv_step_w2 s k v h hw.1 hw.2
    · exact Inv_step_w3 s k v h hw.1 hw.2
    · exact Inv_step_w4 s k v h hw.1 hw.2
    · exact Inv_step_w5 s k v h hw.1 hw.2
    · exact Inv_step_w6 s k v h hw.1 hw.2
    · exact Inv_step_w7 s k v h hw.1 hw.2
    · exact Inv_step_w8 s k v h hw.1 hw.2
    · exact Inv_step_w9 s k v h hw.1 hw.2
    · exact Inv_step_w10 s k v h hw.1 hw.2
  · step_halted prog prog_eq h (s.cpu k).pc
-- END windows

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- A request is delivered to one reader: two CPUs that have claimed
one slot's request for reading are one CPU. -/
theorem take_once {s : Sys n} (hr : Reach prog (init n) s) (j k : Fin n)
    (hj : ROwn (s.cpu j)) (hk : ROwn (s.cpu k)) (hi : (s.cpu j).l "i" = (s.cpu k).l "i") : j = k :=
  (Inv_reach hr).hexcl j k (Or.inr (Or.inr (Or.inl hj))) (Or.inr (Or.inr (Or.inl hk))) hi

/-- A request is answered by one reply: two CPUs whose replies have
claimed one slot's request are one CPU. -/
theorem reply_once {s : Sys n} (hr : Reach prog (init n) s) (j k : Fin n)
    (hj : WOwn (s.cpu j)) (hk : WOwn (s.cpu k)) (hi : (s.cpu j).l "i" = (s.cpu k).l "i") : j = k :=
  (Inv_reach hr).hexcl j k (Or.inr (Or.inr (Or.inr hj))) (Or.inr (Or.inr (Or.inr hk))) hi

/-- And only by a reply with its id: a reply that has claimed a slot
whose request has a sender waiting names that sender's unique id,
and the slot's word is that request being answered. -/
theorem reply_exact {s : Sys n} (hr : Reach prog (init n) s) (j k : Fin n)
    (hk : WOwn (s.cpu k)) (hj : SOwn (s.cpu j)) (hi : (s.cpu j).l "i" = (s.cpu k).l "i") :
    (s.cpu j).l "uq" = (s.cpu k).l "uq" ∧
      s.g "state" ((s.cpu j).l "i") = (s.cpu j).l "uq" + 448 := by
  have h := Inv_reach hr
  obtain ⟨hu, hl, hin⟩ := (h.cpu j).sown_uq hj
  have hw := (h.cpu k).wown hk
  have hk' := hk
  unfold WOwn at hk'
  obtain ⟨_, hv⟩ := (h.cpu k).wv (by omega)
  rw [← hi] at hw hv
  unfold InS at hin
  omega

/-- A request that is answered stays answered until its sender frees
it: the sender that has seen its request done knows the slot's word
exactly, and the word is no request with the daemon, so no reply's
claim succeeds on it. -/
theorem answered_stays {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hk : SeenDone (s.cpu k)) :
    s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 512 ∨
      s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 576 := by
  obtain ⟨hv, hd⟩ := ((Inv_reach hr).cpu k).done hk
  unfold IsDone at hd
  omega

/-- The memory of a request: the CPUs that may touch a slot's fields
(the sender filling it, the reader copying it out, the writer copying
a reply in, the sender collecting) are one at a time. -/
theorem own_excl {s : Sys n} (hr : Reach prog (init n) s) (j k : Fin n)
    (hj : Hold (s.cpu j)) (hk : Hold (s.cpu k)) (hi : (s.cpu j).l "i" = (s.cpu k).l "i") : j = k :=
  (Inv_reach hr).hexcl j k hj hk hi

/-- A slot has one sender: two senders whose requests in flight are
in one slot are one CPU; and a sender's slot holds its request, by
its unique id, until the sender itself frees it. -/
theorem sender_owns {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (hk : SOwn (s.cpu k)) :
    InS (s.g "state" ((s.cpu k).l "i")) ((s.cpu k).l "uq") ∧
      ∀ j, SOwn (s.cpu j) → (s.cpu j).l "i" = (s.cpu k).l "i" → j = k := by
  have h := Inv_reach hr
  refine ⟨(h.cpu k).sown hk, fun j hj hi => ?_⟩
  exact Classical.byContradiction fun hjk => h2_selfF h hk rfl j hjk hj hi

/-- No request is an orphan: a slot's word that is not free is
queued with no reply expected (PENDN: whichever reader or abort
takes it frees it), or has the CPU that frees it: a word in FILL the
sender filling it, a word in READN the reader copying it out, a word
in any other phase the sender of its request. -/
theorem no_orphan {s : Sys n} (hr : Reach prog (init n) s) (x : Nat) (hx : x < 64) :
    (SPh (s.g "state" x) x → ∃ j, SOwn (s.cpu j) ∧ (s.cpu j).l "i" = x) ∧
    (s.g "state" x % 1024 = 64 + x → ∃ j, HoldF (s.cpu j) ∧ (s.cpu j).l "i" = x) ∧
    (s.g "state" x % 1024 = 320 + x → ∃ j, ROwn (s.cpu j) ∧ (s.cpu j).l "i" = x) :=
  ⟨(Inv_reach hr).orphS x hx, (Inv_reach hr).orphF x hx, (Inv_reach hr).orphN x hx⟩

/-- A unique id is used once: two senders with tickets have
different tickets, and a ticket is below the counter, which only
counts up (`ctr_mono`): the ids already drawn are never drawn
again. -/
theorem ticket_fresh {s : Sys n} (hr : Reach prog (init n) s) (j k : Fin n)
    (hj : Tk (s.cpu j)) (hk : Tk (s.cpu k)) :
    (s.cpu k).l "u" < s.g "ctr" 0 ∧ ((s.cpu j).l "u" = (s.cpu k).l "u" → j = k) :=
  ⟨((Inv_reach hr).cpu k).tkt hk, (Inv_reach hr).tdist j k hj hk⟩

/-- No lost wakeup for a sender: in its wait, with its wait word
still what it read, if the slot's word is no longer what it loaded
(a reply written, the connection aborted, the request read) then a
wake of the slot is owed. -/
theorem no_lost_wakeup_sender {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 71 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 79)
    (hq : s.g "seq" ((s.cpu k).l "i") = (s.cpu k).l "sq")
    (hc : s.g "state" ((s.cpu k).l "i") ≠ (s.cpu k).l "st") :
    owedS s ((s.cpu k).l "i") := by
  rcases (((Inv_reach hr).cpu k).slS (by omega)).h hq with h1 | h1
  · exact absurd h1 hc
  · exact h1

/-- So a sender is not left asleep on a request that is answered or
aborted: what it loaded before it slept was neither. -/
theorem sender_not_left {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 71 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 79)
    (hq : s.g "seq" ((s.cpu k).l "i") = (s.cpu k).l "sq")
    (hd : s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 512 ∨
          s.g "state" ((s.cpu k).l "i") = (s.cpu k).l "uq" + 576) :
    owedS s ((s.cpu k).l "i") := by
  refine no_lost_wakeup_sender hr k hp hq (fun he => ?_)
  have hn := ((Inv_reach hr).cpu k).stnd (by omega)
  unfold IsDone at hn
  omega

/-- No lost wakeup for a reader: in its wait, with the readers' wait
word still what it read, if a request is queued or the connection is
aborted then a wake of the readers is owed. -/
theorem no_lost_wakeup_reader {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 127 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 135)
    (hq : s.g "rseq" 0 = (s.cpu k).l "sq")
    (hc : s.g "abort" 0 ≠ 0 ∨ ∃ x, x < 64 ∧ Pend (s.g "state" x) x) :
    owedR s := by
  have hk := (Inv_reach hr).cpu k
  have ha := hk.arm hp
  rcases hc with hc | ⟨x, hx, hpx⟩
  · rcases (hk.slRa (by omega) ha).h hq with h1 | h1
    · exact absurd h1 hc
    · exact h1
  · rcases (hk.slRs (by omega) ha).h hq with h1 | h1
    · exact absurd hpx (h1.h x (by have := hk.ige (by omega); omega) hx)
    · exact h1

/-- After an abort no request is left to itself: on an aborted
connection every slot whose word is queued or with the daemon has a
CPU that will end it (the abort's scan, not yet past it, or the
sender or reader that put the word there and will now look at the
abort word). -/
theorem abort_covers {s : Sys n} (hr : Reach prog (init n) s) (ha : s.g "abort" 0 ≠ 0)
    (x : Nat) (hx : x < 64) (hp : Pend3 (s.g "state" x) x) : ∃ j, Cover s.g (s.cpu j) x :=
  (Inv_reach hr).ab ha x hx hp

set_option maxRecDepth 100000 in
/-- The debt to the readers is paid: the CPU that owes it still owes
it after its own next step, or that step counted their wait word
up. -/
theorem oweR_paid (s : Sys n) (j : Fin n) (v : Nat) (ho : OwesR (s.cpu j)) :
    OwesR ((step prog s j v).cpu j) ∨ (step prog s j v).g "rseq" 0 = s.g "rseq" 0 + 1 := by
  rcases ho with hp | hp | hp
  · left; step_simp hp prog_eq; simp [OwesR]
  · right; step_simp hp prog_eq; simp [Store.set_def]
  · right; step_simp hp prog_eq; simp [Store.set_def]

set_option maxRecDepth 100000 in
/-- No instruction but the draw writes the counter. -/
theorem ctr_tbl : Wait.allPcs prog (fun pc ins => pc == 9 || ins.keepsW "ctr") = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- The counter only counts up. -/
theorem ctr_mono (s : Sys n) (k : Fin n) (v : Nat) :
    s.g "ctr" 0 ≤ (step prog s k v).g "ctr" 0 := by
  by_cases hp : (s.cpu k).pc = 9
  · step_simp hp prog_eq; simp [Store.set_def]
  · refine Nat.le_of_eq (step_keepsW (fun ins hi => ?_) 0).symm
    have := Wait.allPcs_at ctr_tbl hi
    simpa [hp] using this

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem fuse_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem take_once_tso {T : SysT n} (h : ReachT prog (initT n) T) (j k : Fin n)
    (hj : ROwn (T.cpu j)) (hk : ROwn (T.cpu k)) (hi : (T.cpu j).l "i" = (T.cpu k).l "i") : j = k :=
  take_once (fuse_tso h).1 j k hj hk hi

theorem reply_once_tso {T : SysT n} (h : ReachT prog (initT n) T) (j k : Fin n)
    (hj : WOwn (T.cpu j)) (hk : WOwn (T.cpu k)) (hi : (T.cpu j).l "i" = (T.cpu k).l "i") : j = k :=
  reply_once (fuse_tso h).1 j k hj hk hi

theorem own_excl_tso {T : SysT n} (h : ReachT prog (initT n) T) (j k : Fin n)
    (hj : Hold (T.cpu j)) (hk : Hold (T.cpu k)) (hi : (T.cpu j).l "i" = (T.cpu k).l "i") : j = k :=
  own_excl (fuse_tso h).1 j k hj hk hi

theorem no_lost_wakeup_sender_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 71 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 79)
    (hq : T.g "seq" ((T.cpu k).l "i") = (T.cpu k).l "sq")
    (hc : T.g "state" ((T.cpu k).l "i") ≠ (T.cpu k).l "st") :
    owedS T.toSC ((T.cpu k).l "i") :=
  no_lost_wakeup_sender (fuse_tso h).1 k hp hq hc

theorem no_lost_wakeup_reader_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 127 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 135)
    (hq : T.g "rseq" 0 = (T.cpu k).l "sq")
    (hc : T.g "abort" 0 ≠ 0 ∨ ∃ x, x < 64 ∧ Pend (T.g "state" x) x) :
    owedR T.toSC :=
  no_lost_wakeup_reader (fuse_tso h).1 k hp hq hc

theorem abort_covers_tso {T : SysT n} (h : ReachT prog (initT n) T) (ha : T.g "abort" 0 ≠ 0)
    (x : Nat) (hx : x < 64) (hp : Pend3 (T.g "state" x) x) : ∃ j, Cover T.g (T.cpu j) x :=
  abort_covers (fuse_tso h).1 ha x hx hp

/-- info: 'Files.Fuse.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Fuse.fuse_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fuse_tso

end Files.Fuse
