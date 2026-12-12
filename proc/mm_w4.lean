-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w4.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes a word of a group, the thread
record or a lock (PLAN.md, p7 and PEB-1121; proc/mm_step.lean has
the lemma and the tactics):

    49, 235         proc_new: the group's mm word from NULL
    51, 237         proc_tree_enter: one thread to come
    63              a thread taken up from the record
    75, 199         the lock's compare-and-swap
    81, 221         the lock's release
    125, 131        exec's mark, taken and cleared
    132             exec's switch
    139, 142        the exit's count down
    145             the last thread takes the mm off the group
    173             the thread record reserved
    177             proc_tree_thread_in
    242             the thread made runnable, or the record back

A write of a group's mm word or of its count has to leave every
other CPU's `uses` and `sole` standing, and that is where the
callers' rule is used: the writer is the group's one thread, or
the group has none, so a second CPU of that group inside a call
would be a second thread counted (`thr_two`, `thr_pos`,
`thr_gmm`).
-/

set_option warningAsError true
set_option maxRecDepth 16000
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat}

theorem st49 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "gmm" ((s.cpu k).l "cg") = 0
  · simp only [hc, ite_true]
    have g1 := sum_ge s k heldM ((s.cpu k).l "n")
    mm_rd [hp] at g1
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hu => ?_)
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      have ht := thr_at h c (Or.inl hu)
      have := thr_gmm h c ht.1 ht.2.1 ht.2.2
      have e : (s.cpu c).l "g" ≠ (s.cpu k).l "cg" := fun e => this (e ▸ hc)
      simp [Store.set_def, e]
    · intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
      have hx0 : x ≠ 0 := by omega
      have hx0' : (0 : Nat) ≠ x := by omega
      obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := h.mm x hx
      have u := grpOf_upd s.g ((s.cpu k).l "cg") ((s.cpu k).l "n") x (by simp only [NG]; omega)
      have p1 := eq1_spec (s.g "gmm" ((s.cpu k).l "cg")) x
      have p2 := eq1_spec ((s.cpu k).l "n") x
      rw [hc] at u p1
      by_cases hxi : ((s.cpu k).l "n") = x
      · subst hxi
        (try mm_rd [hp, hx0, hx0', f_ptZ, hc] at e1 e2 e3 e4 e5 e6)
        constructor <;> (try mm_w [hp]) <;> omega
      · (try mm_rd [hp, hx0, hx0', hxi, f_ptZ, hc] at e1 e2 e3 e4 e5 e6)
        constructor <;> (try mm_w [hp]) <;> omega
    · mm_gr hp ((s.cpu k).l "cg") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k gW ((s.cpu k).l "cg")
  mm_rd [hp] at g1
  obtain ⟨qtb, qtn, qg0, qg1⟩ := h.gr ((s.cpu k).l "cg") (by omega) (by simp only [NG]; omega)
  have hz : s.g "gnt" ((s.cpu k).l "cg") = 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hs => ?_)
    have := (h.glob c).sole hs
    have e : (s.cpu c).l "g" ≠ (s.cpu k).l "cg" := fun e => by rw [e, hz] at this; omega
    simp [Store.set_def, e]
  · mm_gr hp ((s.cpu k).l "cg") [hp]

theorem st63 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "tbox" 0 = ((s.cpu k).l "a")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ ?_ (by simp [Store.set_def]) (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_gr hp ((s.cpu k).l "a") [hc]
    · intro R e
      have ob := h.box
      simp only [NG] at ob
      (try mm_rd [hp] at e)
      (try mm_w [hp]) <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st75 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      have := (h.glob c).holds hh
      by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
      · rw [e] at this; omega
      · simp [Store.set_def, e]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st81 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have := (h.glob c).holds hh
    by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exfalso; rw [e, f_holds] at this; exact id_ne h hck (by omega)
    · simp [Store.set_def, e]

theorem st125 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 125) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "gex" ((s.cpu k).l "g") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% ?_ ?_
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_ex hp ((s.cpu k).l "g") [hc]
    · intro x
      have := h.ex1 x
      simp only [Store.set_def]
      split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st131 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 131) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% ?_ ?_
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_ex hp ((s.cpu k).l "g") [hp]
  · intro x
    have := h.ex1 x
    simp only [Store.set_def]
    split <;> omega

theorem st132 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 132) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have ht := thr_at h k (Or.inr (by omega))
  obtain ⟨qtb, qtn, qg0, qg1⟩ := h.gr ((s.cpu k).l "g") ht.1 ht.2.1
  have hold : s.g "gmm" ((s.cpu k).l "g") ≠ 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hu => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have hc := thr_at h c (Or.inl hu)
    have e : (s.cpu c).l "g" ≠ (s.cpu k).l "g" := fun e => by
      have := thr_two h hck ht.1 ht.2.1 (e ▸ hc.2.2) ht.2.2
      omega
    simp [Store.set_def, e]
  · intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := h.mm x hx
    have u := grpOf_upd s.g ((s.cpu k).l "g") ((s.cpu k).l "n") x ht.2.1
    have p1 := eq1_spec (s.g "gmm" ((s.cpu k).l "g")) x
    have p2 := eq1_spec ((s.cpu k).l "n") x
    have g1 := sum_ge s k heldM x
    have g2 : s.g "gmm" ((s.cpu k).l "g") = x → 1 ≤ grpOf s.g x := fun e => grpOf_pos s.g _ x ht.2.1 e
    by_cases h1 : ((s.cpu k).l "n") = x <;> by_cases h2 : s.g "gmm" ((s.cpu k).l "g") = x <;>
      (try mm_rd [hp, hx0, hx0', h1, h2, f_ptZ] at e1 e2 e3 e4 e5 e6 g1) <;>
      constructor <;> (try mm_w [hp]) <;> omega
  · mm_gr hp ((s.cpu k).l "g") [hp]

theorem st139 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 139) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hg1 : 1 ≤ ((s.cpu k).l "g") := by omega
  have hg2 : ((s.cpu k).l "g") ≤ NG := by simp only [NG]; omega
  have hk1 : 1 ≤ thrT (s.cpu k) ((s.cpu k).l "g") := by simp [thrT, hp]
  have g1 := sum_ge s k thrT ((s.cpu k).l "g")
  by_cases hc : s.g "gnt" ((s.cpu k).l "g") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hs => ?_)
      have hc1 := (h.glob c).sole hs
      have ht := thr_at h c (Or.inr (by omega))
      have e : (s.cpu c).l "g" ≠ (s.cpu k).l "g" := fun e => by
        have := thr_two h hck hg1 hg2 (e ▸ ht.2.2) hk1
        rw [e] at hc1; omega
      simp [Store.set_def, e]
    · by_cases h1 : ((s.cpu k).l "ov") = 1
      · mm_gr hp ((s.cpu k).l "g") [hc, h1]
      · mm_gr hp ((s.cpu k).l "g") [hc, h1]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st142 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 142) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hg1 : 1 ≤ ((s.cpu k).l "g") := by omega
  have hg2 : ((s.cpu k).l "g") ≤ NG := by simp only [NG]; omega
  have hk1 : 1 ≤ thrT (s.cpu k) ((s.cpu k).l "g") := by simp [thrT, hp]
  have g1 := sum_ge s k thrT ((s.cpu k).l "g")
  by_cases hc : s.g "gnt" ((s.cpu k).l "g") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hs => ?_)
      have hc1 := (h.glob c).sole hs
      have ht := thr_at h c (Or.inr (by omega))
      have e : (s.cpu c).l "g" ≠ (s.cpu k).l "g" := fun e => by
        have := thr_two h hck hg1 hg2 (e ▸ ht.2.2) hk1
        rw [e] at hc1; omega
      simp [Store.set_def, e]
    · by_cases h1 : ((s.cpu k).l "ov") = 1
      · mm_gr hp ((s.cpu k).l "g") [hc, h1]
      · mm_gr hp ((s.cpu k).l "g") [hc, h1]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st145 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 145) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hg1 : 1 ≤ ((s.cpu k).l "g") := by omega
  have hg2 : ((s.cpu k).l "g") ≤ NG := by simp only [NG]; omega
  have gw := sum_ge s k gW ((s.cpu k).l "g")
  mm_rd [hp] at gw
  obtain ⟨qtb, qtn, qg0, qg1⟩ := h.gr ((s.cpu k).l "g") hg1 hg2
  have hz : s.g "gnt" ((s.cpu k).l "g") = 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hu => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have hc := thr_at h c (Or.inl hu)
    have e : (s.cpu c).l "g" ≠ (s.cpu k).l "g" := fun e => by
      have := thr_pos h c hc.1 hc.2.1 hc.2.2
      rw [e] at this; omega
    simp [Store.set_def, e]
  · intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := h.mm x hx
    have u := grpOf_upd s.g ((s.cpu k).l "g") 0 x hg2
    have p1 := eq1_spec (s.g "gmm" ((s.cpu k).l "g")) x
    have p2 := eq1_spec 0 x
    have g1 := sum_ge s k heldM x
    have g2 : s.g "gmm" ((s.cpu k).l "g") = x → 1 ≤ grpOf s.g x := fun e => grpOf_pos s.g _ x hg2 e
    by_cases h2 : s.g "gmm" ((s.cpu k).l "g") = x <;>
      (try mm_rd [hp, hx0, hx0', h2, f_ptZ] at e1 e2 e3 e4 e5 e6 g1) <;>
      constructor <;> (try mm_w [hp]) <;> omega
  · mm_gr hp ((s.cpu k).l "g") [hp]

theorem st173 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 173) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "tbox" 0 = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ ?_ (by simp [Store.set_def, NG]) (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro x hx hx2 T W e1 e2
      have hx0 : x ≠ 0 := by omega
      have hx0' : (0 : Nat) ≠ x := by omega
      obtain ⟨otb, otn, og0, og1⟩ := h.gr x hx hx2
      simp only [NG] at hx2
      (try mm_rd [hp, hx0, hx0'] at e1 e2)
      constructor <;> (try mm_w [hp]) <;> omega
    · intro R e
      have ob := h.box
      simp only [NG] at ob
      (try mm_rd [hp, hc] at e)
      (try mm_w [hp]) <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st177 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 177) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_cgG]
  have hg1 : 1 ≤ ((s.cpu k).l "g") := by omega
  have hg2 : ((s.cpu k).l "g") ≤ NG := by simp only [NG]; omega
  have hk1 : 1 ≤ thrT (s.cpu k) ((s.cpu k).l "g") := by simp [thrT, hp]
  have g1 := sum_ge s k thrT ((s.cpu k).l "g")
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hs => ?_)
    have hc1 := (h.glob c).sole hs
    have ht := thr_at h c (Or.inr (by omega))
    have e : (s.cpu c).l "g" ≠ (s.cpu k).l "g" := fun e => by
      have := thr_two h hck hg1 hg2 (e ▸ ht.2.2) hk1
      rw [e] at hc1; omega
    simp [Store.set_def, e]
  · mm_gr hp ((s.cpu k).l "g") [f_cgG]

theorem st199 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 199) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "owner" ((s.cpu k).l "l") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      have := (h.glob c).holds hh
      by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
      · rw [e] at this; omega
      · simp [Store.set_def, e]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st221 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 221) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun hh => ?_) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have := (h.glob c).holds hh
    by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exfalso; rw [e, f_holds] at this; exact id_ne h hck (by omega)
    · simp [Store.set_def, e]

theorem st235 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 235) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "gmm" ((s.cpu k).l "cg") = 0
  · simp only [hc, ite_true]
    have g1 := sum_ge s k heldM ((s.cpu k).l "n")
    mm_rd [hp] at g1
    refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · intro c hck
      refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hu => ?_)
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      have ht := thr_at h c (Or.inl hu)
      have := thr_gmm h c ht.1 ht.2.1 ht.2.2
      have e : (s.cpu c).l "g" ≠ (s.cpu k).l "cg" := fun e => this (e ▸ hc)
      simp [Store.set_def, e]
    · intro x hx H F A TA TB FF e1 e2 e3 e4 e5 e6
      have hx0 : x ≠ 0 := by omega
      have hx0' : (0 : Nat) ≠ x := by omega
      obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := h.mm x hx
      have u := grpOf_upd s.g ((s.cpu k).l "cg") ((s.cpu k).l "n") x (by simp only [NG]; omega)
      have p1 := eq1_spec (s.g "gmm" ((s.cpu k).l "cg")) x
      have p2 := eq1_spec ((s.cpu k).l "n") x
      rw [hc] at u p1
      by_cases hxi : ((s.cpu k).l "n") = x
      · subst hxi
        (try mm_rd [hp, hx0, hx0', f_ptZ, hc] at e1 e2 e3 e4 e5 e6)
        constructor <;> (try mm_w [hp]) <;> omega
      · (try mm_rd [hp, hx0, hx0', hxi, f_ptZ, hc] at e1 e2 e3 e4 e5 e6)
        constructor <;> (try mm_w [hp]) <;> omega
    · mm_gr hp ((s.cpu k).l "cg") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st237 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 237) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k gW ((s.cpu k).l "cg")
  mm_rd [hp] at g1
  obtain ⟨qtb, qtn, qg0, qg1⟩ := h.gr ((s.cpu k).l "cg") (by omega) (by simp only [NG]; omega)
  have hz : s.g "gnt" ((s.cpu k).l "cg") = 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    refine (h.glob c).frame (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun hs => ?_)
    have := (h.glob c).sole hs
    have e : (s.cpu c).l "g" ≠ (s.cpu k).l "cg" := fun e => by rw [e, hz] at this; omega
    simp [Store.set_def, e]
  · mm_gr hp ((s.cpu k).l "cg") [hp]

theorem st242 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 242) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hr := cpuSum_ge s.cpu rsvW k
  mm_rd [hp] at hr
  have hb : s.g "tbox" 0 = 4 := by
    have ob := h.box
    simp only [NG] at ob; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) ?_ ?_ ?_ (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_gr hp ((s.cpu k).l "cg") [hb]
  · intro R e
    have ob := h.box
    simp only [NG] at ob
    (try mm_rd [hp] at e)
    (try mm_w [hp]) <;> omega
  · simp only [Store.set_def, and_self, ↓reduceIte, NG]; omega

end Proc.Mm
