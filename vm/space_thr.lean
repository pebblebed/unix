-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space

/-!
# vm/space_thr.lean

The steps of vm/space.lean's invariant at the instructions of a
space's thread, its eviction and the leave round (PLAN.md, v7c2): the
destroyer's take of the thread (pc 86), the eviction's read, branch
and push (90, 91, 92), the wait's two exits (97, 99), the lend (122),
the detach (138), the handler's read of what it owes (143) and the
acknowledgement (152). The other instructions of those rounds are
plain steps and are closed in the windows (space_step_e.lean,
space_step_f.lean); the switch's exchanges are vm/space.lean's
`Inv.switch`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- Another CPU `c`'s frame after `k` wrote one word of `own`: a word
that named `c` is not the one written, and `c`'s own space's, if it
was nobody's, is not either or is nobody's still. -/
macro "sp_frame_own " c:ident : tactic =>
  `(tactic| sp_frame $c (first
      | (intro X hX; simp only [Store.set_def, true_and]; split
         · rename_i e; rw [e] at hX; exfalso; omega
         · exact hX)
      | (intro _ h0; simp only [Store.set_def, true_and]; split
         · rename_i e; first | (exfalso; omega) | (rw [e] at h0; exfalso; omega) | rfl
         · exact h0)))

set_option maxHeartbeats 4000000 in
/-- pc 86, the destroy's take of its space's thread: the compare and
swap of `own[S]` from nobody to this CPU, for ever. -/
theorem Inv.take (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 86) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  by_cases e : s.g "own" ((s.cpu k).id + 1) = 0
  · simp only [e, ite_true]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_set⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; sp_ok hp
      · simp only [upd_ne _ _ _ _ hck]
        have hne := h.id_ne hck
        sp_frame_own c
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · simp only [e, ite_false]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (by sp_ev hp) ?_
    sp_ok hp

set_option maxHeartbeats 4000000 in
/-- pc 122, the lend: the space's thread, if it is nobody's, comes to
be CPU `to`'s. No clause of this CPU reads the word's new value. -/
theorem Inv.lend (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 122) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  by_cases e : s.g "own" ((s.cpu k).id + 1) = 0
  · simp only [e, ite_true]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_set⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        refine CpuOK.frame (g := s.g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · sp_ok hp
        all_goals first
          | (simp [Store.set_def]; done)
          | (intro j hj; simp [Store.set_def]; done)
          | (intros; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; assumption)
          | (intro X hX; simp only [Store.set_def, true_and]; split
             · rename_i e'; rw [e'] at hX; exfalso; omega
             · exact hX)
          | (intro hp4 _; simp at hp4)
      · simp only [upd_ne _ _ _ _ hck]
        have hne := h.id_ne hck
        sp_frame_own c
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · simp only [e, ite_false]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (by sp_ev hp) ?_
    sp_ok hp

set_option maxHeartbeats 4000000 in
/-- pc 138, the detach: the thread this CPU had is nobody's. The root
stays loaded: the lazy root an eviction is for. -/
theorem Inv.detach (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 138) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hh := hk.hH (Or.inr hp)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
    h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
    h.oweVal_same (by intro i; simp [Store.set_def]), fun X hX => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame_own c
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · simp only [Store.set_def, true_and] at hX
    split at hX
    · exact absurd rfl hX
    · exact h.ownCpu X hX

/-- pc 90, the eviction's read of CPU `t`'s root word: the CPU is
past the read unless the word names the space. -/
theorem Inv.loadY (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) ?_ ?_
  · intro d hr hc
    have h0 := h.ev k d (by simp [evR, hp]) hc
    simp [rdF, hp] at h0
    simp only [rdF, upd_apply, String.reduceEq, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false,
               or_self, or_false, false_or]
    rcases h0 with h1 | h1
    · left
      by_cases e : d.val = (s.cpu k).l "tc"
      · have hc' : s.g "cr3" ((s.cpu k).l "tc") = (s.cpu k).id + 1 := by rw [← e]; exact hc
        simp [hc', e]
      · split <;> omega
    · exact Or.inr h1
  · sp_ok hp

/-- pc 91, the branch on the word read. -/
theorem Inv.evBr (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 91) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  by_cases hc : (s.cpu k).l "y" = (s.cpu k).l "S"
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hc, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false, decide_eq_true_eq]
    refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) ?_ ?_
    · intro d
      refine (h.ev k d).mono rfl (fun _ => ⟨by simp [evR, hp], ?_⟩)
      simp only [rdF, hp, Nat.reduceEqDiff, ↓reduceIte, or_true, true_or, or_false, false_or]
      split <;> omega
    · sp_ok hp

set_option maxHeartbeats 4000000 in
/-- pc 92, the push: CPU `t` owes this initiator its space. -/
theorem Inv.push (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 92) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  have ht := hk.tlt (Or.inl (by omega))
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun c d => ?_, fun q d hd => ?_,
    h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro d hd h0; simp only [Store.set_def, true_and]; split <;> first | (exfalso; omega) | exact h0)
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · intro hr hc
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at hc ⊢
    have hd4 : d.val < 4096 := by
      have := (h.cpu d).cr3Lt (by rw [h.ids d, hc]; omega)
      rw [h.ids d] at this; exact this
    by_cases hck : c = k
    · subst hck
      simp only [upd_same] at hr hc ⊢
      by_cases e : d.val = (s.cpu c).l "tc"
      · right; simp [e]
      · have h0 := h.ev c d (by simp [evR, hp]) hc
        simp [rdF, hp] at h0
        rcases h0 with h1 | h1
        · left; simp [rdF, upd_apply]; omega
        · right; split <;> first | rfl | exact h1
    · simp only [upd_ne _ _ _ _ hck] at hr hc ⊢
      have hne := h.id_ne hck
      rcases h.ev c d hr hc with h1 | h1
      · exact Or.inl h1
      · right; split <;> first | (exfalso; omega) | exact h1
  · simp only [Store.set_def, true_and]
    split
    · rename_i e
      have : q = (s.cpu k).id := by omega
      right; omega
    · exact h.oweVal q d hd

/-- pc 99 with nothing owed by CPU `t`: the wait has seen it. -/
theorem Inv.waitSeen (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 99) (hc : (s.cpu k).l "d" = 0) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hnext : owedNone (s.g "owe") (s.cpu k).id ((s.cpu k).l "tc" + 1) :=
    owedNone_succ (hk.wtA (Or.inl (by omega))) (hk.wd (Or.inl hp) hc)
  sp_branch hp hc

/-- pc 97 past the last CPU: nothing is owed. -/
theorem Inv.waitDone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 97) (hc : ¬ (s.cpu k).l "tc" < 4096) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hall : owedNone (s.g "owe") (s.cpu k).id 4096 := owedNone_all (by omega) (hk.wtA (Or.inl (by omega)))
  sp_branch hp hc

/-- pc 143, the handler's read of what this CPU owes initiator `q`:
nothing, or `q`'s space. -/
theorem Inv.loadArg (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 143) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hval := h.oweVal ((s.cpu k).l "q") (s.cpu k).id (hk.lLt (by omega))
  sp_local hp

set_option maxHeartbeats 4000000 in
/-- pc 152, the acknowledgement: this CPU owes initiator `q` nothing,
and has not `q`'s space loaded. -/
theorem Inv.clear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 152) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lLt (by omega)
  have hpost := hk.postL (by omega)
  have hargN := hk.argN (by omega)
  have hargV := hk.argV (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, fun c d => ?_, fun q d hd => ?_,
    h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro d hd h0; simp only [Store.set_def, true_and]; split <;> first | rfl | exact h0)
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · intro hr hc
    simp only [Store.set_def, String.reduceEq, false_and, ite_false, true_and] at hc ⊢
    have hd4 : d.val < 4096 := by
      have := (h.cpu d).cr3Lt (by rw [h.ids d, hc]; omega)
      rw [h.ids d] at this; exact this
    have hout : ¬ evR 153 := by simp [evR]
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hr; exact absurd hr hout
    · simp only [upd_ne _ _ _ _ hck] at hr hc ⊢
      rcases h.ev c d hr hc with h1 | h1
      · exact Or.inl h1
      · right
        split
        · rename_i e
          exfalso
          have hq : (s.cpu k).l "q" = (s.cpu c).id ∧ d.val = (s.cpu k).id := by omega
          rw [hq.2] at hc
          omega
        · exact h1
  · simp only [Store.set_def, true_and]
    split
    · exact Or.inl rfl
    · exact h.oweVal q d hd

end VM.Space
