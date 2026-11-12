-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_w6

/-!
# concurrency/turnstile2_w6t.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, B2's T.6): the move's writes between its unlink
and its link, which change no list. Pc 110 (the tail of a level whose
last thread was moved), 112 (`tprev` of the thread after the gap), 113
(`tnext` of the thread moved), 115 (`tprev` of the thread moved).

* 113, `tnext[t] := 0`, and 115, `tprev[t] := tl`: the thread moved is
  on no list (`movNot`), so no chain or mirror reads its links; it is
  a sleeping CPU's (`movSpin`), so no blocker reads them as its own;
  and no other CPU holds it, since its `on` names the mover's lock
  (`onT`), which no other CPU in a chain section has (`mov_t_other`).
  The frame is concurrency/turnstile2_w3.lean's `Inv.frameB`.
* 112, `tprev[n] := pv`: `prevStale` closes. The thread after the gap
  follows `pv` now (`gap`), so the mirror asks `pv` of it. It is a
  sleeper of the mover's lock, so no CPU in another chain section
  reads its links (`lev_other`). With `n` 0 the store is to the
  thread-0 word, which no clause reads.
* 110, `tail[iQ] := pv`: `tailStale` closes; the level ends at the
  gap, whose last thread is `pv` (`ListsOK.tailM`, from
  concurrency/turnstile2_w5u.lean's `tailQ`). Proved under `hn : n =
  0`: the branch at 109 comes to 110 only with `n` 0, but no clause of
  `CpuOK` says so there, and with `n` not 0 the store breaks `tail`.
  The clause owed (the grain did not add it, by its rules): `n110 :
  c.pc = 110 → c.l "n" = 0` in `CpuOK`, made by `step_109_t` from its
  condition, as T.5b's `n67` is by `step_66_t`.
  concurrency/turnstile2_sim.py's 40 runs keep it in every state at 110
  (5172 of them; a wrapper, not yet in `check_inv`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Whose words the move's stores are -/

section who

variable {W : Nat → List Nat}

/-- The thread a CPU holds where its clauses read that thread's words
is not 0. -/
theorem t_ne_zero (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (c : Fin n)
    (hpc : (60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) :
    (s.cpu c).l "t" ≠ 0 := by
  rcases hpc with hpc | hpc
  · by_cases h63 : (s.cpu c).pc ≤ 63
    · exact ((hC c).found ⟨hpc.1, h63⟩).1
    · have hpp : popping (s.cpu c) := by have := (hC c).dead; unfold popping; omega
      have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by
        have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
        simp [poppedT, this]
      obtain ⟨c', e, -⟩ := hL.popSpin c hpp
      rw [hpt] at e; omega
  · exact ((hC c).onT hpc).2

/-- A sleeper on a level of CPU `k`'s turnstile is no thread another
CPU's clauses read as its own or as the one it holds. -/
theorem lev_other (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hk : inCrit (s.cpu k)) (hkt : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts")
    (hk0 : (s.cpu k).l "ts" ≠ 0) (hck : c ≠ k) {j τ : Nat} (hj : j < NPRIO)
    (hm : τ ∈ W ((s.cpu k).l "ts" * NPRIO + j)) :
    (((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) →
      (s.cpu c).l "t" ≠ τ) ∧
    ((18 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) → c.val + 1 ≠ τ) := by
  have hmem : member s W ((s.cpu k).l "l") τ := ⟨_, hj, by rw [hkt]; exact hm⟩
  have hl0 : s.g "lts" ((s.cpu k).l "l") ≠ 0 := by rw [hkt]; exact hk0
  refine ⟨fun hpc e => ?_, fun hpc e => ?_⟩
  · subst e
    rcases hpc with hpc | hpc
    · by_cases h63 : (s.cpu c).pc ≤ 63
      · obtain ⟨ht0, hqc, hhdc⟩ := (hC c).found ⟨hpc.1, h63⟩
        have hm' := (hL.chain (iQ (s.cpu c))); rw [hhdc] at hm'
        have hi := hL.disj _ _ _ (hm'.head_mem ht0) hm
        have hu := (idx_eq hqc hj hi).1
        exact other_ts h hL hC hk hkt hk0 hck (by omega) hu
      · have hpp : popping (s.cpu c) := by have := (hC c).dead; unfold popping; omega
        have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by
          have : ¬ (81 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 89) := by omega
          simp [poppedT, this]
        exact hL.popNot c hpp _ (by rw [hpt]; exact hm)
    · have hon := ((hC c).onT hpc).1
      rw [hL.memOn _ _ hl0 hmem] at hon
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk hon.symm)
  · obtain ⟨c0, e0, hl, ha, -⟩ := hL.mem _ _ hl0 hmem
    have : c0 = c := Fin.ext (by omega)
    subst this
    rcases ha with ha | ha
    · exact hck (h.sameLock hC c0 k (inCrit_of_appended ha) hk hl)
    · unfold sleeping at ha; omega

/-- The thread a mover holds off the lists is no thread another CPU's
clauses read as its own or as the one it holds. -/
theorem mov_t_other (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    {k c : Fin n} (hm : moving (s.cpu k)) (hck : c ≠ k) :
    (((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨ (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) →
      (s.cpu c).l "t" ≠ (s.cpu k).l "t") ∧
    ((18 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 40) → c.val + 1 ≠ (s.cpu k).l "t") := by
  have hk : inCrit (s.cpu k) := inCrit_of_moving hm
  have honk := ((hC k).onT (by unfold moving at hm; omega)).1
  refine ⟨fun hpc e => ?_, fun hpc e => ?_⟩
  · rcases hpc with hpc | hpc
    · by_cases h63 : (s.cpu c).pc ≤ 63
      · obtain ⟨ht0, -, hhdc⟩ := (hC c).found ⟨hpc.1, h63⟩
        have hm' := (hL.chain (iQ (s.cpu c))); rw [hhdc] at hm'
        exact hL.movNot k hm _ (e ▸ hm'.head_mem ht0)
      · have hon := (hC c).onPop (by have := (hC c).dead; omega)
        rw [e, honk] at hon
        exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk hon.symm)
    · have hon := ((hC c).onT hpc).1
      rw [e, honk] at hon
      exact hck (h.sameLock hC c k (by unfold inCrit; omega) hk hon.symm)
  · obtain ⟨-, c0, e0, hsl⟩ := hL.movSpin k hm
    have : c0 = c := Fin.ext (by omega)
    subst this
    unfold sleeping at hsl; omega

/-- A thread on no list is no list's: its links are read by no chain or
mirror. -/
theorem mov_not_listed (hL : ListsOK s W) {k : Fin n} (hm : moving (s.cpu k)) (i : Nat) :
    (s.cpu k).l "t" ∉ W i := hL.movNot k hm i

/-- The split of a duplicate-free list at one of its nodes is unique. -/
theorem split_unique {A B A' B' : List Nat} {x : Nat} (hnd : (A ++ x :: B).Nodup)
    (e : A ++ x :: B = A' ++ x :: B') : A = A' := by
  induction A generalizing A' with
  | nil =>
    rcases A' with _ | ⟨y, A''⟩
    · rfl
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exfalso
      exact (List.nodup_cons.1 hnd).1 (by rw [e]; simp)
  | cons a A ih =>
    rcases A' with _ | ⟨y, A''⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exfalso
      exact (List.nodup_cons.1 hnd).1 (by simp)
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [ih (List.nodup_cons.1 hnd).2 e]

end who

/-! ## The links of the thread moved (pcs 113 and 115) -/

set_option maxHeartbeats 4000000 in
/-- The store of the moved thread's link: no list holds it, so no chain
reads it. -/
theorem step_113 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hmv : moving (s.cpu k) := by unfold moving; omega
  have hnl := mov_not_listed hL hmv
  have ht0 := ((hC k).onT (by omega)).2
  have hoth := fun c hck => mov_t_other h hL hC (c := c) hmv hck
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "tnext" ((s.cpu k).l "t") 0) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hnl hg hoth
    b_own hp
  · exact ⟨hL.chainB hg (fun a i ha => by
        have : a ≠ (s.cpu k).l "t" := fun e => hnl i (e ▸ ha)
        simp [Store.set_def, this]),
      hL.mirrorB (fun _ _ _ => by simp [Store.set_def]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def, Ne.symm ht0])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def, Ne.symm ht0])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
  · intro c hck
    exact (hC c).sameB2 hg (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, h.ids c, (hoth c hck).2 (by omega)])
      (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, (hoth c hck).1 hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

set_option maxHeartbeats 4000000 in
/-- The store of the moved thread's back link: no list holds it, so no
mirror reads it. -/
theorem step_115 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hmv : moving (s.cpu k) := by unfold moving; omega
  have hnl := mov_not_listed hL hmv
  have hoth := fun c hck => mov_t_other h hL hC (c := c) hmv hck
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "tprev" ((s.cpu k).l "t") ((s.cpu k).l "tl")) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hnl hg hoth
    b_own hp
  · exact ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]),
      hL.mirrorB (fun b i hb => by
        have : b ≠ (s.cpu k).l "t" := fun e => hnl i (e ▸ hb)
        simp [Store.set_def, this]) (by b_keep hp [prevStale]),
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
  · intro c hck
    exact (hC c).sameB2 hg (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, h.ids c, (hoth c hck).2 (by omega)])
      (fun hh => by simp [Store.set_def, (hoth c hck).1 hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-! ## The back link after the gap (pc 112) -/

set_option maxHeartbeats 4000000 in
/-- The store of `tprev` of the thread after the gap: it follows `pv`
now, and `prevStale` closes. No other CPU reads its back link: one in
another chain section holds another lock's thread, and the thread's
CPU is asleep. -/
theorem step_112 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) := by
  have hid := h.ids k
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  obtain ⟨A, B, eW, hpvA, hnB⟩ := (hC k).gap (by omega)
  -- the thread after the gap is on the level, `pv` before it
  have hnm : (s.cpu k).l "n" ≠ 0 → ∃ B', B = (s.cpu k).l "n" :: B' := fun hn0 => by
    rcases B with _ | ⟨x, B'⟩
    · simp at hnB; exact absurd hnB hn0
    · simp at hnB; exact ⟨B', by rw [hnB]⟩
  have hnW : (s.cpu k).l "n" ≠ 0 → (s.cpu k).l "n" ∈ W (iQ (s.cpu k)) := fun hn0 => by
    obtain ⟨B', e⟩ := hnm hn0; rw [eW, e]; simp
  have hlev := fun c (hck : c ≠ k) (hn0 : (s.cpu k).l "n" ≠ 0) =>
    lev_other h hL hC (c := c) hk hts hts0 hck hq (hnW hn0)
  have hother : ∀ c, c ≠ k → ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 70) ∨
      (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122)) → (s.cpu c).l "t" ≠ (s.cpu k).l "n" := by
    intro c hck hpc
    by_cases hn0 : (s.cpu k).l "n" = 0
    · rw [hn0]; exact t_ne_zero hL hC c hpc
    · exact (hlev c hck hn0).1 hpc
  have hself : ∀ c : Fin n, c ≠ k → (29 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 32) →
      c.val + 1 ≠ (s.cpu k).l "n" := by
    intro c hck hpc
    by_cases hn0 : (s.cpu k).l "n" = 0
    · rw [hn0]; omega
    · exact (hlev c hck hn0).2 (by omega)
  step_simp hp prog_eq
  have hg : GSameB s.g (s.g.set "tprev" ((s.cpu k).l "n") ((s.cpu k).l "pv")) := by
    constructor <;> intro _ <;> simp [Store.set_def]
  refine Inv.frameB h hL hC k _ _ _ hg ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_roles hp
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg hother hself hlev hnW hnm
    b_own hp
  · refine ⟨hL.chainB hg (fun _ _ _ => by simp [Store.set_def]), ?_,
      hL.memPriB hg (fun _ _ _ _ => by simp [Store.set_def]) (by b_keep hp [priStale]),
      hL.memOnB hg (fun _ _ _ _ => by simp [Store.set_def]),
      hL.onMemB hg (fun τ hne => absurd (by simp [Store.set_def]) hne)
        (fun _ => by simp [Store.set_def]) (by b_keep hp [unlinked, moving])
        (by b_keep hp [enrolling]) (by b_keep hp [priStale]),
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.1,
      (hL.cntOKB hg (fun _ => by simp [Store.set_def]) (by b_same hp [cntLow])
          (by b_same hp [cntHigh, moving])).2.2,
      hL.sobjOKB hg (fun _ => by simp [Store.set_def]) (by b_keep hp [sobjWin]),
      hL.inactiveB hg (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (by b_keep hp [sobjWin]),
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).1,
      (hL.deadB hg (by b_rolesB hp) (by simp [Store.set_def])
          (fun _ _ => by simp [Store.set_def]) (by simp [Store.set_def])).2⟩
    -- the mirror: the thread after the gap follows `pv`
    intro i l1 b l2 e hst
    by_cases hb : b = (s.cpu k).l "n"
    · subst hb
      have hb0 : (s.cpu k).l "n" ≠ 0 := (hL.chain i).mem_ne_zero (by rw [e]; simp)
      obtain ⟨B', eB⟩ := hnm hb0
      have hi := hL.disj _ _ _ (by rw [e]; simp) (hnW hb0)
      have hnd := hL.nodup (iQ (s.cpu k))
      rw [eW, eB] at hnd
      have e' : A ++ (s.cpu k).l "n" :: B' = l1 ++ (s.cpu k).l "n" :: l2 := by
        rw [← eB, ← eW, ← hi, e]
      have hA := split_unique hnd e'
      subst hA
      simp [Store.set_def, hpvA]
    · have e' : s.g.set "tprev" ((s.cpu k).l "n") ((s.cpu k).l "pv") "tprev" b = s.g "tprev" b := by
        simp [Store.set_def, hb]
      dsimp only
      rw [e']
      refine hL.mirror i l1 b l2 e (fun c hc => ?_)
      by_cases hck : c = k
      · subst hck; exact hb hc.2.1.symm
      · exact hst c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
  · intro c hck
    exact (hC c).sameB2 hg (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hh => by simp [Store.set_def, h.ids c, hself c hck hh])
      (fun hh => by simp [Store.set_def, hother c hck hh]) (fun _ => by simp [Store.set_def])
      (fun hh hm => by simp [Store.set_def]; exact (hC c).mOn hh hm)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-! ## The tail of a level whose last thread was moved (pc 110) -/

section tailM

variable {W : Nat → List Nat}

set_option hygiene false in
/-- A role the mover plays the same at 110 and 111 is the same of every
CPU. -/
macro "m_role " fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (intro c x
             by_cases hck : c = k
             · rw [hck]; simp only [$fs,*, hk2, hk1, hp]
               constructor <;> intro hh <;> omega
             · rw [hcpu c hck]))

set_option maxHeartbeats 4000000 in
/-- `ListsOK` after the tail store of a level whose last thread was
moved: its tail is the thread before the gap, and `tailStale` closes. -/
theorem ListsOK.tailM (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hp : (s.cpu k).pc = 110) (hn : (s.cpu k).l "n" = 0) (s' : Sys n)
    (hg : ∀ w i, w ≠ "tail" → s'.g w i = s.g w i)
    (htl : ∀ i, i ≠ iQ (s.cpu k) → s'.g "tail" i = s.g "tail" i)
    (htlI : s'.g "tail" (iQ (s.cpu k)) = (s.cpu k).l "pv")
    (hcpu : ∀ c, c ≠ k → s'.cpu c = s.cpu c)
    (hk1 : (s'.cpu k).pc = 111) (hk2 : (s'.cpu k).l = (s.cpu k).l) : ListsOK s' W := by
  have eh : ∀ i, s'.g "head" i = s.g "head" i := fun i => hg _ i (by decide)
  have en : ∀ i, s'.g "tnext" i = s.g "tnext" i := fun i => hg _ i (by decide)
  have ep : ∀ i, s'.g "tprev" i = s.g "tprev" i := fun i => hg _ i (by decide)
  have eq : ∀ i, s'.g "tpri" i = s.g "tpri" i := fun i => hg _ i (by decide)
  have eo : ∀ i, s'.g "on" i = s.g "on" i := fun i => hg _ i (by decide)
  have el : ∀ i, s'.g "lts" i = s.g "lts" i := fun i => hg _ i (by decide)
  have ec : ∀ i, s'.g "cnt" i = s.g "cnt" i := fun i => hg _ i (by decide)
  have eso : ∀ i, s'.g "sobj" i = s.g "sobj" i := fun i => hg _ i (by decide)
  have es : ∀ i, s'.g "ts" i = s.g "ts" i := fun i => hg _ i (by decide)
  have est : ∀ i, s'.g "state" i = s.g "state" i := fun i => hg _ i (by decide)
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  obtain ⟨A, B, eW, hpvA, hnB⟩ := (hC k).gap (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  -- the level ends at the gap: its last is `pv`
  have hlast : (W (iQ (s.cpu k))).getLast?.getD 0 = (s.cpu k).l "pv" := by
    have hB : B = [] := by
      rcases B with _ | ⟨x, B'⟩
      · rfl
      · exfalso
        simp at hnB
        have hx : x ∈ W (iQ (s.cpu k)) := by rw [eW]; simp
        exact (hL.chain _).mem_ne_zero hx (by rw [← hnB, hn])
    rw [eW, hB, List.append_nil, hpvA]
  -- the roles: all but `tailStale` the same
  have rTail : ∀ c i, i ≠ iQ (s.cpu k) → tailStale (s.cpu c) i → tailStale (s'.cpu c) i := by
    intro c i hi hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold tailStale at hc
      rcases hc with ⟨-, hc⟩ | ⟨e, -, -⟩
      · omega
      · exact absurd e.symm hi
    · rw [hcpu c hck]; exact hc
  have rPrev : ∀ c b, prevStale (s'.cpu c) b ↔ prevStale (s.cpu c) b := by m_role prevStale
  have rPri : ∀ c τ, priStale (s'.cpu c) τ ↔ priStale (s.cpu c) τ := by m_role priStale
  have rEnr : ∀ c τ, enrolling (s'.cpu c) τ ↔ enrolling (s.cpu c) τ := by m_role enrolling
  have rUnl : ∀ c τ, unlinked (s'.cpu c) τ ↔ unlinked (s.cpu c) τ := by m_role unlinked, moving
  have rLow : ∀ c l, cntLow (s'.cpu c) l ↔ cntLow (s.cpu c) l := by m_role cntLow
  have rHigh : ∀ c l, cntHigh (s'.cpu c) l ↔ cntHigh (s.cpu c) l := by m_role cntHigh, moving
  have rEmpty : ∀ c l, emptyWin (s'.cpu c) l ↔ emptyWin (s.cpu c) l := by m_role emptyWin, moving
  have rSwap : ∀ c l, swapWin (s'.cpu c) l ↔ swapWin (s.cpu c) l := by m_role swapWin
  have rSobj : ∀ c u, sobjWin (s'.cpu c) u ↔ sobjWin (s.cpu c) u := by m_role sobjWin
  have rTransit : ∀ c l τ, transit (s'.cpu c) l τ ↔ transit (s.cpu c) l τ := by
    intro c l τ
    by_cases hck : c = k
    · rw [hck]; simp only [transit, moving, poppedT, hk2, hk1, hp]
      constructor <;> intro hh <;> simp_all
    · rw [hcpu c hck]
  have rPopI : ∀ c, popping (s'.cpu c) ↔ popping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [popping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rPopT : ∀ c, popping (s.cpu c) → poppedT (s'.cpu c) = poppedT (s.cpu c) := by
    intro c _
    by_cases hck : c = k
    · rw [hck]; simp [poppedT, hk1, hk2, hp]
    · rw [hcpu c hck]
  have rMovI : ∀ c, moving (s'.cpu c) ↔ moving (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [moving, hk1, hp]; omega
    · rw [hcpu c hck]
  have rMovT : ∀ c, moving (s.cpu c) → (s'.cpu c).l "t" = (s.cpu c).l "t" := by
    intro c hm
    by_cases hck : c = k
    · rw [hck, hk2]
    · rw [hcpu c hck]
  have rSl : ∀ c, sleeping (s'.cpu c) ↔ sleeping (s.cpu c) := by
    intro c
    by_cases hck : c = k
    · rw [hck]; simp only [sleeping, hk1, hp]; omega
    · rw [hcpu c hck]
  have rAS : ∀ c, appended (s.cpu c) ∨ sleeping (s.cpu c) → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck] at hc; unfold appended sleeping at hc; omega
    · exact hcpu c hck
  have r88' : ∀ c, (s.cpu c).pc = 88 → s'.cpu c = s.cpu c := by
    intro c hc
    by_cases hck : c = k
    · rw [hck, hp] at hc; omega
    · exact hcpu c hck
  have rLive : ∀ τ, live s' τ ↔ live s τ := by
    intro τ
    constructor
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; omega
      · rw [hcpu c hck] at hc; exact hc
    · rintro ⟨c, e, hc⟩
      refine ⟨c, e, ?_⟩
      by_cases hck : c = k
      · rw [hck]; rw [hck] at hc; omega
      · rw [hcpu c hck]; exact hc
  have hmem : ∀ l τ, member s' W l τ ↔ member s W l τ := fun l τ => by unfold member; rw [el]
  have hcar : ∀ l τ, carrier s' W l τ ↔ carrier s W l τ := by
    intro l τ
    unfold carrier
    rw [hmem, es, el]
    constructor
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).1 hc⟩), e⟩
    · rintro ⟨h1, e⟩
      exact ⟨h1.imp id (fun ⟨c, hc⟩ => ⟨c, (rTransit c l τ).2 hc⟩), e⟩
  exact {
    chain := fun i => by
      rw [eh]; exact (hL.chain i).congr_on (fun a _ b => by simp only [Nxt, en])
    nodup := hL.nodup
    disj := hL.disj
    tail := fun i hst => by
      by_cases e : i = iQ (s.cpu k)
      · rw [e, htlI, hlast]
      · rw [htl i e]; exact hL.tail i (fun c hc => hst c (rTail c i e hc))
    mirror := fun i l1 b l2 e hst => by
      rw [ep]; exact hL.mirror i l1 b l2 e (fun c hc => hst c ((rPrev c b).2 hc))
    memPri := fun l p τ hp' hl hm hst => by
      rw [el] at hl hm; rw [eq]
      exact hL.memPri l p τ hp' hl hm (fun c hc => hst c ((rPri c τ).2 hc))
    memOn := fun l τ hl hm => by
      rw [el] at hl; rw [eo]; exact hL.memOn l τ hl ((hmem l τ).1 hm)
    onMem := fun τ hon hu he => by
      rw [eo] at hon ⊢
      obtain ⟨h1, h2, h3⟩ := hL.onMem τ hon (fun c hc => hu c ((rUnl c τ).2 hc))
        (fun c hc => he c ((rEnr c τ).2 hc))
      rw [el, eq, hmem]
      exact ⟨h1, h2, fun hh => h3 (fun c hc => hh c ((rPri c τ).2 hc))⟩
    mem := fun l τ hl hm => by
      rw [el] at hl
      obtain ⟨c, ec', hll, ha, hb⟩ := hL.mem l τ hl ((hmem l τ).1 hm)
      have q := rAS c ha
      refine ⟨c, ec', by rw [q]; exact hll, by rw [q]; exact ha, ?_⟩
      rw [q, est]; exact hb
    spinMem := fun c hs hb => by
      rw [est] at hb
      rcases hL.spinMem c ((rSl c).1 hs) hb with h1 | ⟨c', hp', e⟩ | ⟨c', hm, e⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c', (rPopI c').2 hp', by rw [rPopT c' hp']; exact e⟩)
      · exact Or.inr (Or.inr ⟨c', (rMovI c').2 hm, by rw [rMovT c' hm]; exact e⟩)
    popSpin := fun c hpp => by
      have hpp' := (rPopI c).1 hpp
      obtain ⟨c', e, hs⟩ := hL.popSpin c hpp'
      exact ⟨c', by rw [rPopT c hpp']; exact e, (rSl c').2 hs⟩
    popNot := fun c hpp i => by
      have hpp' := (rPopI c).1 hpp
      rw [rPopT c hpp']; exact hL.popNot c hpp' i
    popU := fun c c' h1 h2 e => by
      have h1' := (rPopI c).1 h1
      have h2' := (rPopI c').1 h2
      rw [rPopT c h1', rPopT c' h2'] at e
      exact hL.popU c c' h1' h2' e
    movNot := fun c hm i => by
      have hm' := (rMovI c).1 hm
      rw [rMovT c hm']; exact hL.movNot c hm' i
    movSpin := fun c hm => by
      have hm' := (rMovI c).1 hm
      obtain ⟨hb, c', e, hs⟩ := hL.movSpin c hm'
      rw [rMovT c hm', est]
      exact ⟨hb, c', e, (rSl c').2 hs⟩
    cntOK := fun l hl hlo hhi => by
      rw [el] at hl ⊢; rw [ec]
      exact hL.cntOK l hl (fun c hc => hlo c ((rLow c l).2 hc)) (fun c hc => hhi c ((rHigh c l).2 hc))
    cntLowOK := fun c l hc => by
      rw [el, ec]; exact hL.cntLowOK c l ((rLow c l).1 hc)
    cntHighOK := fun c l hc => by
      rw [el, ec]; exact hL.cntHighOK c l ((rHigh c l).1 hc)
    actNE := fun l hl hw => by
      rw [el] at hl ⊢
      exact hL.actNE l hl (fun c hc => hw c ((rEmpty c l).2 hc))
    carry := fun l hl hsw => by
      rw [el] at hl
      obtain ⟨τ, h1, h2⟩ := hL.carry l hl (fun c hc => hsw c ((rSwap c l).2 hc))
      exact ⟨τ, (hcar l τ).2 h1, fun τ' h' => h2 τ' ((hcar l τ').1 h')⟩
    carry0 := fun c l hl hc τ hcar' => by
      rw [el] at hl
      exact hL.carry0 c l hl ((rSwap c l).1 hc) τ ((hcar l τ).1 hcar')
    sobjOK := fun l hl hw => by
      rw [el] at hl hw ⊢; rw [eso]
      exact hL.sobjOK l hl (fun c hc => hw c ((rSobj c _).2 hc))
    inactive := fun u hu hw => by
      have hu' : ∀ l, s.g "lts" l ≠ u := fun l => by rw [← el]; exact hu l
      have hne : u ≠ (s.cpu k).l "ts" := fun e => hu' _ (hts.trans e.symm)
      have hi := hL.inactive u hu' (fun c hc => hw c ((rSobj c u).2 hc))
      refine ⟨fun p hp' => ?_, by rw [ec]; exact hi.2.1, by rw [eso]; exact hi.2.2⟩
      have hne' : u * NPRIO + p ≠ iQ (s.cpu k) := fun e => hne (idx_eq hp' hq (e.trans hI)).1
      rw [htl _ hne']; exact hi.1 p hp'
    ownInj := fun τ τ' h1 h2 hne hsw => by
      rw [es, es]
      exact hL.ownInj τ τ' ((rLive τ).1 h1) ((rLive τ').1 h2) hne (fun c hc => hsw c (by
        rw [r88' c hc.1]; exact hc))
    ownLiveT := fun τ hl => by
      rw [es]; exact (rLive _).2 (hL.ownLiveT τ ((rLive τ).1 hl))
    ltsLive := fun l hl => by
      rw [el] at hl ⊢; exact (rLive _).2 (hL.ltsLive l hl)
    ltsInj := fun l1 l2 hl e12 => by
      rw [el, el] at e12; rw [el] at hl; exact hL.ltsInj l1 l2 hl e12
    dead := by rw [en, es, eo]; exact hL.dead
    ownDead := fun τ hl => by
      rw [es, eo]; exact hL.ownDead τ (fun hh => hl ((rLive τ).2 hh))
    ltsDead := fun l hl => by rw [el]; exact hL.ltsDead l hl
    zero := hL.zero }

end tailM

set_option maxHeartbeats 4000000 in
/-- The tail store of a level whose last thread was moved, under `hn`:
the branch at 109 found `n` 0, which `CpuOK` does not record at 110
(the clause owed is `n110`, this file's header). No other CPU reads
the index: one that reads a tail is in a chain section for another
lock, at another turnstile. -/
theorem step_110 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 110)
    (hn : (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hq := (hC k).qLt (by omega)
  have hI : iQ (s.cpu k) = (s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q" := rfl
  have hg : ∀ w i, w ≠ "tail" →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") w i = s.g w i :=
    fun w i hw => by simp [Store.set_def, hw]
  have htl : ∀ i, i ≠ iQ (s.cpu k) →
      s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") "tail" i =
        s.g "tail" i := fun i hi => by
    have : ¬ (i = (s.cpu k).l "ts" * 4 + (s.cpu k).l "q") := hi
    simp [Store.set_def, this]
  have htlI : s.g.set "tail" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "pv") "tail"
      (iQ (s.cpu k)) = (s.cpu k).l "pv" := by simp [Store.set_def, iQ, NPRIO]
  step_simp hp prog_eq
  refine Inv.frameL h k _ _ _ ?_ ?_ rfl ?_ ?_
    (ListsOK.tailM h hL hC k hp hn _ hg htl htlI
      (fun c hck => by simp only [upd_ne _ _ _ _ hck]) (by simp) (by simp)) ?_ ?_
  · intro _; simp [Store.set_def]
  · intro _; simp [Store.set_def]
  · b_lock hp
  · simp [holding, hp, upd_apply]
  · clear hg htl htlI
    b_own hp
  · intro c hck
    refine (hC c).sameTail hg (fun hh => htl _ (fun e => ?_))
    have hu := other_ts h hL hC hk hts hT0 hck (by omega)
    have hpc := (hC c).pRange (by omega)
    exact hu (idx_eq hpc hq (e.trans hI)).1

/-! No `sorry` beneath the steps. -/

/-- info: 'Concurrency.Turnstile2.step_110' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_110

/-- info: 'Concurrency.Turnstile2.step_112' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_112

/-- info: 'Concurrency.Turnstile2.step_113' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_113

/-- info: 'Concurrency.Turnstile2.step_115' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_115

end Concurrency.Turnstile2
