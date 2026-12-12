-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_lent

/-!
# scheduler/runqueue3_lent_step.lean

The layer of scheduler/runqueue3_lent.lean across every step of
scheduler/runqueue3.lean's program, one theorem a pc (`lent_pcN`,
printed by scheduler/runqueue3_mkstep.py with the cases that are not
one of the four shapes written by hand there), their case split
(`lent_step`), and the theorems of the reachable states.

The four shapes: a step of a CPU in no role of the layer (`LL.skip`);
of a lender between its add and the section (`LL.owe`); inside the
section, keeping what the scan has read (`LL.carry`); and a write of
a word the layer reads, each by hand: a count (67, 69), a base (13),
`qof` (43, 160) and `qlv` (136, 184).
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-- Memory as it was, or with a word written that the layer does not
read. -/
macro "ll_same" : tactic =>
  `(tactic| first
      | exact fun τ => ⟨SameL.refl _ _, rfl⟩
      | exact fun τ => ⟨⟨by simp [Store.set_def], by simp [Store.set_def],
          fun _ _ => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def]⟩)

macro "lent_skip" k:ident hi:ident hi':ident hL:ident hp:ident : tactic =>
  `(tactic| exact LL.skip $k _ _ $hi $hi' $hL (by ll_same) (by simp [phase, $hp:ident])
      (by simp [phase]) (by simp [Owing, $hp:ident]))

/-- `LL.owe`, the lender's role by evaluation at the pc. -/
macro "lent_owe" k:ident hi:ident hi':ident hL:ident hp:ident : tactic =>
  `(tactic| (
      refine LL.owe $k _ _ $hi $hi' $hL (by ll_same) (by first | rfl | simp [upd_apply])
        (by simp [phase, $hp:ident]) (by simp [phase]) ?_
      intro hO
      left
      simp [Owing, $hp:ident, upd_apply] at hO ⊢
      first | exact hO | omega | (simp_all; done)))

/-- `LL.carry`, what the scan has read by evaluation at the pc. -/
macro "lent_carry" k:ident hi:ident hi':ident hL:ident hp:ident : tactic =>
  `(tactic| (
      refine LL.carry $k _ _ $hi $hi' $hL (by ll_same) (by first | rfl | simp [upd_apply])
        (by simp [phase, $hp:ident]) (by simp [phase]) ?_
      intro hS
      simp [Sound, $hp:ident, upd_apply] at hS ⊢
      first | exact hS | omega | (simp_all; done)))

/-- `lent_carry` leaving `Sound` at the new pc, evaluated. -/
macro "lent_carry1" k:ident hi:ident hi':ident hL:ident hp:ident : tactic =>
  `(tactic| (
      refine LL.carry $k _ _ $hi $hi' $hL (by ll_same) (by first | rfl | simp [upd_apply])
        (by simp [phase, $hp:ident]) (by simp [phase]) ?_
      intro hS
      simp [Sound, $hp:ident, upd_apply] at hS ⊢))

theorem lent_pc0 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 0) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc1 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 1) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "op" (if v < 3 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc2 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 2) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "op" = 2
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 3 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc3 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 3) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "t" (if v < 64 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc4 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 4) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 5, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc5 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 5) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "mode" (2) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc6 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 6) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc7 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 7) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "op" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 8 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 18 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc8 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 8) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 9, l := upd (s.cpu k).l "t" (if v < 64 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc9 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 9) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc11 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 11) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "old" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 12 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc12 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 12) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 13, l := upd (s.cpu k).l "bp" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc13 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 13) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "prio" ((s.cpu k).l "t") ((s.cpu k).l "bp"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 14 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  have hown : own (s.cpu k) ((s.cpu k).l "t") := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hp))⟩
  have h0 := hi.own_qof0 hQ hown (by omega) (by omega)
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl rfl
    (fun τ hne => ⟨⟨by simp [Store.set_def], by simp [Store.set_def, hne],
      fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def]⟩) ?_
  exact fun hN => absurd hN (no_need_of_qof0 hi' (by
    simp [Store.set_def]; exact h0))

theorem lent_pc14 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 14) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "mode" (1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc15 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 15) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc16 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 16) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 17, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc17 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 17) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc18 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 18) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "q" (if v < 16 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc19 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 19) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 20 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc20 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 20) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 21, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc21 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 21) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 22, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc22 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 22) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 26 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 23 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc23 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 23) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 24 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc24 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 24) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 25, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc25 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 25) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc26 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 26) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 27, l := upd (s.cpu k).l "p" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc27 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 27) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 28, l := upd (s.cpu k).l "t" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc28 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 28) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "p" < 4 ∧ (s.cpu k).l "p" < (s.cpu k).l "lw" + 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 29 } } := by
      step_simp hp <;> simp [hc.1, hc.2]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by
      have hc' : ¬ ((s.cpu k).l "p" < 4) ∨ ¬ ((s.cpu k).l "p" < (s.cpu k).l "lw" + 1) := by
        by_cases h4 : (s.cpu k).l "p" < 4
        · exact Or.inr (fun h' => hc ⟨h4, h'⟩)
        · exact Or.inl h4
      rcases hc' with h' | h' <;>
        simp [step, prog_eq, hp, execInstr, Expr.eval, Cond.eval, Ref.at, h']
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc29 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 29) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 30, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc30 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 30) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 31, l := upd (s.cpu k).l "t" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc31 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 31) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 35 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 32 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc32 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 32) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 33, l := upd (s.cpu k).l "lvl" ((s.cpu k).l "p") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc33 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 33) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 34, l := upd (s.cpu k).l "p" (4) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc34 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 34) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 36 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc35 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 35) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 36, l := upd (s.cpu k).l "p" ((s.cpu k).l "p" + 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc36 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 36) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 28 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc37 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 37) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 38 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc38 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 38) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 39, l := upd (s.cpu k).l "nx" (s.g "qnext" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc39 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 39) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 40 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc40 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 40) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "nx" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 41 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc41 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 41) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 42 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc42 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 42) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc43 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 43) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 44 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl rfl
    (fun τ hne => ⟨⟨by simp [Store.set_def, hne], by simp [Store.set_def],
      fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def]⟩) ?_
  exact fun hN => absurd hN (no_need_of_qof0 hi' (by
    simp [Store.set_def]))

theorem lent_pc44 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 44) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc45 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 45) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 46 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc47 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 47) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc48 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 48) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 49, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc49 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 49) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 50 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc50 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 50) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 62 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 51 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc51 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 51) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 52 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc52 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 52) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 53, l := upd (s.cpu k).l "b" (if v < 3 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc53 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 53) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "b" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 54 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 56 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc54 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 54) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 55, l := upd (s.cpu k).l "mode" (1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc55 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 55) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc56 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 56) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "b" = 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 57 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 60 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc57 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 57) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "state" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 58 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc58 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 58) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 59, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc59 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 59) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc60 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 60) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61, l := upd (s.cpu k).l "mode" (3) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc61 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 61) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc62 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 62) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc63 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 63) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : 1 < (s.cpu k).l "mode"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 64 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 151 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc64 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 64) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 65, l := upd (s.cpu k).l "w" (if v < 2 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc65 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 65) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 66, l := upd (s.cpu k).l "pl" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc66 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 66) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "w" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 67 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 69 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc67 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 67) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 68, l := upd (s.cpu k).l "_" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  have hpl := hK.plB (by omega)
  have hne' : ∀ τ, τ ≠ (s.cpu k).l "t" → ∀ q, q < NPRIO →
      τ * NPRIO + q ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "pl" :=
    fun τ hne q hq e => hne (idx_inj hq hpl e).1
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl (by simp)
    (fun τ hne => ⟨⟨by simp [Store.set_def], by simp [Store.set_def],
      fun q hq => by
        have hne' := hne' τ hne q hq
        exact ⟨by simp [Store.set_def], by simp [Store.set_def, hne']⟩⟩, by simp [Store.set_def]⟩) ?_
  by_cases hm2 : (s.cpu k).l "mode" = 2
  · exact fun _ => ⟨k, by
      simp only [upd_same]
      exact ⟨by simp, Or.inl (Or.inl ⟨by simp, by simp [hm2]⟩)⟩⟩
  · have hm := hK.m64 (by omega)
    have hm3 := hK.mode3 (by omega)
    have hown : own (s.cpu k) ((s.cpu k).l "t") :=
      Or.inr (Or.inr (Or.inl ⟨rfl, by have := hK.t5 (by omega); omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩))
    have h0 := hi.own_qof0 hQ hown (by omega) (by omega)
    exact fun hN => absurd hN (no_need_of_qof0 hi' (by
      simp [Store.set_def]; exact h0))

theorem lent_pc68 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 68) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 70 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc69 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 69) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 70, l := upd (s.cpu k).l "_" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "pl")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  have hpl := hK.plB (by omega)
  have hne' : ∀ τ, τ ≠ (s.cpu k).l "t" → ∀ q, q < NPRIO →
      τ * NPRIO + q ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "pl" :=
    fun τ hne q hq e => hne (idx_inj hq hpl e).1
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl (by simp)
    (fun τ hne => ⟨⟨by simp [Store.set_def], by simp [Store.set_def],
      fun q hq => by
        have hne' := hne' τ hne q hq
        exact ⟨by simp [Store.set_def, hne'], by simp [Store.set_def]⟩⟩, by simp [Store.set_def]⟩) ?_
  by_cases hm2 : (s.cpu k).l "mode" = 2
  · exact fun _ => ⟨k, by
      simp only [upd_same]
      exact ⟨by simp, Or.inl (Or.inl ⟨by simp, by simp [hm2]⟩)⟩⟩
  · have hm := hK.m64 (by omega)
    have hm3 := hK.mode3 (by omega)
    have hown : own (s.cpu k) ((s.cpu k).l "t") :=
      Or.inr (Or.inr (Or.inl ⟨rfl, by have := hK.t5 (by omega); omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩))
    have h0 := hi.own_qof0 hQ hown (by omega) (by omega)
    exact fun hN => absurd hN (no_need_of_qof0 hi' (by
      simp [Store.set_def]; exact h0))

theorem lent_pc70 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 70) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 71, l := upd (s.cpu k).l "self" ((s.cpu k).l "mode" - 2) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc71 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 71) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "self" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 74 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    refine LL.owe k _ _ hi hi' hL (by ll_same) rfl (by simp [phase, hp]) (by simp [phase]) ?_
    intro _; left; simp [Owing]
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 72 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    obtain ⟨Q, hQ⟩ := hi.q
    have hK := hQ.cpus k
    refine LL.owe k _ _ hi hi' hL (by ll_same) rfl (by simp [phase, hp]) (by simp [phase]) ?_
    intro hO; exfalso
    have hm := (hK.selfM hp).1
    simp [Owing, hp] at hO
    omega

theorem lent_pc72 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 72) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "need_resched" ((s.cpu k).id) (1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 73 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc73 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 73) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc74 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 74) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 75, l := upd (s.cpu k).l "on" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  refine LL.owe k _ _ hi hi' hL (by ll_same) (by simp) (by simp [phase, hp])
    (by simp [phase]) ?_
  intro _
  by_cases h0 : s.g "qof" ((s.cpu k).l "t") = 0
  · exact Or.inr h0
  · left; simp [Owing, h0]

theorem lent_pc75 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 75) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "on" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 76 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_owe k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 79 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_owe k hi hi' hL hp

theorem lent_pc76 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 76) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 77, l := upd (s.cpu k).l "rq" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc77 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 77) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc79 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 79) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 80, l := upd (s.cpu k).l "q" ((s.cpu k).l "on" - 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc80 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 80) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 81 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc81 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 81) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 82, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc82 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 82) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 83, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc83 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 83) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 87 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_owe k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 84 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_owe k hi hi' hL hp

theorem lent_pc84 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 84) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 85 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc85 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 85) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 86, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc86 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 86) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 83 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc87 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 87) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 88, l := upd (s.cpu k).l "on" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_owe k hi hi' hL hp

theorem lent_pc88 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 88) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "on" = (s.cpu k).l "q" + 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 94 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    exact LL.frame k _ _ hi hi' hL (by ll_same)
      (fun τ hb => absurd (show Sound s.g _ by simp [Sound]) hb.2.2)
      (fun τ hp' => Or.inl ⟨hp'.1, Or.inr ⟨by simp [phase], by simp [Sound]⟩⟩)
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 89 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    exact LL.skip k _ _ hi hi' hL (by ll_same) (by simp [phase, hp]) (by simp [phase])
      (by simp [Owing, hp, hc])

theorem lent_pc89 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 89) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 90, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc90 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 90) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 91 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc91 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 91) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 92, l := upd (s.cpu k).l "rq" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc92 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 92) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc94 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 94) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 95, l := upd (s.cpu k).l "bs" (s.g "prio" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp

theorem lent_pc95 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 95) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 96, l := upd (s.cpu k).l "sq" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc96 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 96) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 97 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 105 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2, by have := hS.2.1; omega⟩

theorem lent_pc97 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 97) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 98, l := upd (s.cpu k).l "bk" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  exact ⟨hS.1, hS.2, rfl⟩

theorem lent_pc98 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 98) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 99, l := upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  exact ⟨hS.1, hS.2.1, hS.2.2, rfl⟩

theorem lent_pc99 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 99) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 103 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    obtain ⟨Q, hQ⟩ := hi.q
    have hK := hQ.cpus k
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2.1, hK.sqB (by omega), by unfold eqAt; rw [← hS.2.2.1, ← hS.2.2.2]; exact hc⟩
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 100 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2.1, fun he => hc (by unfold eqAt at he; rw [hS.2.2.1, hS.2.2.2]; exact he)⟩

theorem lent_pc100 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 100) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 101, l := upd (s.cpu k).l "p" ((s.cpu k).l "sq") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  lent_carry1 k hi hi' hL hp
  rename_i hS
  refine ⟨hS.1, ?_⟩
  unfold Lvl
  exact ⟨by have := hK.sqB (by omega); have := hS.1; omega, hS.2.1.2, fun _ => hS.2.2⟩

theorem lent_pc101 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 101) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 106 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc103 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 103) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 104, l := upd (s.cpu k).l "sq" ((s.cpu k).l "sq" + 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  refine ⟨hS.1, by have := hS.2.2.1; omega, fun q hq => ?_⟩
  by_cases e : q = (s.cpu k).l "sq"
  · subst e; exact hS.2.2.2
  · exact hS.2.1.2 q (by omega)

theorem lent_pc104 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 104) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 96 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc105 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 105) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 106, l := upd (s.cpu k).l "p" ((s.cpu k).l "bs") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  unfold Lvl
  exact ⟨by have := hS.1; omega, fun q hq => hS.2.1.2 q (by have := hS.2.2; omega),
    fun h => absurd h (by have := hS.1; omega)⟩

theorem lent_pc106 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 106) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 107, l := upd (s.cpu k).l "lv" (s.g "qlv" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc107 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 107) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "lv" = (s.cpu k).l "p"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 108 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    obtain ⟨Q, hQ⟩ := hi.q
    have hK := hQ.cpus k
    refine LL.frame k _ _ hi hi' hL (by ll_same) (fun τ hb => absurd hb.2.1 (by simp [phase]))
      (fun τ hp' => Or.inr (Or.inr ⟨by simp [inCrit], ?_, ?_⟩))
    · rw [← hp'.1]; exact hK.ofRq (by omega)
    · rcases hp'.2 with ho | ⟨_, hS⟩
      · exact absurd ho (by simp [Owing, hp])
      · have hl : Lvl s.g ((s.cpu k).l "t") ((s.cpu k).l "p") := hS.2.2.2.2.2.2.2 (by omega)
        have e1 := hK.lv107 (Or.inl hp)
        rw [← hp'.1, ← e1, hc]; exact hl
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 113 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp

theorem lent_pc108 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 108) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 109, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc109 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 109) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 110 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc110 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 110) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 111, l := upd (s.cpu k).l "rq" (1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc111 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 111) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc113 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 113) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 114, l := upd (s.cpu k).l "lv" (s.g "qlv" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc114 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 114) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 115, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "lv") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc115 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 115) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 116, l := upd (s.cpu k).l "pv" (s.g "qprev" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc116 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 116) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 117, l := upd (s.cpu k).l "nx" (s.g "qnext" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc117 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 117) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "pv" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 118 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 120 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp

theorem lent_pc118 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 118) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 119 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc119 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 119) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 121 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc120 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 120) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "pv") ((s.cpu k).l "nx"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 121 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc121 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 121) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "nx" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 122 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 124 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp

theorem lent_pc122 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 122) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 123 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc123 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 123) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 125 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc124 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 124) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "nx") ((s.cpu k).l "pv"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 125 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc125 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 125) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 126, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc126 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 126) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 127 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc127 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 127) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 128, l := upd (s.cpu k).l "hh" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc128 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 128) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "hh" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 129 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 132 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp

theorem lent_pc129 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 129) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 130 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc130 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 130) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 131 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc131 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 131) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 135 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc132 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 132) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 133, l := upd (s.cpu k).l "tl" (s.g "qtail" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc133 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 133) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") ((s.cpu k).l "tl"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 134 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc134 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 134) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 135 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc135 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 135) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 136 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc136 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 136) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 137 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  have hsl : SameL s.g (s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p")) ((s.cpu k).l "t") :=
    ⟨by simp [Store.set_def], by simp [Store.set_def],
     fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl rfl
    (fun τ hne => ⟨⟨by simp [Store.set_def], by simp [Store.set_def],
      fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def, hne]⟩) ?_
  intro hN
  by_cases hS : Sound s.g (s.cpu k)
  · exfalso
    have hl : Lvl s.g ((s.cpu k).l "t") ((s.cpu k).l "p") := hS.2.2.2.2.2.2.2 (by omega)
    refine no_need_of_held hi' (k := k) (τ := (s.cpu k).l "t") ?_ ?_ ?_ ?_ hN
    · simp only [upd_same]; simp [inCrit]
    · simp only [upd_same]
      show (s.g.set _ _ _) "qof" _ = _
      simp [Store.set_def]; exact hK.ofRq (by omega)
    · show Lvl (s.g.set _ _ _) _ ((s.g.set _ _ _) "qlv" _)
      have e : (s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p")) "qlv" ((s.cpu k).l "t") =
          (s.cpu k).l "p" := by simp [Store.set_def]
      rw [e]; exact (Lvl.congr hsl (hi.prio _)).2 hl
    · simp only [upd_same]; exact fun hb => absurd hb.2.1 (by simp [phase])
  · have hbad : BadC s.g (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by simp [phase, hp], hS⟩
    obtain ⟨c, hc⟩ := hL _ (Or.inr ⟨k, hbad⟩)
    have hck : c ≠ k := fun e => by subst e; exact hc.not_bad hbad
    exact ⟨c, by
      simp only [upd_ne _ _ _ _ hck]
      exact (PendC.congr (hQ.cpus c) hsl (hi.prio _)).2 hc⟩

theorem lent_pc143 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 143) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 144, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc144 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 144) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 145 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc145 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 145) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146, l := upd (s.cpu k).l "rq" (1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc137 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 137) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "lv" < (s.cpu k).l "p"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 138 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 143 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc138 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 138) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qback" ((s.cpu k).l "t") (s.g "qback" ((s.cpu k).l "t") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 139, l := upd (s.cpu k).l "nb" (s.g "qback" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc139 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 139) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : 2 < (s.cpu k).l "nb" + 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 140 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 142 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc140 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 140) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 141 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc141 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 141) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 142 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc142 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 142) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 143 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc146 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 146) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "rq" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 147 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc147 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 147) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 148 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc148 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 148) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc149 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 149) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 150, l := upd (s.cpu k).l "mode" ((s.cpu k).l "self") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc150 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 150) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 151 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc151 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 151) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "mode" = 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 152 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 189 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc152 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 152) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 153, l := upd (s.cpu k).l "q" (if v < 16 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc153 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 153) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 154 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc154 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 154) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 155, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc155 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 155) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 156, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc156 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 156) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 160 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 157 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc157 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 157) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 158 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc158 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 158) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 159, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc159 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 159) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 156 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc160 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 160) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qof" ((s.cpu k).l "t") ((s.cpu k).l "q" + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 161, l := upd (s.cpu k).l "_" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl (by simp)
    (fun τ hne => ⟨⟨by simp [Store.set_def, hne], by simp [Store.set_def],
      fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def]⟩) ?_
  exact fun _ => ⟨k, by
    simp only [upd_same]
    exact ⟨by simp, Or.inr ⟨by simp [phase], by simp [Sound]⟩⟩⟩

theorem lent_pc161 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 161) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 162, l := upd (s.cpu k).l "bs" (s.g "prio" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp

theorem lent_pc162 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 162) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 163, l := upd (s.cpu k).l "sq" (0) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc163 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 163) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 164 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 172 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2, by have := hS.2.1; omega⟩

theorem lent_pc164 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 164) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 165, l := upd (s.cpu k).l "bk" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  exact ⟨hS.1, hS.2, rfl⟩

theorem lent_pc165 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 165) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 166, l := upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  exact ⟨hS.1, hS.2.1, hS.2.2, rfl⟩

theorem lent_pc166 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 166) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 170 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    obtain ⟨Q, hQ⟩ := hi.q
    have hK := hQ.cpus k
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2.1, hK.sqB (by omega), by unfold eqAt; rw [← hS.2.2.1, ← hS.2.2.2]; exact hc⟩
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 167 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry1 k hi hi' hL hp
    rename_i hS
    exact ⟨hS.1, hS.2.1, fun he => hc (by unfold eqAt at he; rw [hS.2.2.1, hS.2.2.2]; exact he)⟩

theorem lent_pc167 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 167) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 168, l := upd (s.cpu k).l "p" ((s.cpu k).l "sq") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  lent_carry1 k hi hi' hL hp
  rename_i hS
  refine ⟨hS.1, ?_⟩
  unfold Lvl
  exact ⟨by have := hK.sqB (by omega); have := hS.1; omega, hS.2.1.2, fun _ => hS.2.2⟩

theorem lent_pc168 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 168) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 173 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc170 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 170) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 171, l := upd (s.cpu k).l "sq" ((s.cpu k).l "sq" + 1) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  refine ⟨hS.1, by have := hS.2.2.1; omega, fun q hq => ?_⟩
  by_cases e : q = (s.cpu k).l "sq"
  · subst e; exact hS.2.2.2
  · exact hS.2.1.2 q (by omega)

theorem lent_pc171 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 171) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 163 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc172 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 172) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 173, l := upd (s.cpu k).l "p" ((s.cpu k).l "bs") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry1 k hi hi' hL hp
  rename_i hS
  unfold Lvl
  exact ⟨by have := hS.1; omega, fun q hq => hS.2.1.2 q (by have := hS.2.2; omega),
    fun h => absurd h (by have := hS.1; omega)⟩

theorem lent_pc173 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 173) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 174, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc174 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 174) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 175 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc175 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 175) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 176, l := upd (s.cpu k).l "hh" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc176 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 176) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : (s.cpu k).l "hh" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 177 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 180 } } := by
      step_simp hp <;> simp [hc]
    rw [e] at hi' ⊢
    lent_carry k hi hi' hL hp

theorem lent_pc177 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 177) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") (0),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 178 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc178 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 178) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 179 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc179 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 179) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 183 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc180 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 180) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 181, l := upd (s.cpu k).l "tl" (s.g "qtail" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc181 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 181) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qprev" ((s.cpu k).l "t") ((s.cpu k).l "tl"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 182 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc182 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 182) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 183 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc183 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 183) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 184 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_carry k hi hi' hL hp

theorem lent_pc184 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 184) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p"),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 185 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  obtain ⟨Q, hQ⟩ := hi.q
  have hK := hQ.cpus k
  have hsl : SameL s.g (s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p")) ((s.cpu k).l "t") :=
    ⟨by simp [Store.set_def], by simp [Store.set_def],
     fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩
  refine LL.write k _ _ hi hi' hL ((s.cpu k).l "t") rfl rfl
    (fun τ hne => ⟨⟨by simp [Store.set_def], by simp [Store.set_def],
      fun q hq => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩⟩, by simp [Store.set_def, hne]⟩) ?_
  intro hN
  by_cases hS : Sound s.g (s.cpu k)
  · exfalso
    have hl : Lvl s.g ((s.cpu k).l "t") ((s.cpu k).l "p") := hS.2.2.2.2.2.2.2 (by omega)
    refine no_need_of_held hi' (k := k) (τ := (s.cpu k).l "t") ?_ ?_ ?_ ?_ hN
    · simp only [upd_same]; simp [inCrit]
    · simp only [upd_same]
      show (s.g.set _ _ _) "qof" _ = _
      simp [Store.set_def]; exact hK.ofEnq (by omega)
    · show Lvl (s.g.set _ _ _) _ ((s.g.set _ _ _) "qlv" _)
      have e : (s.g.set "qlv" ((s.cpu k).l "t") ((s.cpu k).l "p")) "qlv" ((s.cpu k).l "t") =
          (s.cpu k).l "p" := by simp [Store.set_def]
      rw [e]; exact (Lvl.congr hsl (hi.prio _)).2 hl
    · simp only [upd_same]; exact fun hb => absurd hb.2.1 (by simp [phase])
  · have hbad : BadC s.g (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by simp [phase, hp], hS⟩
    obtain ⟨c, hc⟩ := hL _ (Or.inr ⟨k, hbad⟩)
    have hck : c ≠ k := fun e => by subst e; exact hc.not_bad hbad
    exact ⟨c, by
      simp only [upd_ne _ _ _ _ hck]
      exact (PendC.congr (hQ.cpus c) hsl (hi.prio _)).2 hc⟩

theorem lent_pc185 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 185) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "state" ((s.cpu k).l "t") (2),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 186 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc186 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 186) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
               cpu := upd s.cpu k
                 { s.cpu k with pc := 187, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc187 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 187) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 188 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc188 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 188) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 189 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc189 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 189) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 190, l := upd (s.cpu k).l "lw" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc190 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 190) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by
    step_simp hp
  rw [e] at hi' ⊢
  lent_skip k hi hi' hL hp

theorem lent_pc10 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 10) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · have e : step prog s k v =
        { s with g := s.g.set "state" ((s.cpu k).l "t") 3,
                 cpu := upd s.cpu k { s.cpu k with pc := 11, l := upd (s.cpu k).l "old" 0 } } := by
      step_simp hp; simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 11, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by
      step_simp hp; simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc46 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)
    (hp : (s.cpu k).pc = 46) : LL (step prog s k v) := by
  have hi' := inv_step s k v hi
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 2
  · have e : step prog s k v =
        { s with g := s.g.set "state" ((s.cpu k).l "t") 1,
                 cpu := upd s.cpu k { s.cpu k with pc := 47, l := upd (s.cpu k).l "old" 2 } } := by
      step_simp hp; simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 47, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by
      step_simp hp; simp [hc]
    rw [e] at hi' ⊢
    lent_skip k hi hi' hL hp

theorem lent_pc78 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (_hL : LL s)
    (hp : (s.cpu k).pc = 78) : LL (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := hi.q; exact absurd hp (hQ.cpus k).dead.1

theorem lent_pc93 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (_hL : LL s)
    (hp : (s.cpu k).pc = 93) : LL (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := hi.q; exact absurd hp (hQ.cpus k).dead.2.1

theorem lent_pc102 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (_hL : LL s)
    (hp : (s.cpu k).pc = 102) : LL (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := hi.q; exact absurd hp (hQ.cpus k).dead.2.2.1

theorem lent_pc112 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (_hL : LL s)
    (hp : (s.cpu k).pc = 112) : LL (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := hi.q; exact absurd hp (hQ.cpus k).dead.2.2.2.1

theorem lent_pc169 (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (_hL : LL s)
    (hp : (s.cpu k).pc = 169) : LL (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := hi.q; exact absurd hp (hQ.cpus k).dead.2.2.2.2

/-! ## Every step -/

theorem lent_step (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s) :
    LL (step prog s k v) := by
  rcases (by omega :
      (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨
      (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨
      (s.cpu k).pc = 12 ∨ (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 15 ∨
      (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨
      (s.cpu k).pc = 20 ∨ (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨
      (s.cpu k).pc = 24 ∨ (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨
      (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨
      (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨
      (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 39 ∨
      (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨
      (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 47 ∨
      (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 51 ∨
      (s.cpu k).pc = 52 ∨ (s.cpu k).pc = 53 ∨ (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 55 ∨
      (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 59 ∨
      (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 61 ∨ (s.cpu k).pc = 62 ∨ (s.cpu k).pc = 63 ∨
      (s.cpu k).pc = 64 ∨ (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 67 ∨
      (s.cpu k).pc = 68 ∨ (s.cpu k).pc = 69 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨
      (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 74 ∨ (s.cpu k).pc = 75 ∨
      (s.cpu k).pc = 76 ∨ (s.cpu k).pc = 77 ∨ (s.cpu k).pc = 78 ∨ (s.cpu k).pc = 79 ∨
      (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 83 ∨
      (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 85 ∨ (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87 ∨
      (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 90 ∨ (s.cpu k).pc = 91 ∨
      (s.cpu k).pc = 92 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 95 ∨
      (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 98 ∨ (s.cpu k).pc = 99 ∨
      (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨
      (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 107 ∨
      (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 110 ∨ (s.cpu k).pc = 111 ∨
      (s.cpu k).pc = 112 ∨ (s.cpu k).pc = 113 ∨ (s.cpu k).pc = 114 ∨ (s.cpu k).pc = 115 ∨
      (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 119 ∨
      (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 121 ∨ (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 123 ∨
      (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 127 ∨
      (s.cpu k).pc = 128 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 130 ∨ (s.cpu k).pc = 131 ∨
      (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 135 ∨
      (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 137 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 139 ∨
      (s.cpu k).pc = 140 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 142 ∨ (s.cpu k).pc = 143 ∨
      (s.cpu k).pc = 144 ∨ (s.cpu k).pc = 145 ∨ (s.cpu k).pc = 146 ∨ (s.cpu k).pc = 147 ∨
      (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 149 ∨ (s.cpu k).pc = 150 ∨ (s.cpu k).pc = 151 ∨
      (s.cpu k).pc = 152 ∨ (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 154 ∨ (s.cpu k).pc = 155 ∨
      (s.cpu k).pc = 156 ∨ (s.cpu k).pc = 157 ∨ (s.cpu k).pc = 158 ∨ (s.cpu k).pc = 159 ∨
      (s.cpu k).pc = 160 ∨ (s.cpu k).pc = 161 ∨ (s.cpu k).pc = 162 ∨ (s.cpu k).pc = 163 ∨
      (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 166 ∨ (s.cpu k).pc = 167 ∨
      (s.cpu k).pc = 168 ∨ (s.cpu k).pc = 169 ∨ (s.cpu k).pc = 170 ∨ (s.cpu k).pc = 171 ∨
      (s.cpu k).pc = 172 ∨ (s.cpu k).pc = 173 ∨ (s.cpu k).pc = 174 ∨ (s.cpu k).pc = 175 ∨
      (s.cpu k).pc = 176 ∨ (s.cpu k).pc = 177 ∨ (s.cpu k).pc = 178 ∨ (s.cpu k).pc = 179 ∨
      (s.cpu k).pc = 180 ∨ (s.cpu k).pc = 181 ∨ (s.cpu k).pc = 182 ∨ (s.cpu k).pc = 183 ∨
      (s.cpu k).pc = 184 ∨ (s.cpu k).pc = 185 ∨ (s.cpu k).pc = 186 ∨ (s.cpu k).pc = 187 ∨
      (s.cpu k).pc = 188 ∨ (s.cpu k).pc = 189 ∨ (s.cpu k).pc = 190 ∨
      191 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · exact lent_pc0 s k v hi hL hp
  · exact lent_pc1 s k v hi hL hp
  · exact lent_pc2 s k v hi hL hp
  · exact lent_pc3 s k v hi hL hp
  · exact lent_pc4 s k v hi hL hp
  · exact lent_pc5 s k v hi hL hp
  · exact lent_pc6 s k v hi hL hp
  · exact lent_pc7 s k v hi hL hp
  · exact lent_pc8 s k v hi hL hp
  · exact lent_pc9 s k v hi hL hp
  · exact lent_pc10 s k v hi hL hp
  · exact lent_pc11 s k v hi hL hp
  · exact lent_pc12 s k v hi hL hp
  · exact lent_pc13 s k v hi hL hp
  · exact lent_pc14 s k v hi hL hp
  · exact lent_pc15 s k v hi hL hp
  · exact lent_pc16 s k v hi hL hp
  · exact lent_pc17 s k v hi hL hp
  · exact lent_pc18 s k v hi hL hp
  · exact lent_pc19 s k v hi hL hp
  · exact lent_pc20 s k v hi hL hp
  · exact lent_pc21 s k v hi hL hp
  · exact lent_pc22 s k v hi hL hp
  · exact lent_pc23 s k v hi hL hp
  · exact lent_pc24 s k v hi hL hp
  · exact lent_pc25 s k v hi hL hp
  · exact lent_pc26 s k v hi hL hp
  · exact lent_pc27 s k v hi hL hp
  · exact lent_pc28 s k v hi hL hp
  · exact lent_pc29 s k v hi hL hp
  · exact lent_pc30 s k v hi hL hp
  · exact lent_pc31 s k v hi hL hp
  · exact lent_pc32 s k v hi hL hp
  · exact lent_pc33 s k v hi hL hp
  · exact lent_pc34 s k v hi hL hp
  · exact lent_pc35 s k v hi hL hp
  · exact lent_pc36 s k v hi hL hp
  · exact lent_pc37 s k v hi hL hp
  · exact lent_pc38 s k v hi hL hp
  · exact lent_pc39 s k v hi hL hp
  · exact lent_pc40 s k v hi hL hp
  · exact lent_pc41 s k v hi hL hp
  · exact lent_pc42 s k v hi hL hp
  · exact lent_pc43 s k v hi hL hp
  · exact lent_pc44 s k v hi hL hp
  · exact lent_pc45 s k v hi hL hp
  · exact lent_pc46 s k v hi hL hp
  · exact lent_pc47 s k v hi hL hp
  · exact lent_pc48 s k v hi hL hp
  · exact lent_pc49 s k v hi hL hp
  · exact lent_pc50 s k v hi hL hp
  · exact lent_pc51 s k v hi hL hp
  · exact lent_pc52 s k v hi hL hp
  · exact lent_pc53 s k v hi hL hp
  · exact lent_pc54 s k v hi hL hp
  · exact lent_pc55 s k v hi hL hp
  · exact lent_pc56 s k v hi hL hp
  · exact lent_pc57 s k v hi hL hp
  · exact lent_pc58 s k v hi hL hp
  · exact lent_pc59 s k v hi hL hp
  · exact lent_pc60 s k v hi hL hp
  · exact lent_pc61 s k v hi hL hp
  · exact lent_pc62 s k v hi hL hp
  · exact lent_pc63 s k v hi hL hp
  · exact lent_pc64 s k v hi hL hp
  · exact lent_pc65 s k v hi hL hp
  · exact lent_pc66 s k v hi hL hp
  · exact lent_pc67 s k v hi hL hp
  · exact lent_pc68 s k v hi hL hp
  · exact lent_pc69 s k v hi hL hp
  · exact lent_pc70 s k v hi hL hp
  · exact lent_pc71 s k v hi hL hp
  · exact lent_pc72 s k v hi hL hp
  · exact lent_pc73 s k v hi hL hp
  · exact lent_pc74 s k v hi hL hp
  · exact lent_pc75 s k v hi hL hp
  · exact lent_pc76 s k v hi hL hp
  · exact lent_pc77 s k v hi hL hp
  · exact lent_pc78 s k v hi hL hp
  · exact lent_pc79 s k v hi hL hp
  · exact lent_pc80 s k v hi hL hp
  · exact lent_pc81 s k v hi hL hp
  · exact lent_pc82 s k v hi hL hp
  · exact lent_pc83 s k v hi hL hp
  · exact lent_pc84 s k v hi hL hp
  · exact lent_pc85 s k v hi hL hp
  · exact lent_pc86 s k v hi hL hp
  · exact lent_pc87 s k v hi hL hp
  · exact lent_pc88 s k v hi hL hp
  · exact lent_pc89 s k v hi hL hp
  · exact lent_pc90 s k v hi hL hp
  · exact lent_pc91 s k v hi hL hp
  · exact lent_pc92 s k v hi hL hp
  · exact lent_pc93 s k v hi hL hp
  · exact lent_pc94 s k v hi hL hp
  · exact lent_pc95 s k v hi hL hp
  · exact lent_pc96 s k v hi hL hp
  · exact lent_pc97 s k v hi hL hp
  · exact lent_pc98 s k v hi hL hp
  · exact lent_pc99 s k v hi hL hp
  · exact lent_pc100 s k v hi hL hp
  · exact lent_pc101 s k v hi hL hp
  · exact lent_pc102 s k v hi hL hp
  · exact lent_pc103 s k v hi hL hp
  · exact lent_pc104 s k v hi hL hp
  · exact lent_pc105 s k v hi hL hp
  · exact lent_pc106 s k v hi hL hp
  · exact lent_pc107 s k v hi hL hp
  · exact lent_pc108 s k v hi hL hp
  · exact lent_pc109 s k v hi hL hp
  · exact lent_pc110 s k v hi hL hp
  · exact lent_pc111 s k v hi hL hp
  · exact lent_pc112 s k v hi hL hp
  · exact lent_pc113 s k v hi hL hp
  · exact lent_pc114 s k v hi hL hp
  · exact lent_pc115 s k v hi hL hp
  · exact lent_pc116 s k v hi hL hp
  · exact lent_pc117 s k v hi hL hp
  · exact lent_pc118 s k v hi hL hp
  · exact lent_pc119 s k v hi hL hp
  · exact lent_pc120 s k v hi hL hp
  · exact lent_pc121 s k v hi hL hp
  · exact lent_pc122 s k v hi hL hp
  · exact lent_pc123 s k v hi hL hp
  · exact lent_pc124 s k v hi hL hp
  · exact lent_pc125 s k v hi hL hp
  · exact lent_pc126 s k v hi hL hp
  · exact lent_pc127 s k v hi hL hp
  · exact lent_pc128 s k v hi hL hp
  · exact lent_pc129 s k v hi hL hp
  · exact lent_pc130 s k v hi hL hp
  · exact lent_pc131 s k v hi hL hp
  · exact lent_pc132 s k v hi hL hp
  · exact lent_pc133 s k v hi hL hp
  · exact lent_pc134 s k v hi hL hp
  · exact lent_pc135 s k v hi hL hp
  · exact lent_pc136 s k v hi hL hp
  · exact lent_pc137 s k v hi hL hp
  · exact lent_pc138 s k v hi hL hp
  · exact lent_pc139 s k v hi hL hp
  · exact lent_pc140 s k v hi hL hp
  · exact lent_pc141 s k v hi hL hp
  · exact lent_pc142 s k v hi hL hp
  · exact lent_pc143 s k v hi hL hp
  · exact lent_pc144 s k v hi hL hp
  · exact lent_pc145 s k v hi hL hp
  · exact lent_pc146 s k v hi hL hp
  · exact lent_pc147 s k v hi hL hp
  · exact lent_pc148 s k v hi hL hp
  · exact lent_pc149 s k v hi hL hp
  · exact lent_pc150 s k v hi hL hp
  · exact lent_pc151 s k v hi hL hp
  · exact lent_pc152 s k v hi hL hp
  · exact lent_pc153 s k v hi hL hp
  · exact lent_pc154 s k v hi hL hp
  · exact lent_pc155 s k v hi hL hp
  · exact lent_pc156 s k v hi hL hp
  · exact lent_pc157 s k v hi hL hp
  · exact lent_pc158 s k v hi hL hp
  · exact lent_pc159 s k v hi hL hp
  · exact lent_pc160 s k v hi hL hp
  · exact lent_pc161 s k v hi hL hp
  · exact lent_pc162 s k v hi hL hp
  · exact lent_pc163 s k v hi hL hp
  · exact lent_pc164 s k v hi hL hp
  · exact lent_pc165 s k v hi hL hp
  · exact lent_pc166 s k v hi hL hp
  · exact lent_pc167 s k v hi hL hp
  · exact lent_pc168 s k v hi hL hp
  · exact lent_pc169 s k v hi hL hp
  · exact lent_pc170 s k v hi hL hp
  · exact lent_pc171 s k v hi hL hp
  · exact lent_pc172 s k v hi hL hp
  · exact lent_pc173 s k v hi hL hp
  · exact lent_pc174 s k v hi hL hp
  · exact lent_pc175 s k v hi hL hp
  · exact lent_pc176 s k v hi hL hp
  · exact lent_pc177 s k v hi hL hp
  · exact lent_pc178 s k v hi hL hp
  · exact lent_pc179 s k v hi hL hp
  · exact lent_pc180 s k v hi hL hp
  · exact lent_pc181 s k v hi hL hp
  · exact lent_pc182 s k v hi hL hp
  · exact lent_pc183 s k v hi hL hp
  · exact lent_pc184 s k v hi hL hp
  · exact lent_pc185 s k v hi hL hp
  · exact lent_pc186 s k v hi hL hp
  · exact lent_pc187 s k v hi hL hp
  · exact lent_pc188 s k v hi hL hp
  · exact lent_pc189 s k v hi hL hp
  · exact lent_pc190 s k v hi hL hp
  · -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact hL

theorem ll_init (n : Nat) : LL (init n) := by
  rintro τ (hs | ⟨c, hb⟩)
  · exact absurd rfl hs.1
  · have := hb.2.1; simp [init, phase] at this

/-- The invariant and its layer, of every state the program reaches. -/
theorem ll_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ LL s :=
  Reach.inv (P := fun s => Inv s ∧ LL s) ⟨inv_init n, ll_init n⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, lent_step s k v hs.1 hs.2⟩) h

/-! ## The theorems -/

/-- Queued at the level lent: a thread whose `qof` names a queue
stands at its level, its base or the best level lent to it as its
counts say now, whenever no CPU is inside a requeue or an enqueue of
it. -/
theorem lent_queued {s : Sys n} (h : Reach prog (init n) s) (τ : Nat)
    (hq : s.g "qof" τ ≠ 0) (hno : ∀ c, ¬ inside (s.cpu c) τ) : Lvl s.g τ (s.g "qlv" τ) := by
  apply Classical.byContradiction
  intro hns
  obtain ⟨c, hc⟩ := (ll_reach h).2 τ (Or.inl ⟨hq, hns⟩)
  exact hno c hc.inside

/-- The same of the list a thread is on: the list is its queue's, at
its level. -/
theorem lent_on_list {s : Sys n} (h : Reach prog (init n) s) (i τ : Nat) (hf : onFifo s i τ)
    (hno : ∀ c, ¬ inside (s.cpu c) τ) :
    s.g "qof" τ = i / NPRIO + 1 ∧ Lvl s.g τ (i % NPRIO) := by
  have hi := (ll_reach h).1
  obtain ⟨Q, hQ⟩ := hi.q
  have hm : τ ∈ Q (i / NPRIO * NPRIO + i % NPRIO) := by
    have e : i / NPRIO * NPRIO + i % NPRIO = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i NPRIO
    rw [e]; exact (onFifo_mem hQ i τ).1 hf
  obtain ⟨hof, hlv⟩ := hQ.memOf (i / NPRIO) (i % NPRIO) τ (Nat.mod_lt _ NPRIO_pos) hm
    (fun c hl => hno c ⟨hl.1, by have := hl.2; omega⟩)
  refine ⟨hof, ?_⟩
  rw [← hlv]
  exact lent_queued h τ (by rw [hof]; exact Nat.succ_ne_zero _) hno

/-- What is stale is owed, of every reachable state: the layer
itself, for the modules that read it of another program's states. -/
theorem stale_owed {s : Sys n} (h : Reach prog (init n) s) : LL s := (ll_reach h).2

/-- info: 'Scheduler.RunQueue3.lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued

/-- info: 'Scheduler.RunQueue3.lent_on_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_on_list

end Scheduler.RunQueue3
