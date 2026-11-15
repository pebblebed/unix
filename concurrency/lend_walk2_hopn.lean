-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_hop

/-!
# concurrency/lend_walk2_hopn.lean

lend_walk2_hop.lean's fifth invariant with a narrower witness
(PLAN.md, B1's w13). `Hop` says of a turnstile `b` lending to an
enrolled thread that the thread has not read past b's level
(`Direct`) or a walker that lent to it at `b` is on its way to raise
it (`HopWit`: at 94 to 133, or past its read of the thread's lock).
A walker at 95 to 98 has not lent yet: it has read the turnstile and
may be about to lower the loan. It is never made the witness (a
witness is made at 93, 98 and 122, and from 94 goes to 101), yet
`HopWit` admits it. `HopN` is `Hop` with those four pcs out of the
witness (`HopWitN`): at 94, or from 99 on. The proof is
lend_walk2_hop.lean's, case for case: this file was made from that
one's text by renaming (`Hop` to `HopN`, and so on), and a change to
one is a change to both.

Why it is wanted: lend_walk2_exact.lean's E1 excuses a level that is
worse than every warrant only while a walker stands at 99 to 162,
and a walker that raises a thread to a level its turnstile no longer
lends must find such a walker, not one at 95.

`HopN F s` gives `Hop F s` (`HopN.wide`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-- CPU `c` is a walker that lent to `o` at `b`, at the level `b`
lends, and is on its way to raise `o`. -/
def HopWitN (on tep : Nat → Nat) (c : Cpu) (b o : Nat) : Prop :=
  c.l "x" = b ∧ c.l "o" = o ∧ c.l "p" ≤ tep b ∧
  (((c.pc = 94 ∨ 99 ≤ c.pc) ∧ c.pc ≤ 133) ∨
   (((134 ≤ c.pc ∧ c.pc ≤ 139) ∨ (142 ≤ c.pc ∧ c.pc ≤ 150) ∨ (156 ≤ c.pc ∧ c.pc ≤ 158) ∨
      c.pc = 162) ∧ c.l "l2" = on o) ∨
   (c.pc = 151 ∧ c.l "l2" = on o ∧ c.l "m" = c.l "l2"))

/-- The fifth invariant. `F c o` is a condition on the witness that
the caller chooses and keeps: `True` for this program
(`reach_hop`); for the walk with the enrolment count, that the count
of `o` is as walker `c` read it, once it has
(lend_walk2_epoch.lean's `Fresh`). The step theorem asks of it only
that it survive a step (`hFa`, `hFk`) and hold of a walker that has
just lent (`hFn`: a step from a pc before 132). -/
def HopN {n : Nat} (F : Fin n → Nat → Prop) (s : Sys n) : Prop :=
  ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    Direct (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) ∨
    ∃ c : Fin n, HopWitN (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) ∧ F c (j.val + 1)

variable {F F' : Fin n → Nat → Prop}

theorem HopWitN.congr {on on' tep tep' : Nat → Nat} {c : Cpu} {b o : Nat}
    (h : HopWitN on tep c b o) (ho : on' o = on o) (ht : tep' b = tep b) : HopWitN on' tep' c b o := by
  unfold HopWitN at *
  rw [ho, ht]; exact h

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`: of each turnstile that
lends to an enrolled thread after the step, either the clause is
shown afresh, or the pair was there before and what its clause rested
on carries across. -/
theorem HopN.wr (h : HopN F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store)
    (hm : ∀ b (j : Fin n), g' "inh" b = j.val + 1 → g' "on" (j.val + 1) ≠ 0 →
      (Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
        (HopWitN (g' "on") (g' "tepri") c' b (j.val + 1) ∧ (s.cpu k).pc ≤ 131)) ∨
      (s.g "inh" b = j.val + 1 ∧ s.g "on" (j.val + 1) ≠ 0 ∧
        (Direct (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) →
          Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)) ∧
        (∀ c, c ≠ k → HopWitN (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) →
          HopWitN (g' "on") (g' "tepri") (s.cpu c) b (j.val + 1)) ∧
        (HopWitN (s.g "on") (s.g "tepri") (s.cpu k) b (j.val + 1) →
          HopWitN (g' "on") (g' "tepri") c' b (j.val + 1) ∨
          Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)))) :
    HopN F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro b j hi hon
  replace hi : g' "inh" b = j.val + 1 := hi
  replace hon : g' "on" (j.val + 1) ≠ 0 := hon
  show Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
    ∃ c : Fin n, HopWitN (g' "on") (g' "tepri") (upd s.cpu k c' c) b (j.val + 1) ∧ F' c (j.val + 1)
  rcases hm b j hi hon with (d | ⟨w, hlt⟩) | ⟨e1, e2, f1, f2, f3⟩
  · exact Or.inl d
  · exact Or.inr ⟨k, by rw [upd_same]; exact w, hFn hlt _⟩
  · rcases h b j e1 e2 with d | ⟨c, w, hf⟩
    · exact Or.inl (f1 d)
    · by_cases e : c = k
      · rw [e] at w hf
        rcases f3 w with a | a
        · exact Or.inr ⟨k, by rw [upd_same]; exact a, hFk _ hf⟩
        · exact Or.inl a
      · exact Or.inr ⟨c, by rw [upd_ne _ _ _ _ e]; exact f2 c e w, hFa c _ e hf⟩

/-- A step that writes the lending words of one lock `B` only, and
neither an `on` word nor a level: the other locks' clauses carry, and
`B`'s is shown afresh. -/
theorem HopN.wrB (h : HopN F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store) (B : Nat)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri")
    (hi : ∀ y, y ≠ B → g' "inh" y = s.g "inh" y)
    (ht : ∀ y, y ≠ B → g' "tepri" y = s.g "tepri" y)
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, b ≠ B → s.g "inh" b = k.val + 1 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b o, b ≠ B → s.g "on" o ≠ 0 → HopWitN (s.g "on") (s.g "tepri") (s.cpu k) b o →
      HopWitN (s.g "on") (s.g "tepri") c' b o)
    (hB : ∀ j : Fin n, g' "inh" B = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      Direct (s.g "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" B) ∨
      (HopWitN (s.g "on") (g' "tepri") c' B (j.val + 1) ∧ (s.cpu k).pc ≤ 131)) :
    HopN F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.wr k hFa hFk hFn c' g' (fun b j hi' hon' => ?_)
  rw [hon] at hon'
  rw [hon, htp]
  by_cases hb : b = B
  · rw [hb] at hi' ⊢
    exact Or.inl (hB j hi' hon')
  · rw [hi b hb] at hi'
    rw [ht b hb]
    refine Or.inr ⟨hi', hon', fun d => ?_, fun c _ w => w.congr rfl (ht b hb), fun w =>
      Or.inl ((hW b _ hb hon' w).congr rfl (ht b hb))⟩
    by_cases e : j = k
    · rw [e, upd_same]; rw [e] at hi' d; exact hD b hb hi' d
    · rw [upd_ne _ _ _ _ e]; exact d.mono hl

/-- A step that writes none of the four words. -/
theorem HopN.keep (h : HopN F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, s.g "inh" b = k.val + 1 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b o, s.g "on" o ≠ 0 → HopWitN (s.g "on") (s.g "tepri") (s.cpu k) b o →
      HopWitN (s.g "on") (s.g "tepri") c' b o) :
    HopN F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.wr k hFa hFk hFn c' g' (fun b j hi' hon' => Or.inr ?_)
  rw [hon] at hon'
  rw [hi] at hi'
  rw [hon, htp, ht]
  refine ⟨hi', hon', fun d => ?_, fun c _ w => w, fun w => Or.inl (hW b _ hon' w)⟩
  by_cases e : j = k
  · rw [e, upd_same]; rw [e] at hi' d; exact hD b hi' d
  · rw [upd_ne _ _ _ _ e]; exact d.mono hl

set_option hygiene false in
macro "witn_c " hp:ident : tactic => `(tactic| (
  intro b o ho hw
  simp [HopWitN, $hp:ident, upd_apply] at hw ⊢ <;>
    first | exact hw | omega | (simp [hw]; done) | (obtain ⟨w1, w2, w3, w4⟩ := hw; simp [w1, w2, w3, w4]; done)))


set_option hygiene false in
macro "hpn_fin " hp:ident : tactic => `(tactic| (
  refine HopN.keep h k hFa hFk hFn _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def])) (by lent_c) ?_
    (by first | (intro b o ho hw; simp [HopWitN, $hp:ident] at hw; done) | witn_c $hp)
  intro b hb hd
  dr_close $hp))

set_option hygiene false in
macro "hpn_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog0_eq
  hpn_fin $hp))


/-! ## The step, by pc -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hopn_step_0_59 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hT : TS s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) :
    HopN F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · hpn_k hp   -- 0
  · hpn_k hp   -- 1
  · hpn_k hp   -- 2
  · hpn_k hp   -- 3
  · hb_k hp   -- 4
    all_goals first | (exfalso; simp at hc; done) | hpn_fin hp
  · hpn_k hp   -- 5
  · hb_k hp   -- 6
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 7
  · hpn_k hp   -- 8
  · hb_k hp   -- 9
    · hpn_fin hp
    · hpn_fin hp
  · hb_k hp   -- 10
    all_goals first | (exfalso; simp at hc; done) | hpn_fin hp
  · step_simp hp prog0_eq   -- 11
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte] <;> hpn_fin hp
  · hb_k hp   -- 12
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 13
  · hpn_k hp   -- 14
  · hpn_k hp   -- 15
  · exact absurd hp (by have := hik.dead; omega)   -- 16
  · hpn_k hp   -- 17
  · hpn_k hp   -- 18
  · hpn_k hp   -- 19
  · hpn_k hp   -- 20
  · hb_k hp   -- 21
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 22
  · hpn_k hp   -- 23
  · hpn_k hp   -- 24
  · step_simp hp prog0_eq   -- 25
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte] <;> hpn_fin hp
  · hb_k hp   -- 26
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 27
  · hpn_k hp   -- 28
  · hpn_k hp   -- 29
  · hpn_k hp   -- 30
  · hpn_k hp   -- 31
  · exact absurd hp (by have := hik.dead; omega)   -- 32
  · have hself := hik.self (by omega)   -- 33
    have hid := hI.ids k
    have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
      have := (hik.asleepAbove (by rw [hid]; exact hne)).1
      unfold blocking at this; omega
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    rw [Store.set_other _ _ _ _ "tpri" (by decide), Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
    by_cases e : j = k
    · refine Or.inl (Or.inl ?_)
      rw [e, upd_same]
      exact Direct.of_out (by simp [hp]) (by simp [hp])
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using hon
      refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
        w.congr (by simp [Store.set_def, hself, hid, hne]) rfl, fun w => ?_⟩
      · rw [upd_ne _ _ _ _ e]; exact d
      · exfalso; simp [HopWitN, hp] at w
  · hpn_k hp   -- 34
  · hpn_k hp   -- 35
  · hpn_k hp   -- 36
  · hb_k hp   -- 37
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 38
  · exact absurd hp (by have := hik.dead; omega)   -- 39
  · hpn_k hp   -- 40
  · have hts := hck.tsL (by omega)   -- 41
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · hpn_k hp   -- 42
  · hpn_k hp   -- 43
  · hpn_k hp   -- 44
  · hpn_k hp   -- 45
  · hb_k hp   -- 46
    · hpn_fin hp
    · have hqb : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := fun hlt => hc (decide_eq_true hlt)
      hpn_fin hp
      · intro _; have := hd.scan (Or.inl hp); show (s.cpu k).l "b" ≤ _; omega
  · have hts := hT k (by omega) (by omega)   -- 47
    have hself := hik.self (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    hpn_fin hp
    · intro _
      have hsc := hd.scan (Or.inr (Or.inl hp))
      refine ⟨by simpa [upd_apply] using hsc, fun he => ?_⟩
      have hcn := counted hN b (by rw [hb]; omega)
      rw [hb] at hcn
      have he' : s.g "tepri" b = (s.cpu k).l "q" := by simpa [upd_apply] using he
      simp only [upd_apply, String.reduceEq, ↓reduceIte]
      rw [hts, hself, hid, ← he']; exact hcn
  · have hts := hT k (by omega) (by omega)   -- 48
    have hself := hik.self (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    hpn_fin hp
    · intro _
      have hbk := hd.bkRd hp
      refine ⟨by simpa [upd_apply] using hbk.1, fun he => ?_⟩
      have := hbk.2 (by simpa [upd_apply] using he)
      simp only [upd_apply, String.reduceEq, ↓reduceIte]
      rw [hts, hself, hid]; omega
  · hb_k hp   -- 49
    · hpn_fin hp
      · intro _; exact (hd.lnRd hp).1
    · have heq : (s.cpu k).l "bk" = (s.cpu k).l "ln" := by simpa using hc
      hpn_fin hp
      · intro _
        have h1 := (hd.lnRd hp).1
        have h2 : s.g "tepri" b ≠ (s.cpu k).l "q" := fun he => (hd.lnRd hp).2 he heq
        show (s.cpu k).l "q" < _; omega
  · step_simp hp prog0_eq   -- 50
    hpn_fin hp
  · hpn_k hp   -- 51
  · exact absurd hp (by have := hik.dead; omega)   -- 52
  · step_simp hp prog0_eq   -- 53
    hpn_fin hp
    · intro _; have := hd.nxt hp; simp [upd_apply]; omega
  · hpn_k hp   -- 54
  · step_simp hp prog0_eq   -- 55
    hpn_fin hp
  · step_simp hp prog0_eq   -- 56
    hpn_fin hp
  · have hself := hik.self (by omega)   -- 57
    have hid := hI.ids k
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => Or.inr ⟨by simpa [Store.set_def] using hi,
      by simpa [Store.set_def] using hon, fun d => ?_, fun c _ w =>
        w.congr (by simp [Store.set_def]) (by simp [Store.set_def]), fun w => ?_⟩)
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d
        refine Direct.of_out (by simp [hp]) (fun _ => ?_)
        have := d.lvl hp
        simpa [Store.set_def, hself, hid] using this
      · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
        rw [upd_ne _ _ _ _ e]
        exact d.lower (by simp [Store.set_def, hself, hid, hne])
    · exfalso; simp [HopWitN, hp] at w
  · hpn_k hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hopn_step_59_99 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    HopN F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · hb_k hp   -- 59
    all_goals first | (exfalso; simp at hc; done) | hpn_fin hp
  · hpn_k hp   -- 60
  · hb_k hp   -- 61
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 62
  · hpn_k hp   -- 63
  · hb_k hp   -- 64
    · hpn_fin hp
    · hpn_fin hp
  · hb_k hp   -- 65
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 66
  · hpn_k hp   -- 67
  · hpn_k hp   -- 68
  · hpn_k hp   -- 69
  · hpn_k hp   -- 70
  · exact absurd hp (by have := hik.dead; omega)   -- 71
  · hpn_k hp   -- 72
  · hb_k hp   -- 73
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 74
  · hb_k hp   -- 75
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 76
  · hb_k hp   -- 77
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 78
  · hpn_k hp   -- 79
  · hpn_k hp   -- 80
  · hpn_k hp   -- 81
  · hpn_k hp   -- 82
  · hpn_k hp   -- 83
  · hpn_k hp   -- 84
  · hpn_k hp   -- 85
  · hb_k hp   -- 86
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 87
  · hpn_k hp   -- 88
  · exact absurd hp (by have := hik.dead; omega)   -- 89
  · hb_k hp   -- 90
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 91
  · have hts := hck.tsX (by omega)   -- 92
    have h0 := hck.none (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsX (by omega)   -- 93
    have hto := hck.tO (by omega)
    have hte := hck.tepEq (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [Store.set_def, hts, hto] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWitN
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hte],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · hpn_k hp   -- 94
  · hpn_k hp   -- 95
  · hb_k hp   -- 96
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 97
  · have hts := hck.tsX (by omega)   -- 98
    have hm := hck.mine (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by rw [← hm]; simpa [Store.set_def] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWitN
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hts],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hopn_step_99_140 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) :
    HopN F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · hpn_k hp   -- 99
  · hpn_k hp   -- 100
  · hpn_k hp   -- 101
  · hpn_k hp   -- 102
  · hb_k hp   -- 103
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 104
  · hb_k hp   -- 105
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 106
  · exact absurd hp (by have := hik.dead; omega)   -- 107
  · hpn_k hp   -- 108
  · have hts := hck.tsX (by omega)   -- 109
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · hpn_k hp   -- 110
  · hpn_k hp   -- 111
  · hpn_k hp   -- 112
  · hpn_k hp   -- 113
  · hpn_k hp   -- 114
  · hb_k hp   -- 115
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 116
  · hpn_k hp   -- 117
  · exact absurd hp (by have := hik.dead; omega)   -- 118
  · hb_k hp   -- 119
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 120
  · have hts := hck.tsX (by omega)   -- 121
    have h0 := hck.none (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsX (by omega)   -- 122
    have hto := hck.tO (by omega)
    have hte := hck.tepEq (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [Store.set_def, hts, hto] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWitN
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hte],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · hpn_k hp   -- 123
  · hpn_k hp   -- 124
  · hb_k hp   -- 125
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 126
  · exact absurd (Or.inr ⟨by omega, by omega⟩) hck.never   -- 127
  · hpn_k hp   -- 128
  · hpn_k hp   -- 129
  · hpn_k hp   -- 130
  · hpn_k hp   -- 131
  · hpn_k hp   -- 132
  · step_simp hp prog0_eq   -- 133
    refine HopN.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
    · intro b hb hd; dr_close hp
    · obtain ⟨w1, w2, w3, w4⟩ := hw
      unfold HopWitN
      exact ⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
        Or.inr (Or.inl ⟨Or.inl ⟨by simp [hp], by simp [hp]⟩, by simp [upd_apply, w2]⟩)⟩
  · hb_k hp   -- 134
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 135
  · hpn_k hp   -- 136
  · hpn_k hp   -- 137
  · hpn_k hp   -- 138
  · hb_k hp   -- 139
    · have h0 : (s.cpu k).l "l2" = 0 := by simpa using hc
      refine HopN.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
      · intro b hb hd; dr_close hp
      · exfalso; obtain ⟨_, _, _, w4⟩ := hw; rcases w4 with a | a | a <;> omega
    · hpn_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hopn_step_140_200 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) :
    HopN F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · hpn_k hp   -- 140
  · exact absurd hp (by have := hik.dead; omega)   -- 141
  · hpn_k hp   -- 142
  · hpn_k hp   -- 143
  · hpn_k hp   -- 144
  · hpn_k hp   -- 145
  · hb_k hp   -- 146
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 147
  · hpn_k hp   -- 148
  · hpn_k hp   -- 149
  · step_simp hp prog0_eq   -- 150
    refine HopN.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
    · intro b hb hd; dr_close hp
    · obtain ⟨w1, w2, w3, w4⟩ := hw
      have hl2 : (s.cpu k).l "l2" = s.g "on" o := by rcases w4 with a | a | a <;> omega
      unfold HopWitN
      exact ⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
        Or.inr (Or.inr ⟨by simp [hp], by simpa [upd_apply] using hl2, by simp [upd_apply, w2, hl2]⟩)⟩
  · hb_k hp   -- 151
    · have hm : (s.cpu k).l "m" ≠ (s.cpu k).l "l2" := by simpa using hc
      refine HopN.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
      · intro b hb hd; dr_close hp
      · exfalso; obtain ⟨_, _, _, w4⟩ := hw; rcases w4 with a | a | a <;> omega
    · hpn_fin hp
  · hpn_k hp   -- 152
  · hpn_k hp   -- 153
  · hpn_k hp   -- 154
  · exact absurd hp (by have := hik.dead; omega)   -- 155
  · hpn_k hp   -- 156
  · have hq := hlk.qO (Or.inl hp)   -- 157
    hb_k hp
    · hpn_fin hp
    · have hqp : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun hlt => hc (decide_eq_true hlt)
      refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => Or.inr ⟨hi, hon, fun d => ?_, fun c _ w => w, fun w => Or.inr ?_⟩)
      · by_cases e : j = k
        · rw [e, upd_same]; rw [e] at d
          exact Direct.of_out (by simp) (fun _ => d.queued (by omega))
        · rw [upd_ne _ _ _ _ e]; exact d
      · obtain ⟨w1, w2, w3, w4⟩ := w
        have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
        have hjk := wit_ne hI (k := k) (j := j) (by omega) hl2 hon
        rw [upd_ne _ _ _ _ hjk]
        have hpast := asleep_past hI hjk hon (by rw [← hl2]; exact holds_l2 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        refine Direct.of_out (by omega) (fun _ => ?_)
        show s.g "tpri" (j.val + 1) ≤ s.g "tepri" b
        rw [← w2, ← hq]; omega
  · hpn_k hp   -- 158
  · hpn_k hp   -- 159
  · hpn_k hp   -- 160
  · hpn_k hp   -- 161
  · have hoo := hlk.oOn (Or.inr (Or.inr hp))   -- 162
    have hq := hlk.qO (Or.inr (Or.inr hp))
    have hpq := hlk.pLtQ (Or.inr hp)
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def] using hon
    refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
      w.congr (by simp [Store.set_def]) (by simp [Store.set_def]), fun w => Or.inr ?_⟩
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      have hlow : (s.g.set "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" (j.val + 1) ≤
          s.g "tpri" (j.val + 1) := by
        by_cases e : j.val + 1 = (s.cpu k).l "o"
        · rw [e]; simp [Store.set_def]; omega
        · simp [Store.set_def, e]
      by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d hlow
        exact Direct.of_out (by simp [hp]) (fun _ => Nat.le_trans hlow (d.queued (by omega)))
      · rw [upd_ne _ _ _ _ e]; exact d.lower hlow
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      obtain ⟨w1, w2, w3, w4⟩ := w
      have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
      have hjk := wit_ne hI (k := k) (j := j) (by omega) hl2 hon'
      rw [upd_ne _ _ _ _ hjk]
      have hpast := asleep_past hI hjk hon' (by rw [← hl2]; exact holds_l2 (Or.inr (Or.inr (Or.inl hp))))
      refine Direct.of_out (by omega) (fun _ => ?_)
      simpa [Store.set_def, w2] using w3
  · hpn_k hp   -- 163
  · hpn_k hp   -- 164
  · hpn_k hp   -- 165
  · hpn_k hp   -- 166
  · hpn_k hp   -- 167
  · hpn_k hp   -- 168
  · hpn_k hp   -- 169
  · hb_k hp   -- 170
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 171
  · hpn_k hp   -- 172
  · hpn_k hp   -- 173
  · have hself := hik.self (by omega)   -- 174
    have hid := hI.ids k
    have hw0 : s.g "on" (k.val + 1) = 0 := by have := hik.woke (by omega); rwa [hid] at this
    step_simp hp prog0_eq
    refine HopN.keep h k hFa hFk hFn _ _ ?_ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by lent_c) ?_ (by witn_c hp)
    · funext w
      by_cases e : w = k.val + 1 <;> simp [Store.set_def, hself, hid, e, hw0]
    · intro b hb hd; dr_close hp
  · hpn_k hp   -- 175
  · hpn_k hp   -- 176
  · hpn_k hp   -- 177
  · hpn_k hp   -- 178
  · hb_k hp   -- 179
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 180
  · hpn_k hp   -- 181
  · hpn_k hp   -- 182
  · hpn_k hp   -- 183
  · hpn_k hp   -- 184
  · hpn_k hp   -- 185
  · hpn_k hp   -- 186
  · hpn_k hp   -- 187
  · hb_k hp   -- 188
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 189
  · hpn_k hp   -- 190
  · hpn_k hp   -- 191
  · hpn_k hp   -- 192
  · hpn_k hp   -- 193
  · hpn_k hp   -- 194
  · hb_k hp   -- 195
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 196
  · exact absurd hp (by have := hik.dead; omega)   -- 197
  · hpn_k hp   -- 198
  · have hts := hck.tsL (by omega)   -- 199
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hopn_step_200_259 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) :
    HopN F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · hpn_k hp   -- 200
  · hpn_k hp   -- 201
  · hpn_k hp   -- 202
  · hpn_k hp   -- 203
  · hpn_k hp   -- 204
  · hb_k hp   -- 205
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 206
  · hb_k hp   -- 207
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 208
  · hb_k hp   -- 209
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 210
  · hpn_k hp   -- 211
  · hpn_k hp   -- 212
  · hpn_k hp   -- 213
  · hpn_k hp   -- 214
  · hpn_k hp   -- 215
  · hb_k hp   -- 216
    · hpn_fin hp
    · hpn_fin hp
  · step_simp hp prog0_eq   -- 217
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    have hne : j.val + 1 ≠ (s.cpu k).l "wk" := fun e => hon (by simp [Store.set_def, e])
    have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hne] using hon
    rw [Store.set_other _ _ _ _ "tpri" (by decide), Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
    refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
      w.congr (by simp [Store.set_def, hne]) rfl, fun w => ?_⟩
    · by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d
        exact Direct.of_out (by simp [hp]) (by simp [hp])
      · rw [upd_ne _ _ _ _ e]; exact d
    · exfalso; simp [HopWitN, hp] at w
  · hpn_k hp   -- 218
  · hb_k hp   -- 219
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 220
  · hpn_k hp   -- 221
  · hb_k hp   -- 222
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 223
  · hb_k hp   -- 224
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 225
  · hb_k hp   -- 226
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 227
  · hpn_k hp   -- 228
  · hpn_k hp   -- 229
  · hpn_k hp   -- 230
  · hpn_k hp   -- 231
  · hb_k hp   -- 232
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 233
  · hpn_k hp   -- 234
  · hb_k hp   -- 235
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 236
  · hpn_k hp   -- 237
  · exact absurd hp (by have := hik.dead; omega)   -- 238
  · hb_k hp   -- 239
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 240
  · have hts := hck.tsL (by omega)   -- 241
    have h0 := hck.noneR (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsL (by omega)   -- 242
    have htw := hck.tWk (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have hw : (s.cpu k).l "wk" = j.val + 1 := by simpa [Store.set_def, hts, htw] using hi
      obtain ⟨_, _, _, _, _, e0, _⟩ := hI.popped k (by omega) (by omega)
      rw [hw] at e0; exact absurd e0 hon
  · hpn_k hp   -- 243
  · hpn_k hp   -- 244
  · hb_k hp   -- 245
    · hpn_fin hp
    · hpn_fin hp
  · hpn_k hp   -- 246
  · have hts := hck.tsL (by omega)   -- 247
    have hm := hck.mineR (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWitN, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have hw : (s.cpu k).l "wk" = j.val + 1 := by rw [← hm]; simpa [Store.set_def] using hi
      obtain ⟨_, _, _, _, _, e0, _⟩ := hI.popped k (by omega) (by omega)
      rw [hw] at e0; exact absurd e0 hon
  · hpn_k hp   -- 248
  · hpn_k hp   -- 249
  · hpn_k hp   -- 250
  · hpn_k hp   -- 251
  · hpn_k hp   -- 252
  · step_simp hp prog0_eq   -- 253
    by_cases h0 : s.g "state" ((s.cpu k).l "wk") = 0 <;> simp only [h0, ↓reduceIte] <;> hpn_fin hp
  · hpn_k hp   -- 254
  · hpn_k hp   -- 255
  · hpn_k hp   -- 256
  · hpn_k hp   -- 257
  · hpn_k hp   -- 258
  · omega


/-- The walk's end at the count's comparison (lend_walk2.lean's
`leave`): a walker at 151 put at 152 whatever it read. A witness
there would be lost, so the caller shows the walker is none: with the
count, a walker that finds the count changed does not satisfy `F`. -/
theorem hopn_leave (h : HopN F s) (k : Fin n) (hp : (s.cpu k).pc = 151)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hno : ∀ b o, HopWitN (s.g "on") (s.g "tepri") (s.cpu k) b o → ¬ F k o) :
    HopN F' (leave s k) := by
  intro b j hi hon
  rcases h b j hi hon with d | ⟨c, w, hf⟩
  · left
    show Direct _ _ (upd s.cpu k { s.cpu k with pc := 152 } j) _ _
    by_cases e : j = k
    · rw [e, upd_same]; rw [e] at d
      exact Direct.of_out (by show ¬ (46 ≤ 152 ∧ 152 ≤ 57); omega) (fun _ => d.queued (by omega))
    · rw [upd_ne _ _ _ _ e]; exact d
  · by_cases e : c = k
    · rw [e] at w hf; exact absurd hf (hno b _ w)
    · exact Or.inr ⟨c, by show HopWitN _ _ (upd s.cpu k _ c) _ _; rw [upd_ne _ _ _ _ e]; exact w,
        hFa c _ e hf⟩

/-! ## Every reachable state -/

theorem hopn_init : HopN F (init n) := fun _ _ hi _ => by simp [init] at hi

theorem hopn_step (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hT : TS s) (h : HopN F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o) :
    HopN F' (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact hopn_step_0_59 hI hC hL hN hT h k v hFa hFk hFn (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact hopn_step_59_99 hI hC hL h k v hFa hFk hFn (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact hopn_step_99_140 hI hC hL h k v hFa hFk hFn (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact hopn_step_140_200 hI hC hL h k v hFa hFk hFn (by omega) h4
  · exact hopn_step_200_259 hI hC hL h k v hFa hFk hFn (by omega) (by omega)

theorem HopWitN.wide {on tep : Nat → Nat} {c : Cpu} {b o : Nat} (h : HopWitN on tep c b o) :
    HopWit on tep c b o := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with a | a | a
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr a)

/-- The narrower invariant gives lend_walk2_hop.lean's. -/
theorem HopN.wide (h : HopN F s) : Hop F s := fun b j hi hon =>
  (h b j hi hon).imp id fun ⟨c, w, f⟩ => ⟨c, w.wide, f⟩

end Concurrency.LendWalk2.Base
